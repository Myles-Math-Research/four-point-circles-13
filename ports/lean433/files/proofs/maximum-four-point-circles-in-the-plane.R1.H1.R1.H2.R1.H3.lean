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
  -- Level 18, row 4376, extra triple (0, 8, 11)
  (0x8b,(0x9ab78a67958945b36b35734826824717b14613a12505604a023019,0xa04139015882634023563576bb1745f72401254625461,0x20000000,1,[])),
  -- Level 18, row 4377, extra triple (0, 8, 11)
  (0x8b,(0x9ab78a68957946b45835b34726723817b15613a12404a036025019,0xa04139015782345025363475bb1746f72601245624561,0x20000000,1,[])),
  -- Level 18, row 7226, extra triple (2, 9, 11)
  (0x29b,(0x89a7ab56948b45737835a34626725817916a13b124068049023015,0xb1348a1635806253024667295f2410791450154915490,0x20000000,1,[0xc0000189a])),
  -- Level 18, row 7366, extra triple (2, 9, 11)
  (0x29b,(0x7ab78958a46745938b36a26825723419a15614b137069048035012,0xb1438a1936906458042661574f4230713250123512350,0x20000000,1,[0x80000158a])),
  -- Level 18, row 7827, extra triple (2, 9, 10)
  (0x29a,(0x7ab67957848a45938b35a34626823719b16a147125089056024013,0xb1938a1635908458265760534f5120714230132413240,0x20000000,1,[0x80000148a]))]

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
  -- packing 18, line 4162
  ((0x78a68b67945635834729a27b23619b16a1481250ab089057024013,0xb0a19a162990867814357053462345f51200132413240,0xc0000000,1,[0x1640000178a]),
    [(7,(Poly.num (1))), (44,(((X.pow 2).mulConst (-1)).combine (X.pow 3))), (11,((X.mulConst (-3)).combine ((X.pow 2).mulConst (4)))), (1,((Poly.num (-6)).combine (X.mulConst (11))))])]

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
def graph18_24 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(1,10),(1,11),(2,8),(3,9),(3,10),(3,11),(4,9),(5,9)],[9,3,0,1,6,7,2,8,4,5,10,11],1378228,16)
end Orchard.Orbit
namespace Orchard.Stage
def s18_24_0 : List Triple := Classify.Keys.row 7 0x38136237345019025047
def s18_24_1 : List Triple := Classify.Keys.row 7 0x38136237345015029047
def s18_24_2 : List Triple := Classify.Keys.row 7 0x38136237345015024079
def s18_24_3 : List Triple := Classify.Keys.row 7 0x38136235347019027045
def s18_24_4 : List Triple := Classify.Keys.row 7 0x38136235347019024057
def s18_24_5 : List Triple := Classify.Keys.row 7 0x38136235347015024079
def s18_24_6 : List Triple := Classify.Keys.row 7 0x38136235347014029057
def s18_24_7 : List Triple := Classify.Keys.row 7 0x38136235347012045079
def s18_24_8 : List Triple := Classify.Keys.row 7 0x38135237346019025047
def s18_24_9 : List Triple := Classify.Keys.row 7 0x38135237346019024057
def s18_24_10 : List Triple := Classify.Keys.row 7 0x38135237346014029057
def s18_24_11 : List Triple := Classify.Keys.row 7 0x38135237346014025079
def s18_24_12 : List Triple := Classify.Keys.row 7 0x38135237346012045079
def s18_24_13 : List Triple := Classify.Keys.row 7 0x38135236347019027045
def s18_24_14 : List Triple := Classify.Keys.row 7 0x38135236347019024057
def s18_24_15 : List Triple := Classify.Keys.row 7 0x38135236347014029057
def s18_24_16 : List Triple := Classify.Keys.row 7 0x38135236347014025079
def s18_24_17 : List Triple := Classify.Keys.row 7 0x38135236347012045079
def s18_24_18 : List Triple := Classify.Keys.row 7 0x38135234367019027045
def s18_24_19 : List Triple := Classify.Keys.row 7 0x38135234367019025047
def s18_24_20 : List Triple := Classify.Keys.row 7 0x38135234367014029057
def s18_24_21 : List Triple := Classify.Keys.row 7 0x38135234367014025079
def s18_24_22 : List Triple := Classify.Keys.row 7 0x38135234367012045079
def s18_24_23 : List Triple := Classify.Keys.row 8 0x3812334735607918929b69a
def s18_24_24 : List Triple := Classify.Keys.row 8 0x381233473560791892699ab
def s18_24_25 : List Triple := Classify.Keys.row 8 0x3812334735607916929b89a
def s18_24_26 : List Triple := Classify.Keys.row 8 0x3812334735602918969b79a
def s18_24_27 : List Triple := Classify.Keys.row 8 0x381233473560291896799ab
def s18_24_28 : List Triple := Classify.Keys.row 8 0x3812334735601929b69a789
def s18_24_29 : List Triple := Classify.Keys.row 8 0x3812334735601929b68979a
def s18_24_30 : List Triple := Classify.Keys.row 8 0x3812334735601929b67989a
def s18_24_31 : List Triple := Classify.Keys.row 8 0x381233473560192796899ab
def s18_24_32 : List Triple := Classify.Keys.row 8 0x381233473560192697899ab
def s18_24_33 : List Triple := Classify.Keys.row 8 0x3812334536707918929b69a
def s18_24_34 : List Triple := Classify.Keys.row 8 0x381233453670791892699ab
def s18_24_35 : List Triple := Classify.Keys.row 8 0x3812334536707916929b89a
def s18_24_36 : List Triple := Classify.Keys.row 8 0x3812334536702918969b79a
def s18_24_37 : List Triple := Classify.Keys.row 8 0x3812334536701929b69a789
def s18_24_38 : List Triple := Classify.Keys.row 8 0x3812334536701929b68979a
def s18_24_39 : List Triple := Classify.Keys.row 8 0x381233453670192796899ab
def s18_24_40 : List Triple := Classify.Keys.row 8 0x381233453670192697899ab
def s18_24_41 : List Triple := Classify.Keys.row 8 0x3713623534808912969b79a
def s18_24_42 : List Triple := Classify.Keys.row 8 0x371362353480891296799ab
def s18_24_43 : List Triple := Classify.Keys.row 8 0x3713623534801929b69a789
def s18_24_44 : List Triple := Classify.Keys.row 8 0x3713623534801929b67989a
def s18_24_45 : List Triple := Classify.Keys.row 8 0x371362353480192796899ab
def s18_24_46 : List Triple := Classify.Keys.row 7 0x37135236348019024058
def s18_24_47 : List Triple := Classify.Keys.row 7 0x37135236348018029045
def s18_24_48 : List Triple := Classify.Keys.row 7 0x37135236348014029058
def s18_24_49 : List Triple := Classify.Keys.row 7 0x37135236348014025089
def s18_24_50 : List Triple := Classify.Keys.row 7 0x37135236348012045089
def s18_24_51 : List Triple := Classify.Keys.row 8 0x3513423736808916929b79a
def s18_24_52 : List Triple := Classify.Keys.row 8 0x3513423736808912969b79a
def s18_24_53 : List Triple := Classify.Keys.row 8 0x351342373680891296799ab
def s18_24_54 : List Triple := Classify.Keys.row 8 0x3513423736807918929b69a
def s18_24_55 : List Triple := Classify.Keys.row 8 0x351342373680791892699ab
def s18_24_56 : List Triple := Classify.Keys.row 8 0x3513423736807916929b89a
def s18_24_57 : List Triple := Classify.Keys.row 8 0x3513423736802918969b79a
def s18_24_58 : List Triple := Classify.Keys.row 8 0x351342373680291896799ab
def s18_24_59 : List Triple := Classify.Keys.row 8 0x3513423736801929b69a789
def s18_24_60 : List Triple := Classify.Keys.row 8 0x3513423736801929b67989a
def s18_24_61 : List Triple := Classify.Keys.row 8 0x351342373680192697899ab
def s18_24_62 : List Triple := Classify.Keys.row 7 0x13237348356029047058
def s18_24_63 : List Triple := Classify.Keys.row 7 0x13237348356029045078
def s18_24_64 : List Triple := Classify.Keys.row 7 0x13237348356025047089
def s18_24_65 : List Triple := Classify.Keys.row 7 0x13237348356024058079
def s18_24_66 : List Triple := Classify.Keys.row 7 0x13237348356024057089
def s18_24_67 : List Triple := Classify.Keys.row 8 0x1323734536808916929b79a
def s18_24_68 : List Triple := Classify.Keys.row 8 0x1323734536808912969b79a
def s18_24_69 : List Triple := Classify.Keys.row 8 0x132373453680891296799ab
def s18_24_70 : List Triple := Classify.Keys.row 8 0x1323734536807918929b69a
def s18_24_71 : List Triple := Classify.Keys.row 8 0x132373453680791892699ab
def s18_24_72 : List Triple := Classify.Keys.row 8 0x1323734536807916929b89a
def s18_24_73 : List Triple := Classify.Keys.row 8 0x1323734536802918969b79a
def s18_24_74 : List Triple := Classify.Keys.row 8 0x132373453680291896799ab
def s18_24_75 : List Triple := Classify.Keys.row 8 0x1323534836708916929b79a
def s18_24_76 : List Triple := Classify.Keys.row 8 0x132353483670891692799ab
def s18_24_77 : List Triple := Classify.Keys.row 8 0x1323534836708912969b79a
def s18_24_78 : List Triple := Classify.Keys.row 8 0x1323534836707916929b89a
def s18_24_79 : List Triple := Classify.Keys.row 4 0x38136237345
def s18_24_80 : List Triple := Classify.Keys.row 4 0x38136235347
def s18_24_81 : List Triple := Classify.Keys.row 4 0x38135237346
def s18_24_82 : List Triple := Classify.Keys.row 4 0x38135236347
def s18_24_83 : List Triple := Classify.Keys.row 4 0x38135234367
def s18_24_84 : List Triple := Classify.Keys.row 4 0x38123347356
def s18_24_85 : List Triple := Classify.Keys.row 4 0x38123345367
def s18_24_86 : List Triple := Classify.Keys.row 4 0x37136235348
def s18_24_87 : List Triple := Classify.Keys.row 4 0x37135236348
def s18_24_88 : List Triple := Classify.Keys.row 4 0x35134237368
def s18_24_89 : List Triple := Classify.Keys.row 4 0x13237348356
def s18_24_90 : List Triple := Classify.Keys.row 4 0x13237345368
def s18_24_91 : List Triple := Classify.Keys.row 4 0x13235348367
def s18_24_92 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_24_0 : List (List Triple) := [s18_24_0,s18_24_1,s18_24_2]
private def maps18_24_0 : List Nat := [946151867466211566992829672849410,946151867466211566992829672849409,870092835985989356241925349572610,870092835985989356241925349572609,946151867466211566992829672849408,870092835985989356241925349572608]
def kids18_24_1 : List (List Triple) := [s18_24_3,s18_24_4,s18_24_5,s18_24_6,s18_24_7]
private def maps18_24_1 : List Nat := [870092835985989356241925349572612,870092835985989356241925349572611,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608]
def kids18_24_2 : List (List Triple) := [s18_24_8,s18_24_9,s18_24_10,s18_24_11,s18_24_12]
private def maps18_24_2 : List Nat := [870092835985989356241925349572612,870092835985989356241925349572611,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608]
def kids18_24_3 : List (List Triple) := [s18_24_13,s18_24_14,s18_24_15,s18_24_16,s18_24_17]
private def maps18_24_3 : List Nat := [870092835985989356241925349572612,870092835985989356241925349572611,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608]
def kids18_24_4 : List (List Triple) := [s18_24_18,s18_24_19,s18_24_20,s18_24_21,s18_24_22]
private def maps18_24_4 : List Nat := [870092835985989356241925349572612,870092835985989356241925349572611,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608]
def kids18_24_5 : List (List Triple) := [s18_24_23,s18_24_24,s18_24_25,s18_24_26,s18_24_27,s18_24_28,s18_24_29,s18_24_30,s18_24_31,s18_24_32]
private def maps18_24_5 : List Nat := [869972828646973680144344252694537,946031864660667714450124087246853,869972828646973680144344252694533,869972828646973680144344252694536,946031864660667714450124087246854,869972828646973680144344252694534,870092835985989356241925349572615,870092835985989356241925349572614,870092835985989356241925349572613,869972828646973680144344252694535,946151871999683390547705184124934,946151871999683390547705184124933,946031864660667714450124087246849,946031864660667714450124087246848,869972828646973680144344252694528,869972828646973680144344252694532,870092835985989356241925349572611,869972828646973680144344252694531,870092835985989356241925349572610,869972828646973680144344252694530,870092835985989356241925349572609,870092835985989356241925349572608,946151871999683390547705184124928]
def kids18_24_6 : List (List Triple) := [s18_24_33,s18_24_34,s18_24_35,s18_24_36,s18_24_37,s18_24_38,s18_24_39,s18_24_40]
private def maps18_24_6 : List Nat := [869972828646973680144344252694535,946031869194139538004999598522372,869972833180445503699219763970052,869972828646973680144344252694534,946031869194139538004999598522373,869972833180445503699219763970053,870092835985989356241925349572613,870092835985989356241925349572612,946151867466211566992829672849413,946151867466211566992829672849412,946031869194139538004999598522369,946031869194139538004999598522368,869972833180445503699219763970048,870092835985989356241925349572611,869972828646973680144344252694531,870092835985989356241925349572610,869972828646973680144344252694530,870092831452517532687049838297089,870092835985989356241925349572608,946151867466211566992829672849408]
def kids18_24_7 : List (List Triple) := [s18_24_41,s18_24_42,s18_24_43,s18_24_44,s18_24_45]
private def maps18_24_7 : List Nat := [946033025229523719788531384844292,946031864660667714450124087246850,869972828646973680144344252694530,869972828646973680144344252694532,946033025229523719788531384844290,869973989215829685482751550291970,870092835985989356241925349572611,870091675417133350903518051975170,870092835985989356241925349572610,869972828646973680144344252694531,946150711430827385209297886527490,946151871999683390547705184124930,946033025229523719788531384844289,869973989215829685482751550291968,946033025229523719788531384844288,869972828646973680144344252694529,870092835985989356241925349572608,869972828646973680144344252694528]
def kids18_24_8 : List (List Triple) := [s18_24_46,s18_24_47,s18_24_48,s18_24_49,s18_24_50]
private def maps18_24_8 : List Nat := [870092835985989356241925349572612,870092835985989356241925349572611,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608]
def kids18_24_9 : List (List Triple) := [s18_24_51,s18_24_52,s18_24_53,s18_24_54,s18_24_55,s18_24_56,s18_24_57,s18_24_58,s18_24_59,s18_24_60,s18_24_61]
private def maps18_24_9 : List Nat := [869972828646973680144344252694538,946031864660667714450124087246856,869972828646973680144344252694536,870092835985989356241925349572617,870092835985989356241925349572616,869972828646973680144344252694537,946151871999683390547705184124936,946031864660667714450124087246852,946031864660667714450124087246851,869972828646973680144344252694531,869972828646973680144344252694535,870092835985989356241925349572614,869972828646973680144344252694534,946031864660667714450124087246848,869972828646973680144344252694528,870092835985989356241925349572613,869972828646973680144344252694533,870092835985989356241925349572612,870092835985989356241925349572611,946151871999683390547705184124931,869972828646973680144344252694530,870092835985989356241925349572609,869972828646973680144344252694529,870092835985989356241925349572608,946151871999683390547705184124928]
def kids18_24_10 : List (List Triple) := [s18_24_62,s18_24_63,s18_24_64,s18_24_65,s18_24_66]
private def maps18_24_10 : List Nat := [870092835985989356241925349572612,870092835985989356241925349572611,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608]
def kids18_24_11 : List (List Triple) := [s18_24_67,s18_24_68,s18_24_69,s18_24_70,s18_24_71,s18_24_72,s18_24_73,s18_24_74]
private def maps18_24_11 : List Nat := [946031869194139538004999598522372,946031869194139538004999598522371,869972833180445503699219763970051,869972828646973680144344252694535,870092835985989356241925349572614,869972828646973680144344252694534,946031869194139538004999598522368,869972833180445503699219763970048,870092835985989356241925349572613,869972828646973680144344252694533,870092831452517532687049838297092,870092835985989356241925349572611,946151867466211566992829672849411,869972828646973680144344252694530,870092835985989356241925349572609,869972828646973680144344252694529,870092835985989356241925349572608,946151867466211566992829672849408]
def kids18_24_12 : List (List Triple) := [s18_24_75,s18_24_76,s18_24_77,s18_24_78]
private def maps18_24_12 : List Nat := [946033025229523719788531384844289,946033025229523719788531384844288,869973989215829685482751550291968,869973989215829685482751550291970,946033025229523719788531384844290,946031864660667714450124087246849,946031864660667714450124087246848,869972828646973680144344252694528,870092835985989356241925349572611,869972828646973680144344252694531,946150711430827385209297886527489,870091675417133350903518051975168,946150711430827385209297886527488,870092835985989356241925349572610,869972828646973680144344252694530,870092835985989356241925349572609,870092835985989356241925349572608,946151871999683390547705184124928]
def kids18_24_13 : List (List Triple) := [s18_24_79,s18_24_80,s18_24_81,s18_24_82,s18_24_83,s18_24_84,s18_24_85,s18_24_86,s18_24_87,s18_24_88,s18_24_89,s18_24_90,s18_24_91]
private def maps18_24_13 : List Nat := [946033029762995543343406896119818,946031869194139538004999598522378,946151867466211566992829672849420,946033025229523719788531384844298,946031864660667714450124087246858,869972828646973680144344252694540,946033029762995543343406896119819,946150706897355561654422375251978,946150711430827385209297886527498,869972828646973680144344252694539,946151867466211566992829672849418,870092835985989356241925349572618,946033025229523719788531384844290,946033025229523719788531384844291,946033025229523719788531384844292,946033029762995543343406896119810,946033029762995543343406896119811,946033029762995543343406896119812,946033029762995543343406896119808,946033029762995543343406896119809,946033025229523719788531384844289,946033029762995543343406896119814,946033025229523719788531384844293,946033029762995543343406896119813,946031864660667714450124087246851,946031864660667714450124087246850,946031864660667714450124087246852,946033025229523719788531384844297,946151867466211566992829672849417,946031864660667714450124087246856,946150706897355561654422375251976,946150706897355561654422375251972,946150706897355561654422375251970,946150706897355561654422375251971,946031869194139538004999598522371,946031869194139538004999598522370,946031869194139538004999598522372,946033029762995543343406896119817,869972828646973680144344252694537,946031869194139538004999598522376,946150711430827385209297886527496,946150711430827385209297886527492,946150711430827385209297886527490,946150711430827385209297886527491,946031869194139538004999598522368,946031869194139538004999598522369,946031864660667714450124087246849,946033025229523719788531384844296,946151867466211566992829672849416,946033029762995543343406896119816,870092835985989356241925349572616,946151867466211566992829672849415,869972828646973680144344252694535,946150706897355561654422375251969,946150711430827385209297886527489,946150711430827385209297886527488,869972828646973680144344252694534,946151867466211566992829672849413,869972828646973680144344252694533,946151867466211566992829672849412,946151867466211566992829672849411,946151867466211566992829672849410,870092835985989356241925349572612,870092835985989356241925349572611,870092835985989356241925349572610,946151867466211566992829672849409,870092835985989356241925349572609,870092831452517532687049838297088]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_24_0 : allSteps graph18_24.1 kids18_24_0 (starPaths graph18_24.1 s18_24_79 0xba9876543210 8) maps18_24_0 = true := by decide +kernel
  theorem branch18_24_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_0, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_79 m keys :=
    reduce 0xba9876543210 8 maps18_24_0 pass18_24_0 h
  private theorem pass18_24_1 : allSteps graph18_24.1 kids18_24_1 (starPaths graph18_24.1 s18_24_80 0xba9876543210 8) maps18_24_1 = true := by decide +kernel
  theorem branch18_24_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_1, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_80 m keys :=
    reduce 0xba9876543210 8 maps18_24_1 pass18_24_1 h
  private theorem pass18_24_2 : allSteps graph18_24.1 kids18_24_2 (starPaths graph18_24.1 s18_24_81 0xba9876543210 8) maps18_24_2 = true := by decide +kernel
  theorem branch18_24_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_2, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_81 m keys :=
    reduce 0xba9876543210 8 maps18_24_2 pass18_24_2 h
  private theorem pass18_24_3 : allSteps graph18_24.1 kids18_24_3 (starPaths graph18_24.1 s18_24_82 0xba9876543210 8) maps18_24_3 = true := by decide +kernel
  theorem branch18_24_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_3, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_82 m keys :=
    reduce 0xba9876543210 8 maps18_24_3 pass18_24_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_24_4 : allSteps graph18_24.1 kids18_24_4 (starPaths graph18_24.1 s18_24_83 0xba9876543210 8) maps18_24_4 = true := by decide +kernel
  theorem branch18_24_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_4, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_83 m keys :=
    reduce 0xba9876543210 8 maps18_24_4 pass18_24_4 h
  private theorem pass18_24_5L : allSteps graph18_24.1 kids18_24_5 (List.take 11 (starPaths graph18_24.1 s18_24_84 0xba8765432109 8)) (List.take 11 maps18_24_5) = true := by decide +kernel
  private theorem pass18_24_5R : allSteps graph18_24.1 kids18_24_5 (List.drop 11 (starPaths graph18_24.1 s18_24_84 0xba8765432109 8)) (List.drop 11 maps18_24_5) = true := by decide +kernel
  private theorem pass18_24_5 : allSteps graph18_24.1 kids18_24_5 (starPaths graph18_24.1 s18_24_84 0xba8765432109 8) maps18_24_5 = true := divide 11 pass18_24_5L pass18_24_5R
  theorem branch18_24_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_5, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_84 m keys :=
    reduce 0xba8765432109 8 maps18_24_5 pass18_24_5 h
  private theorem pass18_24_6L : allSteps graph18_24.1 kids18_24_6 (List.take 10 (starPaths graph18_24.1 s18_24_85 0xba8765432109 8)) (List.take 10 maps18_24_6) = true := by decide +kernel
  private theorem pass18_24_6R : allSteps graph18_24.1 kids18_24_6 (List.drop 10 (starPaths graph18_24.1 s18_24_85 0xba8765432109 8)) (List.drop 10 maps18_24_6) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_24_6 : allSteps graph18_24.1 kids18_24_6 (starPaths graph18_24.1 s18_24_85 0xba8765432109 8) maps18_24_6 = true := divide 10 pass18_24_6L pass18_24_6R
  theorem branch18_24_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_6, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_85 m keys :=
    reduce 0xba8765432109 8 maps18_24_6 pass18_24_6 h
  private theorem pass18_24_7L : allSteps graph18_24.1 kids18_24_7 (List.take 9 (starPaths graph18_24.1 s18_24_86 0xba8765432109 8)) (List.take 9 maps18_24_7) = true := by decide +kernel
  private theorem pass18_24_7R : allSteps graph18_24.1 kids18_24_7 (List.drop 9 (starPaths graph18_24.1 s18_24_86 0xba8765432109 8)) (List.drop 9 maps18_24_7) = true := by decide +kernel
  private theorem pass18_24_7 : allSteps graph18_24.1 kids18_24_7 (starPaths graph18_24.1 s18_24_86 0xba8765432109 8) maps18_24_7 = true := divide 9 pass18_24_7L pass18_24_7R
  theorem branch18_24_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_7, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_86 m keys :=
    reduce 0xba8765432109 8 maps18_24_7 pass18_24_7 h
  private theorem pass18_24_8 : allSteps graph18_24.1 kids18_24_8 (starPaths graph18_24.1 s18_24_87 0xba9876543210 8) maps18_24_8 = true := by decide +kernel
  theorem branch18_24_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_8, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_87 m keys :=
    reduce 0xba9876543210 8 maps18_24_8 pass18_24_8 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_24_9L : allSteps graph18_24.1 kids18_24_9 (List.take 12 (starPaths graph18_24.1 s18_24_88 0xba8765432109 8)) (List.take 12 maps18_24_9) = true := by decide +kernel
  private theorem pass18_24_9R : allSteps graph18_24.1 kids18_24_9 (List.drop 12 (starPaths graph18_24.1 s18_24_88 0xba8765432109 8)) (List.drop 12 maps18_24_9) = true := by decide +kernel
  private theorem pass18_24_9 : allSteps graph18_24.1 kids18_24_9 (starPaths graph18_24.1 s18_24_88 0xba8765432109 8) maps18_24_9 = true := divide 12 pass18_24_9L pass18_24_9R
  theorem branch18_24_9 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_9, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_88 m keys :=
    reduce 0xba8765432109 8 maps18_24_9 pass18_24_9 h
  private theorem pass18_24_10 : allSteps graph18_24.1 kids18_24_10 (starPaths graph18_24.1 s18_24_89 0xba9876543210 8) maps18_24_10 = true := by decide +kernel
  theorem branch18_24_10 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_10, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_89 m keys :=
    reduce 0xba9876543210 8 maps18_24_10 pass18_24_10 h
  private theorem pass18_24_11L : allSteps graph18_24.1 kids18_24_11 (List.take 9 (starPaths graph18_24.1 s18_24_90 0xba8765432109 8)) (List.take 9 maps18_24_11) = true := by decide +kernel
  private theorem pass18_24_11R : allSteps graph18_24.1 kids18_24_11 (List.drop 9 (starPaths graph18_24.1 s18_24_90 0xba8765432109 8)) (List.drop 9 maps18_24_11) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_24_11 : allSteps graph18_24.1 kids18_24_11 (starPaths graph18_24.1 s18_24_90 0xba8765432109 8) maps18_24_11 = true := divide 9 pass18_24_11L pass18_24_11R
  theorem branch18_24_11 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_11, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_90 m keys :=
    reduce 0xba8765432109 8 maps18_24_11 pass18_24_11 h
  private theorem pass18_24_12L : allSteps graph18_24.1 kids18_24_12 (List.take 9 (starPaths graph18_24.1 s18_24_91 0xba8765432109 8)) (List.take 9 maps18_24_12) = true := by decide +kernel
  private theorem pass18_24_12R : allSteps graph18_24.1 kids18_24_12 (List.drop 9 (starPaths graph18_24.1 s18_24_91 0xba8765432109 8)) (List.drop 9 maps18_24_12) = true := by decide +kernel
  private theorem pass18_24_12 : allSteps graph18_24.1 kids18_24_12 (starPaths graph18_24.1 s18_24_91 0xba8765432109 8) maps18_24_12 = true := divide 9 pass18_24_12L pass18_24_12R
  theorem branch18_24_12 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_12, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_91 m keys :=
    reduce 0xba8765432109 8 maps18_24_12 pass18_24_12 h
  private theorem pass18_24_13LLL : allSteps graph18_24.1 kids18_24_13 (List.take 8 (List.take 17 (List.take 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)))) (List.take 8 (List.take 17 (List.take 34 maps18_24_13))) = true := by decide +kernel
  private theorem pass18_24_13LLR : allSteps graph18_24.1 kids18_24_13 (List.drop 8 (List.take 17 (List.take 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)))) (List.drop 8 (List.take 17 (List.take 34 maps18_24_13))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_24_13LL : allSteps graph18_24.1 kids18_24_13 (List.take 17 (List.take 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8))) (List.take 17 (List.take 34 maps18_24_13)) = true := divide 8 pass18_24_13LLL pass18_24_13LLR
  private theorem pass18_24_13LRL : allSteps graph18_24.1 kids18_24_13 (List.take 8 (List.drop 17 (List.take 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)))) (List.take 8 (List.drop 17 (List.take 34 maps18_24_13))) = true := by decide +kernel
  private theorem pass18_24_13LRR : allSteps graph18_24.1 kids18_24_13 (List.drop 8 (List.drop 17 (List.take 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)))) (List.drop 8 (List.drop 17 (List.take 34 maps18_24_13))) = true := by decide +kernel
  private theorem pass18_24_13LR : allSteps graph18_24.1 kids18_24_13 (List.drop 17 (List.take 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8))) (List.drop 17 (List.take 34 maps18_24_13)) = true := divide 8 pass18_24_13LRL pass18_24_13LRR
  private theorem pass18_24_13L : allSteps graph18_24.1 kids18_24_13 (List.take 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)) (List.take 34 maps18_24_13) = true := divide 17 pass18_24_13LL pass18_24_13LR
  private theorem pass18_24_13RLL : allSteps graph18_24.1 kids18_24_13 (List.take 8 (List.take 17 (List.drop 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)))) (List.take 8 (List.take 17 (List.drop 34 maps18_24_13))) = true := by decide +kernel
  private theorem pass18_24_13RLR : allSteps graph18_24.1 kids18_24_13 (List.drop 8 (List.take 17 (List.drop 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)))) (List.drop 8 (List.take 17 (List.drop 34 maps18_24_13))) = true := by decide +kernel
  private theorem pass18_24_13RL : allSteps graph18_24.1 kids18_24_13 (List.take 17 (List.drop 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8))) (List.take 17 (List.drop 34 maps18_24_13)) = true := divide 8 pass18_24_13RLL pass18_24_13RLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_24_13RRL : allSteps graph18_24.1 kids18_24_13 (List.take 8 (List.drop 17 (List.drop 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)))) (List.take 8 (List.drop 17 (List.drop 34 maps18_24_13))) = true := by decide +kernel
  private theorem pass18_24_13RRR : allSteps graph18_24.1 kids18_24_13 (List.drop 8 (List.drop 17 (List.drop 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)))) (List.drop 8 (List.drop 17 (List.drop 34 maps18_24_13))) = true := by decide +kernel
  private theorem pass18_24_13RR : allSteps graph18_24.1 kids18_24_13 (List.drop 17 (List.drop 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8))) (List.drop 17 (List.drop 34 maps18_24_13)) = true := divide 8 pass18_24_13RRL pass18_24_13RRR
  private theorem pass18_24_13R : allSteps graph18_24.1 kids18_24_13 (List.drop 34 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8)) (List.drop 34 maps18_24_13) = true := divide 17 pass18_24_13RL pass18_24_13RR
  private theorem pass18_24_13 : allSteps graph18_24.1 kids18_24_13 (starPaths graph18_24.1 s18_24_92 0xba9876542103 8) maps18_24_13 = true := divide 34 pass18_24_13L pass18_24_13R
  theorem branch18_24_13 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_24_13, Remainder graph18_24.1 B m keys) :
      Remainder graph18_24.1 s18_24_92 m keys :=
    reduce 0xba9876542103 8 maps18_24_13 pass18_24_13 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_24 : List Nat := [0x89a69b58b57a47b46a3673482ab279256168135124078045023019,0x89b79a58a56b47b46a3673482ab269257168135124078045023019,0x89a68b6795ab47b46a35734829b27a256158136124078045023019,0x8ab79a68956b47b46a35734829b26725a158136124078045023019,0x89b79a68a56b4ab46735734827b26925a158136124078045023019,0x79a6ab68958b48a47b35734629b26725a156138124078045023019,0x9ab68967a58b48a47b35734627926b25a156138124078045023019,0x89a7ab67956b48b46a36835729b25a247158134126078045023019,0x89a7ab69b56a48b46736835727925b24a158134126078045023019,0x89a69b67a57b48b45a3783462ab279256168135124058047023019,0x89a6ab67957b48b45a37834629b27a256168135124058047023019,0x89a79b67a56b48b45a3783462ab269257168135124058047023019,0x89a7ab67956b48b45a37834629b26a257168135124058047023019,0x89b79a6ab56748a45b37834627b26925a168135124058047023019,0x89b7ab69a56748a45b37834627926b25a168135124058047023019,0x89b78a69a57b4ab45636734827926b25a168135124058047023019,0x89b78a69a57b46b45a3673482ab279256168135124058047023019,0x8ab78969a57b46b45a36734829b27a256168135124058047023019,0x79a78b6895ab48a46b36734529b26a257156138124058047023019,0x9ab78a68957b48b46a36734527926b25a156138124058047023019,0x79a78b6ab68948a45b35734629b26725a156138124058047023019,0x7ab78969a68b48a45b35734629b26725a156138124058047023019,0x9ab78968b67a48a45b35734627b26925a156138124058047023019,0x9ab78b68967a48a45b35734627926b25a156138124058047023019,0x89a69b67a57b48b45a3783562ab279246168134125058047023019,0x89a6ab67957b48b45a37835629b27a246168134125058047023019,0x89a68b67957b56a4ab37834529b27a246148136125058047023019,0x8ab79a68957b56a46b37834529b26724a148136125058047023019,0x89b79a68a5ab56746b37834527b26924a148136125058047023019,0x9ab78968a57a56b48b36734527b26924a146138125058047023019,0x9ab78a68957b56a48b36734527926b24a146138125058047023019,0x89a68b67957b56a4ab37834629b27a245148135126058047023019,0x89a7ab68b67956a45b37834629b25724a148135126058047023019,0x8ab79a68967b56a45b37834629b25724a148135126058047023019,0x89a6ab67957b48b47a45636829b25a237158134126078035024019,0x89b7ab69a56748a45b37834626b25a247168135129079058023014,0x89a69b57b56a48b47a3783462ab267245168135129079058023014,0x89a69b5ab56748b47a37834627b26a245168135129079058023014,0x89a69b67a57b48b45a3783462ab256247168135129079058023014,0x89a69b67a5ab48b45737834627b25624a168135129079058023014,0x89a7ab69b56a48b45737834626725b24a168135129079058023014,0x89b78a69a56b47b45a3673482ab257246168135129079058023014,0x89b78a69a56b4ab45736734827b25a246168135129079058023014,0x89b78a69a57b46b45a3673482ab256247168135129079058023014,0x89b78a69a5ab46b45736734827b25624a168135129079058023014,0x89b78a69a57b4ab45636734826b25a247168135129079058023014,0x89b78a69a5ab47b45636734826b25724a168135129079058023014,0x89a68b57b56a4ab46737829b27a245236169148135079058034012,0x89a68b5ab56747b46a37829b27a245236169148135079058034012,0x89a68b67a57b4ab45637829b25a247236169148135079058034012,0x89a7ab68b56746a45b37829b25a247236169148135079058034012,0x89a68b67a5ab47b45637829b25724a236169148135079058034012,0x89a7ab68b56a46745b37829b25724a236169148135079058034012,0x89a68b57b56a4ab47836729b27a246235169145138079058034012,0x89a78b57a56b4ab46836729b26a247235169145138079058034012,0x89a78b67a56b4ab46835729b25a247236169145138079058034012,0x89a7ab67856b48b46a35729b25a247236169145138079058034012,0x89a68b67a57b4ab47835629b25a246237169145138079058034012,0x89a6ab67857b48b47a35629b25a246237169145138079058034012,0x89a68b57b56a4ab47836734529b27a246169138125079058023014,0x89a6ab67857b48b45a35634729b27a246169138125079058023014,0x89a78b57a56b4ab46836734529b26a247169138125079058023014,0x89a7ab67856b48b45a35734629b26a247169138125079058023014,0x89a68b57b56a4ab46737834529b27a236169148125079058024013,0x89a68b5ab56747b46a37834529b27a236169148125079058024013,0x9ab68a57a56b48b46737827b26924a235189145136079058034012,0x69a68b5ab56748a47b37829b27a246235189145136079058034012,0x8ab69a57a56b47b46837829b26724a235189145136079058034012,0x69a68b5ab56748a47b37834629b27a235189145126079058024013,0x78b69a5ab56748a46b36834729b27a235189145126079058024013,0x78a69a68b57b4ab46735634829b25a237189145126079058024013,0x8ab69a67857b47a46b35634829b25a237189145126079058024013,0x9ab68a57a56b48b46737834527b26924a189136125079058023014,0x69a68b5ab56748a47b37834529b27a246189136125079058023014,0x8ab69a57a56b47b46837834529b26724a189136125079058023014,0x9ab78a68b56a46745b35734827b26924a189136125079058023014,0x8ab69a67856b47b45a35734829b27a246189136125079058023014,0x78a69a68b5ab47b45635734829b26724a189136125079058023014,0x69a68b5ab56748a47b37834629b27a245189135126079058023014,0x78b69a5ab56748a46b36834729b27a245189135126079058023014,0x7ab69a68b56748a45b37834629b25a247189135126079058023014,0x78a69a68b57b4ab45636734829b25a247189135126079058023014,0x78a69a67b5ab48b45636834729b25724a189135126079058023014,0x78a69a68b5ab47b45636734829b25724a189135126079058023014,0x79b69a58a56b48b47a3783462ab267235168145129089057024013,0x9ab67958a56b48b47a37834627b26a235168145129089057024013,0x9ab78a67956b48b46a35834727b25a236168145129089057024013,0x79b78a69a58b4ab46735634826b25a237168145129089057024013,0x9ab78a67958b47b46a35634826b25a237168145129089057024013,0x79b78a69a56b48b45a3683472ab267235158146129089057024013,0x9ab78a67956b48b45a36834727b26a235158146129089057024013,0x9ab68a67956b48b47a37834527b25a236158146129089057024013,0x79a69b68a58b47b45a3783462ab267235156148129089057024013,0x9ab68b67958a47a45b37834627b26a235156148129089057024013,0x79b78a69a58b46b45a3683472ab267235156148129089057024013,0x9ab78a67958b46b45a36834727b26a235156148129089057024013,0x79a69b68a58b4ab46737834527b25a236156148129089057024013,0x9ab68a67958b47a46b37834527b25a236156148129089057024013,0x79b78a69a58b4ab46736834526b25a237156148129089057024013,0x9ab78a67958b47b46a36834526b25a237156148129089057024013,0x79b69a58a56b48b47a3783462ab267245168135129089057023014,0x9ab67958a56b48b47a37834627b26a245168135129089057023014,0x8ab79a69b56a47b45837834626725b24a168135129089057023014,0x79b78a69a58b46b45a3673482ab256247168135129089057023014,0x79b78a69a58b4ab45636734826b25a247168135129089057023014,0x79a69b68a5ab48b46737834527b25624a158136129089057023014,0x9ab68a67956b48b47a37834527b25a246158136129089057023014,0x8ab79a69b56a47b46837834526725b24a158136129089057023014,0x79a69b68a58b4ab47836734527b25a246156138129089057023014,0x79b78a69a58b4ab46836734526b25a247156138129089057023014,0x79b78a69a58b56746b45a3482ab247236168135129089037025014,0x9ab78a67958b56a46b45734827b24a236168135129089037025014,0x8ab79a69b57856a46745b34827b24a236168135129089037025014,0x79a78b58a56b4ab46836729b26a247235169145138089057034012,0x79a78b5ab56848a46b36729b26a247235169145138089057034012,0x9ab78a58b56a47b46836727926b24a235169145138089057034012,0x79a68a67b58b4ab47835629b25a246237169145138089057034012,0x79a6ab67858b48a47b35629b25a246237169145138089057034012,0x79a78b58a56b4ab46836734529b26a247169138125089057023014,0x79a78b5ab56848a46b36734529b26a247169138125089057023014,0x9ab78a58b56a47b46836734527926b24a169138125089057023014,0x79a78b68a5ab46b45835634729b26724a169138125089057023014,0x79a78b6ab58a46845b35634729b26724a169138125089057023014,0x9ab78b67a58a46845b35634727926b24a169138125089057023014,0x79a68a67b58b4ab45637829b25a247236169148135089057034012,0x8ab79a67b56846a45b37829b25a247236169148135089057034012,0x9ab68b67a58a47b45637827925b24a236169148135089057034012,0x79a78b58a56b4ab46736829b26a245237169148135089057034012,0x79a78b6ab58a46745b36829b25624a237169148135089057034012,0x79a78b58a56b4ab46736834529b26a237169148125089057024013,0x8ab79a67856b47b45a35834629b26a237169148125089057024013]
theorem sub18_24 : reps18_24 ⊆ reps18_24 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_0 : Remainder graph18_24.1 s18_24_0 18 reps18_24 :=
    close reps18_24 [x11,x14,x27,x24,x28,x39,x41,x43,x46,x45,x49,x57,x51,x56,x58,x53,x60] [869973993749301509037627061567515, 946033029762995543343406896119835, 946033029762995543343406896119834, 869973993749301509037627061567516, 869973993749301509037627061567514, 946033029762995543343406896119836] sub18_24 (by decide +kernel)
  theorem end18_24_1 : Remainder graph18_24.1 s18_24_1 18 reps18_24 :=
    close reps18_24 [x11,x18,x23,x24,x28,x39,x41,x43,x46,x45,x47,x49,x57,x51,x56,x53,x63] [946033025229523719788531384844395, 869973989215829685482751550292075, 869973989215829685482751550292073, 869973989215829685482751550292074, 946033025229523719788531384844393, 946033025229523719788531384844394] sub18_24 (by decide +kernel)
  theorem end18_24_2 : Remainder graph18_24.1 s18_24_2 18 reps18_24 :=
    close reps18_24 [x11,x13,x23,x24,x28,x40,x39,x43,x46,x45,x47,x49,x51,x56,x53,x60,x63] [946033025229523719788531384844362, 869973989215829685482751550292042, 946033025229523719788531384844361, 869973989215829685482751550292040, 869973989215829685482751550292041, 946033025229523719788531384844360] sub18_24 (by decide +kernel)
  theorem end18_24_3 : Remainder graph18_24.1 s18_24_3 18 reps18_24 :=
    close reps18_24 [x11,x14,x27,x24,x28,x39,x41,x43,x46,x45,x49,x57,x51,x56,x58,x53,x60] [869973989215829685482751550291971, 946033025229523719788531384844291, 946033025229523719788531384844290, 869973989215829685482751550291972, 869973989215829685482751550291970, 946033025229523719788531384844292] sub18_24 (by decide +kernel)
  theorem end18_24_4 : Remainder graph18_24.1 s18_24_4 18 reps18_24 :=
    close reps18_24 [x11] [] sub18_24 (by decide +kernel)
  theorem end18_24_5 : Remainder graph18_24.1 s18_24_5 18 reps18_24 :=
    close reps18_24 [x11,x13,x25,x24,x28,x38,x39,x43,x46,x45,x47,x49,x51,x56,x53,x60,x63] [946033025229523719788531384844364, 869973989215829685482751550292044, 946033025229523719788531384844365, 946033025229523719788531384844363, 869973989215829685482751550292045, 869973989215829685482751550292043] sub18_24 (by decide +kernel)
  theorem end18_24_6 : Remainder graph18_24.1 s18_24_6 18 reps18_24 :=
    close reps18_24 [x11] [] sub18_24 (by decide +kernel)
  theorem end18_24_7 : Remainder graph18_24.1 s18_24_7 18 reps18_24 :=
    close reps18_24 [x13,x14] [] sub18_24 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_8 : Remainder graph18_24.1 s18_24_8 18 reps18_24 :=
    close reps18_24 [x11,x13,x15,x22,x27,x24,x28,x38,x41,x43,x46,x45,x47,x49,x57,x51,x56,x58,x53,x60,x52,x54,x61] [869973993749301509037627061567521, 946033029762995543343406896119841, 946033029762995543343406896119839, 946033029762995543343406896119840, 869973993749301509037627061567519, 869973993749301509037627061567520, 946033029762995543343406896119822, 946033029762995543343406896119821, 869973993749301509037627061567500, 869973993749301509037627061567499, 869973993749301509037627061567498, 869973993749301509037627061567497, 869973993749301509037627061567502, 869973993749301509037627061567501, 946033029762995543343406896119820, 946033029762995543343406896119819, 946033029762995543343406896119818, 946033029762995543343406896119817] sub18_24 (by decide +kernel)
  theorem end18_24_9 : Remainder graph18_24.1 s18_24_9 18 reps18_24 :=
    close reps18_24 [x11,x13,x23,x27,x38,x40,x45,x57,x51,x56,x53,x60,x54,x61] [869973989215829685482751550291993, 869973989215829685482751550291992, 946033025229523719788531384844313, 946033025229523719788531384844312] sub18_24 (by decide +kernel)
  theorem end18_24_10 : Remainder graph18_24.1 s18_24_10 18 reps18_24 :=
    close reps18_24 [x11,x18,x22,x23,x28,x38,x40,x41,x43,x45,x47,x49,x57,x51,x56,x53,x63,x52,x61] [869973993749301509037627061567590, 946033029762995543343406896119910, 869973993749301509037627061567589, 869973993749301509037627061567588, 946033029762995543343406896119909, 946033029762995543343406896119908] sub18_24 (by decide +kernel)
  theorem end18_24_11 : Remainder graph18_24.1 s18_24_11 18 reps18_24 :=
    close reps18_24 [x11,x18,x15,x22,x27,x24,x38,x40,x41,x46,x45,x47,x49,x51,x56,x58,x53,x60,x52,x61] [869973993749301509037627061567527, 869973993749301509037627061567528, 869973993749301509037627061567525, 869973993749301509037627061567524, 946033029762995543343406896119843, 869973993749301509037627061567526, 946033029762995543343406896119847, 946033029762995543343406896119848, 946033029762995543343406896119845, 946033029762995543343406896119844, 869973993749301509037627061567523, 946033029762995543343406896119846, 946033029762995543343406896119886, 946033029762995543343406896119888, 869973993749301509037627061567566, 869973993749301509037627061567568] sub18_24 (by decide +kernel)
  theorem end18_24_12 : Remainder graph18_24.1 s18_24_12 18 reps18_24 :=
    close reps18_24 [x13,x18,x22,x23,x27,x40,x46,x47,x49,x51,x60,x52,x54] [946150706897355561654422375252023, 946150706897355561654422375252024, 870091670883661527348642540699703, 870091670883661527348642540699704] sub18_24 (by decide +kernel)
  theorem end18_24_13 : Remainder graph18_24.1 s18_24_13 18 reps18_24 :=
    close reps18_24 [x11,x15,x23,x27,x39,x41,x46,x45,x47,x57,x51,x56,x58,x53,x60] [869973989215829685482751550291975, 869973989215829685482751550291976, 946033025229523719788531384844296, 946033025229523719788531384844295] sub18_24 (by decide +kernel)
  theorem end18_24_14 : Remainder graph18_24.1 s18_24_14 18 reps18_24 :=
    close reps18_24 [x11] [] sub18_24 (by decide +kernel)
  theorem end18_24_15 : Remainder graph18_24.1 s18_24_15 18 reps18_24 :=
    close reps18_24 [x11] [] sub18_24 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_16 : Remainder graph18_24.1 s18_24_16 18 reps18_24 :=
    close reps18_24 [x11,x15,x22,x25,x38,x39,x41,x46,x45,x47,x49,x51,x56,x53,x60] [869973993749301509037627061567570, 946033029762995543343406896119887, 946033029762995543343406896119890, 869973993749301509037627061567567] sub18_24 (by decide +kernel)
  theorem end18_24_17 : Remainder graph18_24.1 s18_24_17 18 reps18_24 :=
    close reps18_24 [x13,x18,x22,x23,x25,x27,x39,x41,x45,x47,x49,x51,x56,x58,x53,x60] [946150706897355561654422375252084, 946150706897355561654422375252085, 870091670883661527348642540699764, 870091670883661527348642540699765, 946150706897355561654422375252025, 946150706897355561654422375252026, 870091670883661527348642540699705, 870091670883661527348642540699706] sub18_24 (by decide +kernel)
  theorem end18_24_18 : Remainder graph18_24.1 s18_24_18 18 reps18_24 :=
    close reps18_24 [x11,x13,x23,x27,x40,x39,x46,x45,x57,x53,x61] [869973993749301509037627061567488, 946033029762995543343406896119809, 869973993749301509037627061567489, 946033029762995543343406896119808] sub18_24 (by decide +kernel)
  theorem end18_24_19 : Remainder graph18_24.1 s18_24_19 18 reps18_24 :=
    close reps18_24 [x11,x13,x25,x27,x28,x38,x39,x43,x46,x45,x47,x49,x57,x56,x53,x60,x52,x61] [946033029762995543343406896119825, 869973993749301509037627061567505, 946033029762995543343406896119823, 946033029762995543343406896119824, 869973993749301509037627061567503, 869973993749301509037627061567504] sub18_24 (by decide +kernel)
  theorem end18_24_20 : Remainder graph18_24.1 s18_24_20 18 reps18_24 :=
    close reps18_24 [x11,x18,x23,x25,x38,x40,x39,x41,x43,x45,x47,x57,x53,x52,x61] [869973993749301509037627061567592, 869973993749301509037627061567591, 946033029762995543343406896119912, 946033029762995543343406896119911] sub18_24 (by decide +kernel)
  theorem end18_24_21 : Remainder graph18_24.1 s18_24_21 18 reps18_24 :=
    close reps18_24 [x11,x18,x15,x25,x27,x24,x38,x40,x39,x41,x43,x46,x45,x47,x49,x56,x53,x60,x52,x61] [946033029762995543343406896119853, 946033029762995543343406896119854, 946033029762995543343406896119850, 946033029762995543343406896119852, 946033029762995543343406896119851, 946033029762995543343406896119849, 869973993749301509037627061567533, 869973993749301509037627061567534, 869973993749301509037627061567530, 869973993749301509037627061567532, 869973993749301509037627061567531, 869973993749301509037627061567529, 946033029762995543343406896119889, 946033029762995543343406896119891, 869973993749301509037627061567569, 869973993749301509037627061567571] sub18_24 (by decide +kernel)
  theorem end18_24_22 : Remainder graph18_24.1 s18_24_22 18 reps18_24 :=
    close reps18_24 [x13,x18,x23,x25,x27,x24,x28,x40,x39,x41,x43,x46,x45,x47,x49,x56,x58,x53,x60,x63,x52] [946150706897355561654422375252082, 946150706897355561654422375252081, 870091670883661527348642540699762, 870091670883661527348642540699761, 946150706897355561654422375252083, 870091670883661527348642540699763, 946150706897355561654422375252022, 870091670883661527348642540699702, 870091670883661527348642540699701, 946150706897355561654422375252021] sub18_24 (by decide +kernel)
  theorem end18_24_23 : Remainder graph18_24.1 s18_24_23 18 reps18_24 :=
    close reps18_24 [x15,x0,x1,x24,x28,x52,x56,x58,x59,x61,x41,x65,x44] [946150706897355561654422375252090, 946150706897355561654422375252089] sub18_24 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_24 : Remainder graph18_24.1 s18_24_24 18 reps18_24 :=
    close reps18_24 [x15,x0,x1,x25,x28,x29,x51,x52,x54,x56,x61,x62,x43,x44] [870091670883661527348642540699771, 946150706897355561654422375252091] sub18_24 (by decide +kernel)
  theorem end18_24_25 : Remainder graph18_24.1 s18_24_25 18 reps18_24 :=
    close reps18_24 [x0,x1,x17,x24,x25,x28,x51,x52,x54,x55,x56,x58,x59,x62,x43,x44] [946150711430827385209297886527550, 869973993749301509037627061567548, 869973989215829685482751550292030, 946150706897355561654422375252028] sub18_24 (by decide +kernel)
  theorem end18_24_26 : Remainder graph18_24.1 s18_24_26 18 reps18_24 :=
    close reps18_24 [x6,x0,x15] [] sub18_24 (by decide +kernel)
  theorem end18_24_27 : Remainder graph18_24.1 s18_24_27 18 reps18_24 :=
    close reps18_24 [x6,x0,x15] [] sub18_24 (by decide +kernel)
  theorem end18_24_28 : Remainder graph18_24.1 s18_24_28 18 reps18_24 :=
    close reps18_24 [x6,x1,x3,x15,x17,x13,x24,x28,x52,x55,x58,x61,x62,x44] [946150711430827385209297886527508, 946150711430827385209297886527493] sub18_24 (by decide +kernel)
  theorem end18_24_29 : Remainder graph18_24.1 s18_24_29 18 reps18_24 :=
    close reps18_24 [x15,x1,x6,x3,x17,x24,x25,x28,x22,x54,x56,x61,x44] [946150711430827385209297886527509] sub18_24 (by decide +kernel)
  theorem end18_24_30 : Remainder graph18_24.1 s18_24_30 18 reps18_24 :=
    close reps18_24 [x6,x1,x3,x15,x17,x13,x24,x25,x22] [] sub18_24 (by decide +kernel)
  theorem end18_24_31 : Remainder graph18_24.1 s18_24_31 18 reps18_24 :=
    close reps18_24 [x6,x1,x15,x17,x24,x28,x29,x51,x56,x61,x62,x43,x44] [869973989215829685482751550291990, 946033025229523719788531384844310] sub18_24 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_32 : Remainder graph18_24.1 s18_24_32 18 reps18_24 :=
    close reps18_24 [x6,x1,x3,x15,x17,x13,x25,x28,x29,x51,x52,x54,x55,x58,x59,x61,x62,x43,x44] [869973989215829685482751550291974, 946033025229523719788531384844294, 869973989215829685482751550291991, 946033025229523719788531384844311, 870091675417133350903518051975174, 946150711430827385209297886527494] sub18_24 (by decide +kernel)
  theorem end18_24_33 : Remainder graph18_24.1 s18_24_33 18 reps18_24 :=
    close reps18_24 [x0,x1,x15,x24,x25,x52,x56,x59,x61,x65] [946150711430827385209297886527606, 946150711430827385209297886527607, 946150706897355561654422375252087, 946150706897355561654422375252086] sub18_24 (by decide +kernel)
  theorem end18_24_34 : Remainder graph18_24.1 s18_24_34 18 reps18_24 :=
    close reps18_24 [x0,x1,x15,x25,x28,x29,x52,x54,x55,x56,x58,x59,x61,x62] [870091675417133350903518051975288, 946150711430827385209297886527608, 870091670883661527348642540699768, 946150706897355561654422375252088] sub18_24 (by decide +kernel)
  theorem end18_24_35 : Remainder graph18_24.1 s18_24_35 18 reps18_24 :=
    close reps18_24 [x0,x1,x17,x24,x25,x52,x54,x55,x39,x56,x58,x59,x65] [869973993749301509037627061567549, 869973993749301509037627061567547, 869973989215829685482751550292029, 869973989215829685482751550292027] sub18_24 (by decide +kernel)
  theorem end18_24_36 : Remainder graph18_24.1 s18_24_36 18 reps18_24 :=
    close reps18_24 [x0,x6,x15,x24,x25,x28,x29,x22,x52,x56,x61,x62,x65] [869973993749301509037627061567597, 946033029762995543343406896119916, 869973989215829685482751550292077, 946033025229523719788531384844396] sub18_24 (by decide +kernel)
  theorem end18_24_37 : Remainder graph18_24.1 s18_24_37 18 reps18_24 :=
    close reps18_24 [x3,x1,x6,x15,x17,x13,x24,x25,x52,x59,x61,x65] [946150711430827385209297886527506, 946150706897355561654422375251986] sub18_24 (by decide +kernel)
  theorem end18_24_38 : Remainder graph18_24.1 s18_24_38 18 reps18_24 :=
    close reps18_24 [x3,x1,x6,x15,x17,x24,x25] [] sub18_24 (by decide +kernel)
  theorem end18_24_39 : Remainder graph18_24.1 s18_24_39 18 reps18_24 :=
    close reps18_24 [x1,x6,x15,x17,x24,x28,x29,x54,x55,x56,x58,x59,x61,x62] [946033025229523719788531384844317, 869973989215829685482751550291997, 946033029762995543343406896119837, 869973993749301509037627061567517] sub18_24 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_40 : Remainder graph18_24.1 s18_24_40 18 reps18_24 :=
    close reps18_24 [x3,x1,x6,x15,x17,x13,x25,x28,x29,x52,x54,x55,x58,x59,x61,x62] [946033025229523719788531384844307, 869973989215829685482751550291987, 946033025229523719788531384844318, 869973989215829685482751550291998, 946033029762995543343406896119838, 869973993749301509037627061567518, 946033029762995543343406896119827, 869973993749301509037627061567507] sub18_24 (by decide +kernel)
  theorem end18_24_41 : Remainder graph18_24.1 s18_24_41 18 reps18_24 :=
    close reps18_24 [x1,x0,x17] [] sub18_24 (by decide +kernel)
  theorem end18_24_42 : Remainder graph18_24.1 s18_24_42 18 reps18_24 :=
    close reps18_24 [x1,x0,x17] [] sub18_24 (by decide +kernel)
  theorem end18_24_43 : Remainder graph18_24.1 s18_24_43 18 reps18_24 :=
    close reps18_24 [x1,x7,x11] [] sub18_24 (by decide +kernel)
  theorem end18_24_44 : Remainder graph18_24.1 s18_24_44 18 reps18_24 :=
    close reps18_24 [x1,x7,x11] [] sub18_24 (by decide +kernel)
  theorem end18_24_45 : Remainder graph18_24.1 s18_24_45 18 reps18_24 :=
    close reps18_24 [x1,x7,x11] [] sub18_24 (by decide +kernel)
  theorem end18_24_46 : Remainder graph18_24.1 s18_24_46 18 reps18_24 :=
    close reps18_24 [x11] [] sub18_24 (by decide +kernel)
  theorem end18_24_47 : Remainder graph18_24.1 s18_24_47 18 reps18_24 :=
    close reps18_24 [x11,x18,x23,x25,x28,x39,x40,x43,x47,x45,x46,x49,x60,x52,x57,x63] [946031864660667714450124087246915, 869972828646973680144344252694595, 946031864660667714450124087246914, 869972828646973680144344252694593, 869972828646973680144344252694594, 946031864660667714450124087246913] sub18_24 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_48 : Remainder graph18_24.1 s18_24_48 18 reps18_24 :=
    close reps18_24 [x11] [] sub18_24 (by decide +kernel)
  theorem end18_24_49 : Remainder graph18_24.1 s18_24_49 18 reps18_24 :=
    close reps18_24 [x11,x17,x22,x25,x28,x38,x39,x40,x43,x47,x45,x56,x61,x53,x57,x63] [946151871999683390547705184125038, 870092835985989356241925349572718, 946151871999683390547705184125039, 946151871999683390547705184125040, 870092835985989356241925349572719, 870092835985989356241925349572720] sub18_24 (by decide +kernel)
  theorem end18_24_50 : Remainder graph18_24.1 s18_24_50 18 reps18_24 :=
    close reps18_24 [x13,x17] [] sub18_24 (by decide +kernel)
  theorem end18_24_51 : Remainder graph18_24.1 s18_24_51 18 reps18_24 :=
    close reps18_24 [x0,x6,x17,x24,x28,x22,x51,x54,x55,x39,x56,x61,x65,x44] [946151867466211566992829672849536, 946151867466211566992829672849535] sub18_24 (by decide +kernel)
  theorem end18_24_52 : Remainder graph18_24.1 s18_24_52 18 reps18_24 :=
    close reps18_24 [x0] [] sub18_24 (by decide +kernel)
  theorem end18_24_53 : Remainder graph18_24.1 s18_24_53 18 reps18_24 :=
    close reps18_24 [x0] [] sub18_24 (by decide +kernel)
  theorem end18_24_54 : Remainder graph18_24.1 s18_24_54 18 reps18_24 :=
    close reps18_24 [x0,x7,x15,x24,x28,x51,x56,x58,x40,x61,x62,x65,x44] [946150711430827385209297886527613, 946150711430827385209297886527612] sub18_24 (by decide +kernel)
  theorem end18_24_55 : Remainder graph18_24.1 s18_24_55 18 reps18_24 :=
    close reps18_24 [x0,x7,x15,x28,x29,x51,x54,x55,x56,x58,x59,x40,x61,x62] [946150711430827385209297886527614, 870091675417133350903518051975294] sub18_24 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_56 : Remainder graph18_24.1 s18_24_56 18 reps18_24 :=
    close reps18_24 [x0,x1,x7,x11,x17,x24,x28,x22,x51,x54,x55,x39,x56,x58,x40,x62,x41,x65,x43,x44] [946150711430827385209297886527538, 946150711430827385209297886527537, 946150711430827385209297886527540, 946150711430827385209297886527539, 946150711430827385209297886527535, 946150711430827385209297886527536, 869973989215829685482751550292018, 869973989215829685482751550292016, 869973989215829685482751550292020, 869973989215829685482751550292015, 869973989215829685482751550292019, 869973989215829685482751550292017] sub18_24 (by decide +kernel)
  theorem end18_24_57 : Remainder graph18_24.1 s18_24_57 18 reps18_24 :=
    close reps18_24 [x0] [] sub18_24 (by decide +kernel)
  theorem end18_24_58 : Remainder graph18_24.1 s18_24_58 18 reps18_24 :=
    close reps18_24 [x0] [] sub18_24 (by decide +kernel)
  theorem end18_24_59 : Remainder graph18_24.1 s18_24_59 18 reps18_24 :=
    close reps18_24 [x1,x6] [] sub18_24 (by decide +kernel)
  theorem end18_24_60 : Remainder graph18_24.1 s18_24_60 18 reps18_24 :=
    close reps18_24 [x1,x6,x11,x15,x17,x28,x54,x55,x39,x58,x59,x40,x62] [869972828646973680144344252694562, 946151871999683390547705184124962] sub18_24 (by decide +kernel)
  theorem end18_24_61 : Remainder graph18_24.1 s18_24_61 18 reps18_24 :=
    close reps18_24 [x1,x6] [] sub18_24 (by decide +kernel)
  theorem end18_24_62 : Remainder graph18_24.1 s18_24_62 18 reps18_24 :=
    close reps18_24 [x14,x11,x13,x17,x22,x23,x24,x38,x39,x46,x56,x57,x52,x61,x53,x63] [869973989215829685482751550292060, 946033025229523719788531384844381, 946033025229523719788531384844380, 869973989215829685482751550292061, 946033025229523719788531384844372, 946033025229523719788531384844373, 869973989215829685482751550292052, 869973989215829685482751550292053] sub18_24 (by decide +kernel)
  theorem end18_24_63 : Remainder graph18_24.1 s18_24_63 18 reps18_24 :=
    close reps18_24 [x13,x11,x14,x17,x18,x22,x23,x24,x40,x39,x43,x46,x47,x57,x60,x52,x63] [946031864660667714450124087246917, 869972828646973680144344252694597, 946150706897355561654422375252054, 870091670883661527348642540699734] sub18_24 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_64 : Remainder graph18_24.1 s18_24_64 18 reps18_24 :=
    close reps18_24 [x14,x11,x13,x17,x18,x22,x27,x24,x28,x38,x39,x43,x46,x56,x57,x52,x61,x53,x63] [870092831452517532687049838297218, 946151867466211566992829672849538, 869972828646973680144344252694622, 869972828646973680144344252694623, 946031864660667714450124087246942, 946031864660667714450124087246943] sub18_24 (by decide +kernel)
  theorem end18_24_65 : Remainder graph18_24.1 s18_24_65 18 reps18_24 :=
    close reps18_24 [x13,x11,x14,x17,x23,x27,x24,x28,x38,x40,x39,x43,x46,x49,x56,x60,x52,x61,x53] [946151871999683390547705184124998, 946151871999683390547705184124999, 870092835985989356241925349572678, 870092835985989356241925349572679, 946033025229523719788531384844356, 869973989215829685482751550292036] sub18_24 (by decide +kernel)
  theorem end18_24_66 : Remainder graph18_24.1 s18_24_66 18 reps18_24 :=
    close reps18_24 [x13,x11,x14,x17,x23,x24,x38,x40,x39,x43,x47,x56,x57,x52,x61,x53,x63] [946151871999683390547705184125015, 946151871999683390547705184125016, 870092835985989356241925349572695, 870092835985989356241925349572696, 869972828646973680144344252694617, 869972828646973680144344252694618, 946031864660667714450124087246937, 946031864660667714450124087246938] sub18_24 (by decide +kernel)
  theorem end18_24_67 : Remainder graph18_24.1 s18_24_67 18 reps18_24 :=
    close reps18_24 [x1,x6,x11,x17,x24,x51,x55,x39,x56,x61,x65] [946151871999683390547705184125057, 946151867466211566992829672849537] sub18_24 (by decide +kernel)
  theorem end18_24_68 : Remainder graph18_24.1 s18_24_68 18 reps18_24 :=
    close reps18_24 [x1,x6,x15,x17,x24,x28,x29,x51,x56,x61,x65] [870092835985989356241925349572706, 870092831452517532687049838297186] sub18_24 (by decide +kernel)
  theorem end18_24_69 : Remainder graph18_24.1 s18_24_69 18 reps18_24 :=
    close reps18_24 [x1,x6,x15,x17,x24,x28,x29,x54,x55,x56,x58,x59,x61,x62] [870092835985989356241925349572707, 946151871999683390547705184125027, 870092831452517532687049838297187, 946151867466211566992829672849507] sub18_24 (by decide +kernel)
  theorem end18_24_70 : Remainder graph18_24.1 s18_24_70 18 reps18_24 :=
    close reps18_24 [x1,x7,x11,x15,x13,x24] [] sub18_24 (by decide +kernel)
  theorem end18_24_71 : Remainder graph18_24.1 s18_24_71 18 reps18_24 :=
    close reps18_24 [x1,x7,x11,x15,x28] [] sub18_24 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_24_72 : Remainder graph18_24.1 s18_24_72 18 reps18_24 :=
    close reps18_24 [x1,x7,x11,x17,x24,x51,x55,x39,x56,x58,x65] [869973989215829685482751550292032, 869973989215829685482751550292031, 869973993749301509037627061567551, 869973993749301509037627061567552] sub18_24 (by decide +kernel)
  theorem end18_24_73 : Remainder graph18_24.1 s18_24_73 18 reps18_24 :=
    close reps18_24 [x3,x6,x7,x11,x15,x13,x24,x29,x51,x56,x61,x65] [946033025229523719788531384844384, 946033029762995543343406896119904] sub18_24 (by decide +kernel)
  theorem end18_24_74 : Remainder graph18_24.1 s18_24_74 18 reps18_24 :=
    close reps18_24 [x3,x6,x7,x11,x15,x13,x24,x28,x29,x54,x55,x56,x58,x59,x61,x62] [946033025229523719788531384844379, 869973989215829685482751550292059, 946033025229523719788531384844385, 869973989215829685482751550292065, 946033029762995543343406896119905, 869973993749301509037627061567585, 946033029762995543343406896119899, 869973993749301509037627061567579] sub18_24 (by decide +kernel)
  theorem end18_24_75 : Remainder graph18_24.1 s18_24_75 18 reps18_24 :=
    close reps18_24 [x11,x1,x3,x17,x24,x52,x39] [] sub18_24 (by decide +kernel)
  theorem end18_24_76 : Remainder graph18_24.1 s18_24_76 18 reps18_24 :=
    close reps18_24 [x1,x6,x11] [] sub18_24 (by decide +kernel)
  theorem end18_24_77 : Remainder graph18_24.1 s18_24_77 18 reps18_24 :=
    close reps18_24 [x1,x6,x3,x15,x17,x13,x24,x25,x29,x52,x39] [] sub18_24 (by decide +kernel)
  theorem end18_24_78 : Remainder graph18_24.1 s18_24_78 18 reps18_24 :=
    close reps18_24 [x1,x7,x11] [] sub18_24 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_24_0 : Remainder graph18_24.1 s18_24_79 18 reps18_24 := by
    apply branch18_24_0
    unfold kids18_24_0
    exact List.forall_mem_cons.mpr ⟨end18_24_0,List.forall_mem_cons.mpr ⟨end18_24_1,List.forall_mem_cons.mpr ⟨end18_24_2,(by simp)⟩⟩⟩
  private theorem joined18_24_1 : Remainder graph18_24.1 s18_24_80 18 reps18_24 := by
    apply branch18_24_1
    unfold kids18_24_1
    exact List.forall_mem_cons.mpr ⟨end18_24_3,List.forall_mem_cons.mpr ⟨end18_24_4,List.forall_mem_cons.mpr ⟨end18_24_5,List.forall_mem_cons.mpr ⟨end18_24_6,List.forall_mem_cons.mpr ⟨end18_24_7,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_24_2 : Remainder graph18_24.1 s18_24_81 18 reps18_24 := by
    apply branch18_24_2
    unfold kids18_24_2
    exact List.forall_mem_cons.mpr ⟨end18_24_8,List.forall_mem_cons.mpr ⟨end18_24_9,List.forall_mem_cons.mpr ⟨end18_24_10,List.forall_mem_cons.mpr ⟨end18_24_11,List.forall_mem_cons.mpr ⟨end18_24_12,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_24_3 : Remainder graph18_24.1 s18_24_82 18 reps18_24 := by
    apply branch18_24_3
    unfold kids18_24_3
    exact List.forall_mem_cons.mpr ⟨end18_24_13,List.forall_mem_cons.mpr ⟨end18_24_14,List.forall_mem_cons.mpr ⟨end18_24_15,List.forall_mem_cons.mpr ⟨end18_24_16,List.forall_mem_cons.mpr ⟨end18_24_17,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_24_4 : Remainder graph18_24.1 s18_24_83 18 reps18_24 := by
    apply branch18_24_4
    unfold kids18_24_4
    exact List.forall_mem_cons.mpr ⟨end18_24_18,List.forall_mem_cons.mpr ⟨end18_24_19,List.forall_mem_cons.mpr ⟨end18_24_20,List.forall_mem_cons.mpr ⟨end18_24_21,List.forall_mem_cons.mpr ⟨end18_24_22,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_24_5 : Remainder graph18_24.1 s18_24_84 18 reps18_24 := by
    apply branch18_24_5
    unfold kids18_24_5
    exact List.forall_mem_cons.mpr ⟨end18_24_23,List.forall_mem_cons.mpr ⟨end18_24_24,List.forall_mem_cons.mpr ⟨end18_24_25,List.forall_mem_cons.mpr ⟨end18_24_26,List.forall_mem_cons.mpr ⟨end18_24_27,List.forall_mem_cons.mpr ⟨end18_24_28,List.forall_mem_cons.mpr ⟨end18_24_29,List.forall_mem_cons.mpr ⟨end18_24_30,List.forall_mem_cons.mpr ⟨end18_24_31,List.forall_mem_cons.mpr ⟨end18_24_32,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_24_6 : Remainder graph18_24.1 s18_24_85 18 reps18_24 := by
    apply branch18_24_6
    unfold kids18_24_6
    exact List.forall_mem_cons.mpr ⟨end18_24_33,List.forall_mem_cons.mpr ⟨end18_24_34,List.forall_mem_cons.mpr ⟨end18_24_35,List.forall_mem_cons.mpr ⟨end18_24_36,List.forall_mem_cons.mpr ⟨end18_24_37,List.forall_mem_cons.mpr ⟨end18_24_38,List.forall_mem_cons.mpr ⟨end18_24_39,List.forall_mem_cons.mpr ⟨end18_24_40,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_24_7 : Remainder graph18_24.1 s18_24_86 18 reps18_24 := by
    apply branch18_24_7
    unfold kids18_24_7
    exact List.forall_mem_cons.mpr ⟨end18_24_41,List.forall_mem_cons.mpr ⟨end18_24_42,List.forall_mem_cons.mpr ⟨end18_24_43,List.forall_mem_cons.mpr ⟨end18_24_44,List.forall_mem_cons.mpr ⟨end18_24_45,(by simp)⟩⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_24_8 : Remainder graph18_24.1 s18_24_87 18 reps18_24 := by
    apply branch18_24_8
    unfold kids18_24_8
    exact List.forall_mem_cons.mpr ⟨end18_24_46,List.forall_mem_cons.mpr ⟨end18_24_47,List.forall_mem_cons.mpr ⟨end18_24_48,List.forall_mem_cons.mpr ⟨end18_24_49,List.forall_mem_cons.mpr ⟨end18_24_50,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_24_9 : Remainder graph18_24.1 s18_24_88 18 reps18_24 := by
    apply branch18_24_9
    unfold kids18_24_9
    exact List.forall_mem_cons.mpr ⟨end18_24_51,List.forall_mem_cons.mpr ⟨end18_24_52,List.forall_mem_cons.mpr ⟨end18_24_53,List.forall_mem_cons.mpr ⟨end18_24_54,List.forall_mem_cons.mpr ⟨end18_24_55,List.forall_mem_cons.mpr ⟨end18_24_56,List.forall_mem_cons.mpr ⟨end18_24_57,List.forall_mem_cons.mpr ⟨end18_24_58,List.forall_mem_cons.mpr ⟨end18_24_59,List.forall_mem_cons.mpr ⟨end18_24_60,List.forall_mem_cons.mpr ⟨end18_24_61,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_24_10 : Remainder graph18_24.1 s18_24_89 18 reps18_24 := by
    apply branch18_24_10
    unfold kids18_24_10
    exact List.forall_mem_cons.mpr ⟨end18_24_62,List.forall_mem_cons.mpr ⟨end18_24_63,List.forall_mem_cons.mpr ⟨end18_24_64,List.forall_mem_cons.mpr ⟨end18_24_65,List.forall_mem_cons.mpr ⟨end18_24_66,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_24_11 : Remainder graph18_24.1 s18_24_90 18 reps18_24 := by
    apply branch18_24_11
    unfold kids18_24_11
    exact List.forall_mem_cons.mpr ⟨end18_24_67,List.forall_mem_cons.mpr ⟨end18_24_68,List.forall_mem_cons.mpr ⟨end18_24_69,List.forall_mem_cons.mpr ⟨end18_24_70,List.forall_mem_cons.mpr ⟨end18_24_71,List.forall_mem_cons.mpr ⟨end18_24_72,List.forall_mem_cons.mpr ⟨end18_24_73,List.forall_mem_cons.mpr ⟨end18_24_74,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_24_12 : Remainder graph18_24.1 s18_24_91 18 reps18_24 := by
    apply branch18_24_12
    unfold kids18_24_12
    exact List.forall_mem_cons.mpr ⟨end18_24_75,List.forall_mem_cons.mpr ⟨end18_24_76,List.forall_mem_cons.mpr ⟨end18_24_77,List.forall_mem_cons.mpr ⟨end18_24_78,(by simp)⟩⟩⟩⟩
  private theorem joined18_24_13 : Remainder graph18_24.1 s18_24_92 18 reps18_24 := by
    apply branch18_24_13
    unfold kids18_24_13
    exact List.forall_mem_cons.mpr ⟨joined18_24_0,List.forall_mem_cons.mpr ⟨joined18_24_1,List.forall_mem_cons.mpr ⟨joined18_24_2,List.forall_mem_cons.mpr ⟨joined18_24_3,List.forall_mem_cons.mpr ⟨joined18_24_4,List.forall_mem_cons.mpr ⟨joined18_24_5,List.forall_mem_cons.mpr ⟨joined18_24_6,List.forall_mem_cons.mpr ⟨joined18_24_7,List.forall_mem_cons.mpr ⟨joined18_24_8,List.forall_mem_cons.mpr ⟨joined18_24_9,List.forall_mem_cons.mpr ⟨joined18_24_10,List.forall_mem_cons.mpr ⟨joined18_24_11,List.forall_mem_cons.mpr ⟨joined18_24_12,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_24 : Pack.Checked graph18_24.1 18 reps18_24 :=
  Orchard.Stage.finish joined18_24_13
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_24LLL : passes 18 (((reps18_24.take 65).take 32).take 16) = true := by decide +kernel
  private theorem good18_24LLR : passes 18 (((reps18_24.take 65).take 32).drop 16) = true := by decide +kernel
  private theorem good18_24LL : passes 18 ((reps18_24.take 65).take 32) = true := divide 16 good18_24LLL good18_24LLR
  private theorem good18_24LRL : passes 18 (((reps18_24.take 65).drop 32).take 16) = true := by decide +kernel
  private theorem good18_24LRR : passes 18 (((reps18_24.take 65).drop 32).drop 16) = true := by decide +kernel
  private theorem good18_24LR : passes 18 ((reps18_24.take 65).drop 32) = true := divide 16 good18_24LRL good18_24LRR
  private theorem good18_24L : passes 18 (reps18_24.take 65) = true := divide 32 good18_24LL good18_24LR
  private theorem good18_24RLL : passes 18 (((reps18_24.drop 65).take 33).take 16) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_24RLR : passes 18 (((reps18_24.drop 65).take 33).drop 16) = true := by decide +kernel
  private theorem good18_24RL : passes 18 ((reps18_24.drop 65).take 33) = true := divide 16 good18_24RLL good18_24RLR
  private theorem good18_24RRL : passes 18 (((reps18_24.drop 65).drop 33).take 16) = true := by decide +kernel
  private theorem good18_24RRR : passes 18 (((reps18_24.drop 65).drop 33).drop 16) = true := by decide +kernel
  private theorem good18_24RR : passes 18 ((reps18_24.drop 65).drop 33) = true := divide 16 good18_24RRL good18_24RRR
  private theorem good18_24R : passes 18 (reps18_24.drop 65) = true := divide 33 good18_24RL good18_24RR
  private theorem good18_24 : passes 18 reps18_24 = true := divide 65 good18_24L good18_24R
end
theorem valid18_24 : ∀ k ∈ reps18_24, Packing (Keys.row 18 k) := sound good18_24
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_24 : List Nat := []
def set18_24_0 : List Pair := (Classify.Pack.Term.reps18_24.drop 0).zip [.s 0x6000200820c10008104a401000c00020800b10101000040570010089008090010,.s 0x60002008200110c80046500180c090208017102000009408a03140459040c0008,.s 0xa020100060611001100c508010021060900980102020900ce0001021108150818,.a 0xb2947a254690168613727803581534f12400234523450 0x4002019b 5 [0x418080000256b,0x84020603080808080000579a,0x108020c061010100048ab],.s 0x20000a00122202001000e500040005041824100818020202000c0c008400d4000e0020,.s 0x440202120412050604008010c000500081002110010404185000050095001b0028,.s 0x100210003120100050105108000010309012101ca021c10db1015024c04170808,.s 0x220201110000001100000908010005000509e00202000b0acf0004011800080818]
def set18_24_8 : List Pair := (Classify.Pack.Term.reps18_24.drop 8).zip [.s 0x40002000505000400011304e802110001001100110002140802cd06d40008020e0820,.s 0x6000a00090005000000490009000000490003021000d20400060000060000,.s 0x60000000a000c0005000000d10000000900d103000200004a0500040000020000,.s 0x300020017030003010a05010405580059002909a803d1000d12c70001009100152010,.s 0x50006040100020400000501e100580000030900c102520200004b00880210040e2818,.s 0x300020005020b010d0005020104d000210031041103c0001d02ca0445045d08142010,.s 0x120012002300001200000500110810001818180202000d02010008060400010010,.s 0x100140006000200090080026001110211050914090081001006d8108402080c042030]
def set18_24_16 : List Pair := (Classify.Pack.Term.reps18_24.drop 16).zip [.s 0x101100003000803091001030000010009000804f801d2000006c311c9004104112820,.s 0x100000003000803090200000401090009000004e002c30000049000cc0605000c0800,.s 0x820003220622050005000000c5001100a940910302020c10dc0105100500100800,.s 0x40001020600040504024101c800010018030001411208000e000802dd06070808,.s 0x4000400044008030040004000010cd300002200000020200000001000c12d904050018,.s 0x422200000320090300010000010018213104410088000d005b0440100500070000,.s 0x2022200271005020103001149103900100109014b000102de00c8029102040010,.a 0x30281190240475845b8a896b7927abf7a6025a6b5a6b2 0xa0020192 4 [0x14201a0409400003346,0x1420070407000003357]]
def set18_24_24 : List Pair := (Classify.Pack.Term.reps18_24.drop 24).zip [.s 0x210006100101020500000008490005100100510182021000ca0088008000050810,.s 0x100050001000401000400010900c100000000010100d10214001002c0001d000d2828,.s 0x3000500050006000500d90005000500290003040800dc0200000000050800,.s 0x300120208005500140a47020004c80c550031033009c00401208900040311090f0028,.s 0x2200100018000001e1280202050410082428200800000202090c080a0403d9080d0010,.s 0xa0806001404110310024302650109082402904041028018030c5f088011dd00050028,.s 0x2020202110005000108040141003009110211028000020ccf000003dd01080028,.a 0xb294aa275690167612341354880537f52400234723470 0x2c0020000 401631 [0x30172e0803357f40801f4ad40000357b,0x63fc20080238142081294f040000368b,0x63fc20280b97b744029561286044645408006cd00080b9b26c0000689a]]
def set18_24_32 : List Pair := (Classify.Pack.Term.reps18_24.drop 32).zip [.s 0x5000604110600000a080000e00018000900a10514024300100c90088d030000192000,.s 0x3122002300000114200031005000800442920016503c1001a1044080c0054000d0030,.s 0x28000010090100120808c800020000000200500092001101000183010d085c0000,.a 0xb2645a254890712230477835668134f35100145814580 0x1000a0000 42 [0x138601402000269a,0xbe820138000027ab,0x130801443000289b],.s 0x200000010008002220082050500100c4409040044021300002000000900e800040011,.s 0x200000010008002220006060000400c240a24000c010100002000000900e80c040011,.s 0x2000000060008020a020600000049004400450608000302112000000904e001060011,.s 0x30006000a030a02020204025900240099060c038000010808000105110810110f]
def set18_24_40 : List Pair := (Classify.Pack.Term.reps18_24.drop 40).zip [.s 0x2000a00000008000a0296050506180304001414300213000020000009006805000002,.s 0x2020a00000008000a021200041009004400440401020300002000000900f8000c0117,.s 0x2000a00000008000a024200041009002400140401020300002000000900a8000c0117,.s 0x1011400050002030010000360001000000080060d00d300100038020810f105180403,.s 0x804010801090002004e008a070430a9040c0019180503500011004000d001c00408010a,.s 0x160106000a000a000002600211000c1409065900000011085802511010040c0111,.s 0xe0106000a000a000002601011000c041d141d00000011085802510110040c0111,.s 0x30300001200820a0308230303006000a044ca0014040400fa00000510000001000008]
def set18_24_48 : List Pair := (Classify.Pack.Term.reps18_24.drop 48).zip [.s 0x220311001200230041280003020544002404c800162880089a01180c000800011a2006,.s 0x2202030028004a000a01421101094e00240d2609a02180001000160900018a010a2502,.s 0x10000020009000a0300000a01010100000605c4004600c4083a000000c800300110212d,.s 0x2203030028000a004b000b1101054e00260c2408a02180019a010205000000001e2502,.s 0x300000212000a02010800010000420102052400ae0104017200180010089a011a060c,.s 0x800120011001300030162022100000c060198004e020001ce001406180872011e0004,.s 0x16001105900a00000300a30114008401b204020380414e1006038010120008242b,.s 0x48000622120947001111620883090c090608f201400c8005c6100821000010011c2304]
def set18_24_56 : List Pair := (Classify.Pack.Term.reps18_24.drop 56).zip [.s 0x20006020100040200000000c00044022400f2050800100102000c010801fa01120105,.a 0xb294aa256790716723848051362435f51400123412340 0xa0000126 4 [0x37040dc0000257b,0x2a040680000268b,0x1c2015040580000389a],.s 0x80024000318470063122209c30c0c02060910004e0010098c000a0808006001000007,.s 0x3005000840a000102080140400924008400b101800018200009100010000a0812,.s 0x60001044d000c050001c106800805000500e00110020920dc08910409011c0303,.s 0x1000000050000000000804000408000000020008010001201400911010010a0009,.a 0xb2948a264590716634788051372435f51200142314230 0x80040146 5 [0x28a024400c18050803820200000656b,0x486024200027ab,0x2a18070803020240000489a],.s 0x5000500040000000400c80001000104000001020001cc0001000100d0011f]
def set18_24_64 : List Pair := (Classify.Pack.Term.reps18_24.drop 64).zip [.s 0x90000026100500a100000040005000c020248088108080c080c1100012d5e0005,.s 0x1031802110002011209830001040600200930008e01c00558011a00c808a0011c102c,.a 0xb2947a27489071880537f756061324514230123412340 0x40040000 8 [0xc08180000268b,0x101000169a],.s 0xa000a00000011085300a1000004440c2428280004050008820106058000020016102a,.a 0xb2947a27489071880537f756061234514230132413240 0x20020137 2 [0x80000169a],.s 0x1200050a1105c0061400810562004a00000aa30458020140c1007e000811211102141f,.s 0x80248018d00461210016001801808090100c0060510810001209e0c5900b841cc0215,.s 0x200022c0841020000110102080a08000042085110010889281618d90039091a020d]
def set18_24_72 : List Pair := (Classify.Pack.Term.reps18_24.drop 72).zip [.a 0x3026114025058798b4a656b7ab279af746024a694a692 0x120060000 5 [0x81180680502a9100a003018708021010006189,0x80400490c02282006104010800005345,0x200401610c08602016d04031800005378],.s 0x190120100c5102208000424081901210c8410010280041048cc03890af80004011e,.s 0x3010a020500110800002600200859014108240a3907c202200cdd03d902210116101f,.s 0xa0000012e000a04050800001404310000010100090201051900200002041d,.s 0x2000300063224c040a080004850200080000000098100104092410008908e0010c001b,.s 0x20200000a0000000a0084040108000014011000500000000900010050001000080011,.s 0x195120200c3102208060421109101210c840891028000090485038909f80004011e,.s 0x110a12052000120982040100080021008144910000041000ec09000109001a0401]
def set18_24_80 : List Pair := (Classify.Pack.Term.reps18_24.drop 80).zip [.s 0x30000110002010a0a00020004000009044400140041020124b000000c50080a1117,.s 0x4024400880000120a00c401600810000c00c0022110010200201903580031011e011e,.s 0x210488120a0044408401040889040c0120008104010209007111890029001a100a,.s 0x40205000c00000448008201e0081804000401004100000001226906d1001000000011,.s 0x303000300030000000002010000500002001500c0001508080001000110040119,.s 0x300010003000102010100010200020010008c001000dc08080001015009d4090c,.s 0x80100000b0007044503400182088402080002065c01510294082804d1039905de0301,.a 0xb264aa256990812816346357470523f51400132413240 0x12000057a 1 [0x70140430401c80c08082013a0401900000678a,0xa8100488300dc0801881000479b]]
def set18_24_88 : List Pair := (Classify.Pack.Term.reps18_24.drop 88).zip [.s 0x200120010b0100000053010302000041000108000910d40055001800d8006004440206,.s 0x100004221030009010800010302000a0001225300100581065500f02088003001c20514,.s 0x200006000a00080201112000020002110200c50405045008200201005103d4040d,.s 0x120000000503040004020601c000200a0204550884000100000000001010da010d,.s 0x600030505000300000305006201420012004302d100c500451828020000010204010b,.a 0xb2745a26479081281437f705161534f52300132413240 0x120030000 19 [0x650030f000a340012680000458a,0x6404451410828043324210510833e0209b40814d02018f04156c1000a679,0x640030f40089b000104004049ab],.s 0x2014420000001030000050104015a0000228302000080005d1820205800a004080513,.a 0xb2746a26459081281436f615070534f52300132413240 0x61010000 7 [0x1420081020009c0000458b,0x2440604018202010bc205c00241060102400409679,0x10200c1018000039ab]]
def set18_24_96 : List Pair := (Classify.Pack.Term.reps18_24.drop 96).zip [.s 0x30003000500040000000200d00002030200d100c5020c08080001000100d0011b,.s 0x2800000841030610444245020400d0002a02000284010d0084000800080178058c0017,.s 0x40000a0003220700140045030601d20528030a025400c1100d0828200911b0041e0509,.a 0xb2647a25469081281436f615070523f53400132413240 0xc0830000 2 [0x68608c08020080802040458b,0xe100342044020ae040080010000406679,0x2708118184303046840210412208084208079ab],.s 0x303000300030000000001000100500004001c00c0001c080800010100001c1101,.s 0x300120300030000060304005100300a0000580a9000080808000101000c1c1101,.s 0x801000100000a000a009204050610000d000524050202020900d800d80130010e0113,.s 0x20080000021080300028200000401240c008400c5008002101000000911f000120412]
def set18_24_104 : List Pair := (Classify.Pack.Term.reps18_24.drop 104).zip [.s 0x2820100210a2200008200050409050000a542400280021900480050101101020011,.s 0x4000005000001031200900664001104240001000002c110110020020800e1080c1100,.s 0x120000000600060006000000d9000c0a0000510a00040500000000030002040101,.a 0xb2547a245690812230676138481537f34500145714570 0xa0080000 1 [0x130c04c2019040740000469b,0x483000179a,0x3104070000028ab],.a 0xb274aa256890812813477053661524f53400142314230 0x20060147 1 [0x80000158b],.a 0xb264aa256990812813466157370524f53400142314230 0x2000014a 1 [],.a 0xb2a46a456990812816346237570324f35100142514250 0xe0080000 3 [0x400000158b,0x20600c0501d04023030118200141000678a,0x2040080300d0200901000c0000579b],.s 0x300000303180300090a0006060300240022005b09d0001108080001030016000501]
def set18_24_112 : List Pair := (Classify.Pack.Term.reps18_24.drop 112).zip [.a 0xb2745a245690812250366817483457f51300143714370 0xc0020000 1 [0x27060050806e080b00000469b,0x4f0c070100b41000379a,0x4f0c03c1015c100038ab],.s 0x400003004300030021020228060006002a00f60c0001c201062400008a00120109,.a 0xb2946a26489081681356f673070524514230123412340 0x40020000 8 [0x4080c0000278b,0x140000179a],.a 0x908161203803457352677b48a846b5f56a024a6b4a6b2 0x40020124 1 [0x10a051008180c20004145,0x18604080a080800004279],.s 0x2002402a01040120000001040080a0282400200e8000200020c20088800e801040026,.s 0x100000300070042020000000101090c002401f0080801d2010408280858002a00162409,.s 0x804000005850a1400a20281408101110c841008058210200481048100890414050f,.a 0xb2946a26489081681356f673070524512340142314230 0x20020000 4 [0xc0000178b]]
def set18_24_120 : List Pair := (Classify.Pack.Term.reps18_24.drop 120).zip [.s 0x400140601001408040461048c02010c00000902011600004d0019027808180112,.s 0x2080400000001004e0184040010890405022400110501100100d0008900e9041a070a,.a 0xb2945a245890816813466723570534f51200142314230 0x80040146 2 [0x6040501000278b,0x6020440000279a],.s 0x20200000a0209022e000005000a04003500600c6904010200125d05d00211011a0515,.s 0x2000100000a014800030082010108060044092200a8010404f8001208d8003001100524,.s 0x20220001b022b120a0a0a0102014e0466012000f819800412011a09d008520018253e,.s 0x1020902090102000a01890022030200240914013a01d4086a001402d0004801140d28,.s 0x2000a000200820a120083002300120c8240d000f203041122000002080062010e050a]
def set18_24_128 : List Pair := (Classify.Pack.Term.reps18_24.drop 128).zip [.s 0x14000ca22030102410300120202210a00b0098400b601d010420110005005400112250c,.s 0x188211400c0281100c008044056080000000001080110d1211c0091101101120011,.s 0xa00140508024c001009040490050200020ae100810001001c0000088129c60213]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_24_0 : good 18 openCases18_24 set18_24_0 = true := by decide +kernel
  private theorem pass18_24_8 : good 18 openCases18_24 set18_24_8 = true := by decide +kernel
  private theorem pass18_24_16 : good 18 openCases18_24 set18_24_16 = true := by decide +kernel
  private theorem pass18_24_24 : good 18 openCases18_24 set18_24_24 = true := by decide +kernel
  private theorem pass18_24_32 : good 18 openCases18_24 set18_24_32 = true := by decide +kernel
  private theorem pass18_24_40 : good 18 openCases18_24 set18_24_40 = true := by decide +kernel
  private theorem pass18_24_48 : good 18 openCases18_24 set18_24_48 = true := by decide +kernel
  private theorem pass18_24_56 : good 18 openCases18_24 set18_24_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_24_64 : good 18 openCases18_24 set18_24_64 = true := by decide +kernel
  private theorem pass18_24_72 : good 18 openCases18_24 set18_24_72 = true := by decide +kernel
  private theorem pass18_24_80 : good 18 openCases18_24 set18_24_80 = true := by decide +kernel
  private theorem pass18_24_88 : good 18 openCases18_24 set18_24_88 = true := by decide +kernel
  private theorem pass18_24_96 : good 18 openCases18_24 set18_24_96 = true := by decide +kernel
  private theorem pass18_24_104 : good 18 openCases18_24 set18_24_104 = true := by decide +kernel
  private theorem pass18_24_112 : good 18 openCases18_24 set18_24_112 = true := by decide +kernel
  private theorem pass18_24_120 : good 18 openCases18_24 set18_24_120 = true := by decide +kernel
  private theorem pass18_24_128 : good 18 openCases18_24 set18_24_128 = true := by decide +kernel
end
def table18_24 := set18_24_0 ++ set18_24_8 ++ set18_24_16 ++ set18_24_24 ++ set18_24_32 ++ set18_24_40 ++ set18_24_48 ++ set18_24_56 ++ set18_24_64 ++ set18_24_72 ++ set18_24_80 ++ set18_24_88 ++ set18_24_96 ++ set18_24_104 ++ set18_24_112 ++ set18_24_120 ++ set18_24_128
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_24 : Eliminate 18 Classify.Pack.Term.reps18_24 openCases18_24 := by
  exact Audit.Short.finish table18_24 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_24_0 pass18_24_8) pass18_24_16) pass18_24_24) pass18_24_32) pass18_24_40) pass18_24_48) pass18_24_56) pass18_24_64) pass18_24_72) pass18_24_80) pass18_24_88) pass18_24_96) pass18_24_104) pass18_24_112) pass18_24_120) pass18_24_128) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_24 : List Nat := []
theorem final18_24 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_24 retained18_24 :=
  finish18 _ _ _ screened18_24 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_25 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(2,8),(3,9),(3,10),(3,11),(4,9),(4,10),(4,11),(5,9)],[0,5,6,9,3,4,10,11,1,7,2,8],1649308,64)
end Orchard.Orbit
namespace Orchard.Stage
def s18_25_0 : List Triple := Classify.Keys.row 7 0x19027038045136235347
def s18_25_1 : List Triple := Classify.Keys.row 7 0x19027038045136234357
def s18_25_2 : List Triple := Classify.Keys.row 7 0x19027038045135236347
def s18_25_3 : List Triple := Classify.Keys.row 7 0x19027038045135234367
def s18_25_4 : List Triple := Classify.Keys.row 7 0x19027038045134236357
def s18_25_5 : List Triple := Classify.Keys.row 7 0x19027038045134235367
def s18_25_6 : List Triple := Classify.Keys.row 7 0x19027038045123347356
def s18_25_7 : List Triple := Classify.Keys.row 7 0x19027038045123346357
def s18_25_8 : List Triple := Classify.Keys.row 7 0x1902703405829b69a789
def s18_25_9 : List Triple := Classify.Keys.row 7 0x1902703405829b68979a
def s18_25_10 : List Triple := Classify.Keys.row 7 0x1902703405829b67989a
def s18_25_11 : List Triple := Classify.Keys.row 7 0x1902703405826979b89a
def s18_25_12 : List Triple := Classify.Keys.row 7 0x190270340582697899ab
def s18_25_13 : List Triple := Classify.Keys.row 7 0x19025038047136237345
def s18_25_14 : List Triple := Classify.Keys.row 7 0x19025038047136234357
def s18_25_15 : List Triple := Classify.Keys.row 7 0x19025038047135237346
def s18_25_16 : List Triple := Classify.Keys.row 7 0x19025038047135234367
def s18_25_17 : List Triple := Classify.Keys.row 7 0x19025038047134237356
def s18_25_18 : List Triple := Classify.Keys.row 7 0x19025038047134236357
def s18_25_19 : List Triple := Classify.Keys.row 7 0x19025038047123346357
def s18_25_20 : List Triple := Classify.Keys.row 7 0x19025038047123345367
def s18_25_21 : List Triple := Classify.Keys.row 7 0x1902403805729b69a789
def s18_25_22 : List Triple := Classify.Keys.row 7 0x1902403805729b68979a
def s18_25_23 : List Triple := Classify.Keys.row 7 0x1902403805729b67989a
def s18_25_24 : List Triple := Classify.Keys.row 7 0x190240380572796899ab
def s18_25_25 : List Triple := Classify.Keys.row 4 0x19027038045
def s18_25_26 : List Triple := Classify.Keys.row 4 0x19027034058
def s18_25_27 : List Triple := Classify.Keys.row 4 0x19025038047
def s18_25_28 : List Triple := Classify.Keys.row 4 0x19024038057
def s18_25_29 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_25_0 : List (List Triple) := [s18_25_0,s18_25_1,s18_25_2,s18_25_3,s18_25_4,s18_25_5,s18_25_6,s18_25_7]
private def maps18_25_0 : List Nat := [870092835985989356241925349572615,870092835985989356241925349572614,870092835985989356241925349572613,870092835985989356241925349572612,870092835985989356241925349572611,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608]
def kids18_25_1 : List (List Triple) := [s18_25_8,s18_25_9,s18_25_10,s18_25_11,s18_25_12]
private def maps18_25_1 : List Nat := [870092835702647367269745630117892,870092835985989356241925349572611,946151871716341401575525464670211,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608,946151871716341401575525464670210,946151871716341401575525464670209,946151871716341401575525464670208]
def kids18_25_2 : List (List Triple) := [s18_25_13,s18_25_14,s18_25_15,s18_25_16,s18_25_17,s18_25_18,s18_25_19,s18_25_20]
private def maps18_25_2 : List Nat := [870092835985989356241925349572615,870092835985989356241925349572614,870092835985989356241925349572613,870092835985989356241925349572612,870092835985989356241925349572611,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608]
def kids18_25_3 : List (List Triple) := [s18_25_21,s18_25_22,s18_25_23,s18_25_24]
private def maps18_25_3 : List Nat := [946033029479653554371227176665091,946033029479653554371227176665089,869973993465959520065447342112769,870092835985989356241925349572611,946033029479653554371227176665088,869973993465959520065447342112768,870092835985989356241925349572610,870092835985989356241925349572609,870092835985989356241925349572608,869973993465959520065447342112770,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_25_4 : List (List Triple) := [s18_25_25,s18_25_26,s18_25_27,s18_25_28]
private def maps18_25_4 : List Nat := [946014460661299458324714296967169,946144444359890400097436541124609,946014460377957469352534577512448,946144444076548411125256821669888,946014460661299458324714296967168,946144444359890400097436541124608,946007033021506467478621491560450,946025601839860563920958533664770,946007033021506467478621491560451,946144444076548411125256821669890,946007033021506467478621491560448,946125875258194314287095617159168,946125875258194314287095617159171,946125875258194314287095617159170,946007032738164478506441772105730,946025602123202552893138253119490,946014460661299458324714296967171,946144444359890400097436541124610,946007032738164478506441772105728,946125874974852325314915897704448,946133302897987305133188422565891,946125874974852325314915897704450,946014460377957469352534577512450,946025602123202552893138253119491,946014460661299458324714296967170,946144444359890400097436541124611,946007033021506467478621491560449,946125875258194314287095617159169,946133302897987305133188422565890,946133302614645316161008703111170,946025602123202552893138253119488,946025601839860563920958533664768,946025602123202552893138253119489,946133302897987305133188422565889,946133302614645316161008703111168,946133302897987305133188422565888,946033029762995543343406896119808,946033029762995543343406896119810,946033029762995543343406896119811,946033029479653554371227176665088,946033029479653554371227176665090,869973993465959520065447342112771,946033029762995543343406896119809,946151871716341401575525464670210,870092835985989356241925349572610,870092835702647367269745630117889,946151871716341401575525464670208,870092835985989356241925349572608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_25_0 : allSteps graph18_25.1 kids18_25_0 (starPaths graph18_25.1 s18_25_25 0xba9876542103 8) maps18_25_0 = true := by decide +kernel
  theorem branch18_25_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_25_0, Remainder graph18_25.1 B m keys) :
      Remainder graph18_25.1 s18_25_25 m keys :=
    reduce 0xba9876542103 8 maps18_25_0 pass18_25_0 h
  private theorem pass18_25_1 : allSteps graph18_25.1 kids18_25_1 (starPaths graph18_25.1 s18_25_26 0xba8765432109 8) maps18_25_1 = true := by decide +kernel
  theorem branch18_25_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_25_1, Remainder graph18_25.1 B m keys) :
      Remainder graph18_25.1 s18_25_26 m keys :=
    reduce 0xba8765432109 8 maps18_25_1 pass18_25_1 h
  private theorem pass18_25_2 : allSteps graph18_25.1 kids18_25_2 (starPaths graph18_25.1 s18_25_27 0xba9876542103 8) maps18_25_2 = true := by decide +kernel
  theorem branch18_25_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_25_2, Remainder graph18_25.1 B m keys) :
      Remainder graph18_25.1 s18_25_27 m keys :=
    reduce 0xba9876542103 8 maps18_25_2 pass18_25_2 h
  private theorem pass18_25_3 : allSteps graph18_25.1 kids18_25_3 (starPaths graph18_25.1 s18_25_28 0xba8765432109 8) maps18_25_3 = true := by decide +kernel
  theorem branch18_25_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_25_3, Remainder graph18_25.1 B m keys) :
      Remainder graph18_25.1 s18_25_28 m keys :=
    reduce 0xba8765432109 8 maps18_25_3 pass18_25_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_25_4LL : allSteps graph18_25.1 kids18_25_4 (List.take 12 (List.take 24 (starPaths graph18_25.1 s18_25_29 0xba9876543210 8))) (List.take 12 (List.take 24 maps18_25_4)) = true := by decide +kernel
  private theorem pass18_25_4LR : allSteps graph18_25.1 kids18_25_4 (List.drop 12 (List.take 24 (starPaths graph18_25.1 s18_25_29 0xba9876543210 8))) (List.drop 12 (List.take 24 maps18_25_4)) = true := by decide +kernel
  private theorem pass18_25_4L : allSteps graph18_25.1 kids18_25_4 (List.take 24 (starPaths graph18_25.1 s18_25_29 0xba9876543210 8)) (List.take 24 maps18_25_4) = true := divide 12 pass18_25_4LL pass18_25_4LR
  private theorem pass18_25_4RL : allSteps graph18_25.1 kids18_25_4 (List.take 12 (List.drop 24 (starPaths graph18_25.1 s18_25_29 0xba9876543210 8))) (List.take 12 (List.drop 24 maps18_25_4)) = true := by decide +kernel
  private theorem pass18_25_4RR : allSteps graph18_25.1 kids18_25_4 (List.drop 12 (List.drop 24 (starPaths graph18_25.1 s18_25_29 0xba9876543210 8))) (List.drop 12 (List.drop 24 maps18_25_4)) = true := by decide +kernel
  private theorem pass18_25_4R : allSteps graph18_25.1 kids18_25_4 (List.drop 24 (starPaths graph18_25.1 s18_25_29 0xba9876543210 8)) (List.drop 24 maps18_25_4) = true := divide 12 pass18_25_4RL pass18_25_4RR
  private theorem pass18_25_4 : allSteps graph18_25.1 kids18_25_4 (starPaths graph18_25.1 s18_25_29 0xba9876543210 8) maps18_25_4 = true := divide 24 pass18_25_4L pass18_25_4R
  theorem branch18_25_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_25_4, Remainder graph18_25.1 B m keys) :
      Remainder graph18_25.1 s18_25_29 m keys :=
    reduce 0xba9876543210 8 maps18_25_4 pass18_25_4 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_25 : List Nat := [0x7ab68b67956a45837829a25b24723619b18a146135089057034012,0x79a67b58b56a4783682ab26924523719b18a146135089057034012,0x7ab67958b56a47836829a26b24523719b18a146135089057034012,0x79a68a67b58b45637829b25a2472361ab169148135089057034012,0x7ab68b67958a45637829a25b24723619b16a148135089057034012,0x79a78b58a56b46736829b26a2452371ab169148135089057034012,0x79a78b58a56b4673682ab26924523719b16a148135089057034012,0x79a68a67b58b4563782ab26924723519b15a148136089057034012,0x7ab68a67958b45637829a26b24723519b15a148136089057034012,0x79a78b68a56b4673582ab26924523719b15a148136089057034012,0x8ab67957a56b46837829a27b24523619b16a158134089047035012,0x69a67b58b57a4683782ab27924523619b18a156134089047035012,0x6ab67958b57a46837829a27b24523619b18a156134089047035012,0x78b6ab67957a45836829a25b24623719b18a156134089047035012,0x79b78a6ab56745836829a25b24623718b16915a134089047035012,0x69a67b58b57a4683782ab27925623419b18a145136089047035012,0x6ab67958b57a46837829a27b25623419b18a145136089047035012,0x79a67b58b56a4683782ab26925723419b18a145136089047035012,0x7ab67958b56a46837829a26b25723419b18a145136089047035012,0x79a6ab58b56746837827b26925a23419b18a145136089047035012,0x78b6ab67957a56834829a25b24623719b18a145136089047035012,0x7ab68b67957856a34829a25b24623719b18a145136089047035012,0x79a68a67b58b4563782ab26925723419b15a148136089047035012,0x7ab68a67958b45637829a26b25723419b15a148136089047035012,0x79a78b58a56b46836729b26a2572341ab169145138089047035012,0x79a78b58a56b4683672ab26925723419b16a145138089047035012,0x8ab79a57856b46836727b26925a23419b16a145138089047035012,0x78a69a68b57b4583672ab27925623419b15a146138089047035012,0x79a78b68a56b4583672ab26925723419b15a146138089047035012,0x8ab79a67b56a47835834626925b23719b16814512a089057024013,0x79a78b6ab58a46735634826925b23719b16814512a089057024013,0x79a68a67b5ab47835834629b25623718b16914512a089057024013,0x8ab79a67b56a47836834526925b23719b15814612a089057024013,0x79a67b58b56a4783683452ab26923719b18a146125089057024013,0x7ab67958b56a47836834529a26b23719b18a146125089057024013,0x79a78b58a56b46736834529b26a2371ab169148125089057024013,0x79a78b58a56b4673683452ab26923719b16a148125089057024013,0x79a78b6ab58a46736834526925b23719b15614812a089057024013,0x79a78b6ab58a46736834529b25623716915b14812a089057024013,0x78a68b6795ab45635834729a27b23619b16a148125089057024013]
theorem sub18_25 : reps18_25 ⊆ reps18_25 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_25_0 : Remainder graph18_25.1 s18_25_0 18 reps18_25 :=
    close reps18_25 [x13,x22,x39,x11,x14,x17,x19,x27,x24,x28,x46,x45,x47,x49,x57,x51,x56,x58,x53,x60,x52,x54,x61] [870066838961158291009136063152154, 946125874974852325314915897704474, 946125874974852325314915897704472, 946125874974852325314915897704473, 870066838961158291009136063152152, 870066838961158291009136063152153, 946125874974852325314915897704463, 946125874974852325314915897704464, 946125874974852325314915897704465, 946125874974852325314915897704466, 946125874974852325314915897704467, 339753062891350117320261812502539, 870066838961158291009136063152143, 870066838961158291009136063152144, 870066838961158291009136063152145, 870066838961158291009136063152146, 870066838961158291009136063152147, 263694026877656353230458613547019] sub18_25 (by decide +kernel)
  theorem end18_25_1 : Remainder graph18_25.1 s18_25_1 18 reps18_25 :=
    close reps18_25 [x13,x40,x11,x14,x19,x23,x27,x24,x28,x45,x47,x49,x57,x56,x58,x53,x52,x54] [870066838961158291009136063152138, 946125874974852325314915897704458, 946125874974852325314915897704459, 946125874974852325314915897704460, 870066838961158291009136063152139, 870066838961158291009136063152140] sub18_25 (by decide +kernel)
  theorem end18_25_2 : Remainder graph18_25.1 s18_25_2 18 reps18_25 :=
    close reps18_25 [x22,x39,x15,x17,x23,x27,x46,x45,x47,x57,x51,x56,x58,x53,x60] [946125874974852325314915897704476, 870066838961158291009136063152155, 946125874974852325314915897704475, 870066838961158291009136063152156] sub18_25 (by decide +kernel)
  theorem end18_25_3 : Remainder graph18_25.1 s18_25_3 18 reps18_25 :=
    close reps18_25 [x40,x13,x11,x17,x23,x27,x46,x45,x47,x57,x53,x60,x54] [946125874974852325314915897704461, 870066838961158291009136063152142, 870066838961158291009136063152141, 946125874974852325314915897704462] sub18_25 (by decide +kernel)
  theorem end18_25_4 : Remainder graph18_25.1 s18_25_4 18 reps18_25 :=
    close reps18_25 [x22] [] sub18_25 (by decide +kernel)
  theorem end18_25_5 : Remainder graph18_25.1 s18_25_5 18 reps18_25 :=
    close reps18_25 [x22,x40,x11,x14,x15,x17,x27,x46,x45,x47,x57,x53,x54,x61] [946125874974852325314915897704468, 946125874974852325314915897704469, 870066838961158291009136063152148, 870066838961158291009136063152149] sub18_25 (by decide +kernel)
  theorem end18_25_6 : Remainder graph18_25.1 s18_25_6 18 reps18_25 :=
    close reps18_25 [x22,x13,x14,x15,x23,x27,x46,x57,x51,x58,x53,x60,x52,x61] [870066838961158291009136063152150, 870066838961158291009136063152151, 946125874974852325314915897704470, 946125874974852325314915897704471] sub18_25 (by decide +kernel)
  theorem end18_25_7 : Remainder graph18_25.1 s18_25_7 18 reps18_25 :=
    close reps18_25 [x22] [] sub18_25 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_25_8 : Remainder graph18_25.1 s18_25_8 18 reps18_25 :=
    close reps18_25 [x28,x21,x22,x33,x34,x40,x41] [] sub18_25 (by decide +kernel)
  theorem end18_25_9 : Remainder graph18_25.1 s18_25_9 18 reps18_25 :=
    close reps18_25 [x34,x21,x22,x28,x33,x12,x31,x40,x41,x13,x38,x59,x61,x19,x49,x20] [946125875258194314287095617159172, 946125875258194314287095617159168, 946125875258194314287095617159176, 946125874974852325314915897704450, 946125874974852325314915897704452, 946125874974852325314915897704456, 946125875258194314287095617159170, 946125874974852325314915897704448] sub18_25 (by decide +kernel)
  theorem end18_25_10 : Remainder graph18_25.1 s18_25_10 18 reps18_25 :=
    close reps18_25 [x33,x21,x22,x28,x34,x12,x31,x40,x41,x13,x38,x58,x62,x19,x49,x20,x50] [946125874974852325314915897704454, 946125874974852325314915897704457, 946125875258194314287095617159175, 946125874974852325314915897704449, 946125874974852325314915897704455, 946125875258194314287095617159174, 946125875258194314287095617159169, 946125875258194314287095617159177] sub18_25 (by decide +kernel)
  theorem end18_25_11 : Remainder graph18_25.1 s18_25_11 18 reps18_25 :=
    close reps18_25 [x21,x22,x28,x33,x34,x12,x31,x40,x41,x13,x38,x56,x58,x62,x19,x20,x50] [946125874974852325314915897704453, 946125874974852325314915897704451, 946125875258194314287095617159171, 946125875258194314287095617159173] sub18_25 (by decide +kernel)
  theorem end18_25_12 : Remainder graph18_25.1 s18_25_12 18 reps18_25 :=
    close reps18_25 [x21,x22,x28] [] sub18_25 (by decide +kernel)
  theorem end18_25_13 : Remainder graph18_25.1 s18_25_13 18 reps18_25 :=
    close reps18_25 [x13,x22,x39,x11,x14,x17,x19,x27,x24,x28,x46,x45,x47,x49,x57,x51,x56,x58,x53,x60,x52,x54,x61] [946007033021506467478621491560480, 869947997007812433172841657008160, 869947997007812433172841657008162, 869947997007812433172841657008161, 946007033021506467478621491560482, 946007033021506467478621491560481, 339753062891350117320261812502544, 869947997007812433172841657008166, 869947997007812433172841657008164, 869947997007812433172841657008163, 869947997007812433172841657008165, 339753062891350117320261812502540, 263694026877656353230458613547024, 946007033021506467478621491560486, 946007033021506467478621491560484, 946007033021506467478621491560483, 946007033021506467478621491560485, 263694026877656353230458613547020] sub18_25 (by decide +kernel)
  theorem end18_25_14 : Remainder graph18_25.1 s18_25_14 18 reps18_25 :=
    close reps18_25 [x13,x38,x39,x11,x14,x17,x25,x27,x24,x45,x47,x57,x51,x56,x58,x53,x60,x63,x52,x54] [339753062891350117320261812502551, 339753062891350117320261812502536, 263694026877656353230458613547031, 263694026877656353230458613547016, 339753062891350117320261812502546, 263812869397686459227089094197283, 339871905411380223316892293152792, 263812869397686459227089094197253, 263694026877656353230458613547010, 263694026877656353230458613547042, 263694026877656353230458613547026, 339871905411380223316892293152803, 263812869397686459227089094197272, 339871905411380223316892293152773, 339753062891350117320261812502530, 339753062891350117320261812502562] sub18_25 (by decide +kernel)
  theorem end18_25_15 : Remainder graph18_25.1 s18_25_15 18 reps18_25 :=
    close reps18_25 [x22,x38,x15,x17,x19,x27,x24,x28,x46,x45,x49,x57,x51,x56,x58,x53,x60] [946007033021506467478621491560477, 869947997007812433172841657008157, 339753062891350117320261812502567, 946007033021506467478621491560479, 263694026877656353230458613547047, 869947997007812433172841657008159] sub18_25 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_25_16 : Remainder graph18_25.1 s18_25_16 18 reps18_25 :=
    close reps18_25 [x13,x38,x11,x15,x17,x19,x25,x27,x24,x28,x46,x45,x47,x49,x57,x56,x53,x60,x63,x52] [263812869397686459227089094197251, 339753062891350117320261812502532, 339871905411380223316892293152771, 263694026877656353230458613547012, 339753062891350117320261812502549, 263694026877656353230458613547029, 946007033021506467478621491560487, 339753062891350117320261812502528, 869947997007812433172841657008167, 263694026877656353230458613547008] sub18_25 (by decide +kernel)
  theorem end18_25_17 : Remainder graph18_25.1 s18_25_17 18 reps18_25 :=
    close reps18_25 [x22,x38,x11,x14,x15,x27,x46,x57,x51,x56,x53,x60,x54,x61] [869947997007812433172841657008158, 339753062891350117320261812502538, 946007033021506467478621491560478, 263694026877656353230458613547018] sub18_25 (by decide +kernel)
  theorem end18_25_18 : Remainder graph18_25.1 s18_25_18 18 reps18_25 :=
    close reps18_25 [x22] [] sub18_25 (by decide +kernel)
  theorem end18_25_19 : Remainder graph18_25.1 s18_25_19 18 reps18_25 :=
    close reps18_25 [x22] [] sub18_25 (by decide +kernel)
  theorem end18_25_20 : Remainder graph18_25.1 s18_25_20 18 reps18_25 :=
    close reps18_25 [x22,x13,x14,x15,x19,x25,x27,x28,x46,x45,x47,x49,x57,x56,x53,x60,x52,x61] [339753062891350117320261812502548, 263694026877656353230458613547028, 339871905128037964128735938101262, 339753062891350117320261812502541, 263812869114344200038932739145742, 263694026877656353230458613547021] sub18_25 (by decide +kernel)
  theorem end18_25_21 : Remainder graph18_25.1 s18_25_21 18 reps18_25 :=
    close reps18_25 [x40,x21,x25,x28,x11,x23,x30,x33,x12,x31,x41,x13,x38,x58,x61,x62,x20,x50] [339753062891350117320261812502553, 339753062891350117320261812502556, 339753062891350117320261812502545, 339753062891350117320261812502550, 339753062891350117320261812502547, 339753062891350117320261812502554] sub18_25 (by decide +kernel)
  theorem end18_25_22 : Remainder graph18_25.1 s18_25_22 18 reps18_25 :=
    close reps18_25 [x25,x21,x28,x11,x23,x30,x33,x12,x31,x40,x41,x13,x38,x56,x61,x65,x20,x50] [263812869397686459227089094197285, 263812869397686459227089094197280, 263812869397686459227089094197277, 263812869397686459227089094197278, 263812869397686459227089094197281, 263812869397686459227089094197284] sub18_25 (by decide +kernel)
  theorem end18_25_23 : Remainder graph18_25.1 s18_25_23 18 reps18_25 :=
    close reps18_25 [x25,x21,x28,x11,x23,x30,x33,x12,x31,x40,x13,x38] [] sub18_25 (by decide +kernel)
  theorem end18_25_24 : Remainder graph18_25.1 s18_25_24 18 reps18_25 :=
    close reps18_25 [x33,x21,x28,x29,x30,x12,x31,x40,x41,x13,x38,x56,x58,x59,x61,x62,x19,x49,x20,x50] [263812869397686459227089094197249, 339871905411380223316892293152769, 263812869397686459227089094197254, 339871905411380223316892293152774, 263812869397686459227089094197257, 263812869397686459227089094197255, 339871905411380223316892293152777, 339871905411380223316892293152775] sub18_25 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_25_0 : Remainder graph18_25.1 s18_25_25 18 reps18_25 := by
    apply branch18_25_0
    unfold kids18_25_0
    exact List.forall_mem_cons.mpr ⟨end18_25_0,List.forall_mem_cons.mpr ⟨end18_25_1,List.forall_mem_cons.mpr ⟨end18_25_2,List.forall_mem_cons.mpr ⟨end18_25_3,List.forall_mem_cons.mpr ⟨end18_25_4,List.forall_mem_cons.mpr ⟨end18_25_5,List.forall_mem_cons.mpr ⟨end18_25_6,List.forall_mem_cons.mpr ⟨end18_25_7,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_25_1 : Remainder graph18_25.1 s18_25_26 18 reps18_25 := by
    apply branch18_25_1
    unfold kids18_25_1
    exact List.forall_mem_cons.mpr ⟨end18_25_8,List.forall_mem_cons.mpr ⟨end18_25_9,List.forall_mem_cons.mpr ⟨end18_25_10,List.forall_mem_cons.mpr ⟨end18_25_11,List.forall_mem_cons.mpr ⟨end18_25_12,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_25_2 : Remainder graph18_25.1 s18_25_27 18 reps18_25 := by
    apply branch18_25_2
    unfold kids18_25_2
    exact List.forall_mem_cons.mpr ⟨end18_25_13,List.forall_mem_cons.mpr ⟨end18_25_14,List.forall_mem_cons.mpr ⟨end18_25_15,List.forall_mem_cons.mpr ⟨end18_25_16,List.forall_mem_cons.mpr ⟨end18_25_17,List.forall_mem_cons.mpr ⟨end18_25_18,List.forall_mem_cons.mpr ⟨end18_25_19,List.forall_mem_cons.mpr ⟨end18_25_20,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_25_3 : Remainder graph18_25.1 s18_25_28 18 reps18_25 := by
    apply branch18_25_3
    unfold kids18_25_3
    exact List.forall_mem_cons.mpr ⟨end18_25_21,List.forall_mem_cons.mpr ⟨end18_25_22,List.forall_mem_cons.mpr ⟨end18_25_23,List.forall_mem_cons.mpr ⟨end18_25_24,(by simp)⟩⟩⟩⟩
  private theorem joined18_25_4 : Remainder graph18_25.1 s18_25_29 18 reps18_25 := by
    apply branch18_25_4
    unfold kids18_25_4
    exact List.forall_mem_cons.mpr ⟨joined18_25_0,List.forall_mem_cons.mpr ⟨joined18_25_1,List.forall_mem_cons.mpr ⟨joined18_25_2,List.forall_mem_cons.mpr ⟨joined18_25_3,(by simp)⟩⟩⟩⟩
end
theorem checked18_25 : Pack.Checked graph18_25.1 18 reps18_25 :=
  Orchard.Stage.finish joined18_25_4
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_25L : passes 18 (reps18_25.take 20) = true := by decide +kernel
  private theorem good18_25R : passes 18 (reps18_25.drop 20) = true := by decide +kernel
  private theorem good18_25 : passes 18 reps18_25 = true := divide 20 good18_25L good18_25R
end
theorem valid18_25 : ∀ k ∈ reps18_25, Packing (Keys.row 18 k) := sound good18_25
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_25 : List Nat := []
def set18_25_0 : List Pair := (Classify.Pack.Term.reps18_25.drop 0).zip [.s 0x210082030300021201000a00400016086a1104000601f000480000010200162189,.s 0x20206045103830000098109120002000208e008420086005215f0088800ea0100402f,.s 0x6000003210000092000500000000408080000090601500450030000020004111b,.s 0x1002b01a01040104100030808048200060050112000140c2a0108088801e801024080,.a 0xb1925a162990867814377052462345f51300123412340 0x20020126 1 [0xc0000158a],.s 0x181211200000000080101100984005400042134018001c005100090111000106189,.s 0x282220000410002000121420900001400c608120080010201a400801112011c4502,.a 0xb192aa156890826814377052461345f52300123412340 0xc0000126 20 [0x60802c0000258b,0x2e0813c0000267b,0x50603c080c4080700000479a]]
def set18_25_8 : List Pair := (Classify.Pack.Term.reps18_25.drop 8).zip [.s 0x10300010209018201020110056001020012010a0046045400ec00d0001a001a0548,.s 0x100400003000201020100001400a001c60106210001120006005a210801e8000a2313,.a 0xb1927a1629908677048381546f6230413520123512350 0x20000129 2 [0x81000156b,0xc0000157a],.s 0x8200631281000308211826028000da00ce090800080902001c0a040130081022e6,.s 0x10902210321032203020060096000120010012809280032010c0584082a01103814,.s 0x3000301451100000101231044000600e408900028012809f000120354002201021230,.s 0x11005300120122100202222106180401f0007200200b18185001042210051800162582,.s 0xc300221281030308031820108008d2001811020004004801b800040130090420e3]
def set18_25_16 : List Pair := (Classify.Pack.Term.reps18_25.drop 16).zip [.s 0x2100800000120001000000002000400802000011020002000201f200100008010420ec,.s 0x21030000001103010101000008100008800000002000260040005800100010000800cc,.a 0xb1926a18299086783746f613070425451230123512350 0x40040129 2 [0x608140000258b],.s 0x140003024102220002026200300900112800140806030600f001e00a80001800041600,.s 0x3000303130311016000020046000601e200f400220926015201f60910000800161079,.s 0x2000002000203030301000c00600172000c01000006004200420090000a01182101,.s 0x3002b0382004202411202110000a801f00112092805920902085809000000011e6136,.s 0x3002203420203000310021118006001e20116012800500104090a0080001200180303]
def set18_25_24 : List Pair := (Classify.Pack.Term.reps18_25.drop 24).zip [.s 0x3000300120042080001010900090000f0000000300890040400100010000a00022400,.s 0x1100410800020200100880000a00000904090404e000040010000a010224e0,.s 0x1001050012002200010b600018038021080000010003540042000200c4002804002266,.s 0x4100c00042000100001108080000400100180800840040000200040020000240ce,.a 0xb192aa156890826813456147370425f42300123512350 0x60060128 4 [0x101000156b,0x1810080000278b,0x1020201000279a],.a 0xb1925a125690826681348354770523f51400132413240 0x200020000 271 [0x11c610805e67820153840000367b,0x76c08a020d644009d44180ab9208012338200c3fc0000679a,0x1db0008047f802009800000038ab],.s 0x200c9210a2101418000061108002a0048022521210315020118ac21091170010e0419,.a 0xb1829a126890816835477052362534f51400132413240 0xe0040000 1 [0x50500384006830128200f810050000065ab,0x546021c4028c300dc50144200541000667b]]
def set18_25_32 : List Pair := (Classify.Pack.Term.reps18_25.drop 32).zip [.s 0x10100000102050126010002000100021100280020021c0014021800f8090e0409,.s 0x6045003810000098400160911000008080841008400514560088000010100040b,.s 0x1011600400061010408240006080000410a09092108210008217c0a5908f000100014,.s 0x181211100000000080400040111098100012135018002c004480091101100100113,.s 0x11004100000804000600110880000009000900020105f00011000001100110,.s 0x288210a210342850006010200090069021c0100000512010cac00801110040e000a,.s 0x142000000000005000601022003000302b00005000502b00000208100010012000a,.s 0x202030101000100010000000200210163008001300000000800c2009800f101060009]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_25_0 : good 18 openCases18_25 set18_25_0 = true := by decide +kernel
  private theorem pass18_25_8 : good 18 openCases18_25 set18_25_8 = true := by decide +kernel
  private theorem pass18_25_16 : good 18 openCases18_25 set18_25_16 = true := by decide +kernel
  private theorem pass18_25_24 : good 18 openCases18_25 set18_25_24 = true := by decide +kernel
  private theorem pass18_25_32 : good 18 openCases18_25 set18_25_32 = true := by decide +kernel
end
def table18_25 := set18_25_0 ++ set18_25_8 ++ set18_25_16 ++ set18_25_24 ++ set18_25_32
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_25 : Eliminate 18 Classify.Pack.Term.reps18_25 openCases18_25 := by
  exact Audit.Short.finish table18_25 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_25_0 pass18_25_8) pass18_25_16) pass18_25_24) pass18_25_32) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_25 : List Nat := []
theorem final18_25 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_25 retained18_25 :=
  finish18 _ _ _ screened18_25 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_26 : Certificate := ([(0,6),(1,7),(2,8),(3,9),(3,10),(3,11),(4,9),(4,10),(4,11),(5,9),(5,10),(5,11)],[0,6,1,7,2,8,3,4,5,9,10,11],2017212,3456)
end Orchard.Orbit
namespace Orchard.Stage
def s18_26_0 : List Triple := Classify.Keys.row 7 0x38136237345047148246
def s18_26_1 : List Triple := Classify.Keys.row 7 0x38136237345047124468
def s18_26_2 : List Triple := Classify.Keys.row 7 0x38136235347045148246
def s18_26_3 : List Triple := Classify.Keys.row 7 0x38136235347045124468
def s18_26_4 : List Triple := Classify.Keys.row 7 0x38136235347024148456
def s18_26_5 : List Triple := Classify.Keys.row 7 0x38136235347024145468
def s18_26_6 : List Triple := Classify.Keys.row 7 0x38136235347014246458
def s18_26_7 : List Triple := Classify.Keys.row 7 0x38135236347045124468
def s18_26_8 : List Triple := Classify.Keys.row 4 0x38136237345
def s18_26_9 : List Triple := Classify.Keys.row 4 0x38136235347
def s18_26_10 : List Triple := Classify.Keys.row 4 0x38135236347
def s18_26_11 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_26_0 : List (List Triple) := [s18_26_0,s18_26_1]
private def maps18_26_0 : List Nat := [946113573227435214442111896158209,946130981760275294394526294622209,784398525797759662751807016910849,784360227025511486584366196195328]
def kids18_26_1 : List (List Triple) := [s18_26_2,s18_26_3,s18_26_4,s18_26_5,s18_26_6]
private def maps18_26_1 : List Nat := [784526420470583567647923035701252,784526420470583567647923035701251,784526420470583567647923035701250,784526420470583567647923035701249,784526420470583567647923035701248]
def kids18_26_2 : List (List Triple) := [s18_26_7]
private def maps18_26_2 : List Nat := [946112412658579209041857065811968,945993106194404299934416987619328,946032565535508481440265105932288,784526420470583567647923035701248]
def kids18_26_3 : List (List Triple) := [s18_26_8,s18_26_9,s18_26_10]
private def maps18_26_3 : List Nat := [946011675296100385262347206279169,946007033021506467478621491560449,946007033021506467478621491560450,946143283791034394783768253677569,946151407772196328644563393937409,946125875258194314287095617159170,946125875258194314287095617159168,946032565535508481440265105932289,946125875258194314287095617159169,946007033021506467478621491560448,946024441554346547579469965672449,946130517532788232070821331877889,946104520791299156267883460067329,946025602123202552893138253119490,946025602123202552893138253119489,945994730990747367658376780709889,946033029762995543343406896119810,946132838670500243230046632378369,946033029762995543343406896119808,946033029762995543343406896119809,946125411030707252383953826971649,946025602123202552893138253119488,945987303350954376812283975303169,946111948431092146718152103067649,946031404966652476077118798184450,946105681360155161668138290413569,946031404966652476077118798184449,945994266763260305730495980371969,946113108999948152514231095820289,946142819563547332855887453339649,946023977326859485651589165334529,946150247203340323281417086189569,945986839123467314884403174965249,946150247203340323281417086189570,946031869194139538004999598522370,945993570421891362258121950363649,946123554120482303968996661772289,946104985018786218591588422811649,945986142782098371807853307363329,946012139523587447586052169023489,946130981760275294394526294622209,946004711883794457160522536173569,946112412658579209041857065811969,946150711430827385209297886527490,946014460661299458324714296967168,946031869194139538004999598522369,946123089892995241645291699027969,946143980132403338194294750937089,946025137895715490989996462931969,946014460661299458324714296967169,946133302897987305133188422565889,946014460661299458324714296967170,946133302897987305133188422565890,946004247656307394836817573429249,946150711430827385209297886527489,946133302897987305133188422565888,946144444359890400097436541124608,946106145587642223596019090751489,945993106194404299934416987619329,946144444359890400097436541124609,946144444359890400097436541124610,945985678554611309484148344619009,946013996433812396421572506779649,784360222492039663029490684919810,946113573227435214442111896158209,946006568794019405575479701372929,784381112731447759120822041673729,784360222492039663029490684919808]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_26_0 : allSteps graph18_26.1 kids18_26_0 (starPaths graph18_26.1 s18_26_8 0xba9876532104 8) maps18_26_0 = true := by decide +kernel
  theorem branch18_26_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_26_0, Remainder graph18_26.1 B m keys) :
      Remainder graph18_26.1 s18_26_8 m keys :=
    reduce 0xba9876532104 8 maps18_26_0 pass18_26_0 h
  private theorem pass18_26_1 : allSteps graph18_26.1 kids18_26_1 (starPaths graph18_26.1 s18_26_9 0xba9876532104 8) maps18_26_1 = true := by decide +kernel
  theorem branch18_26_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_26_1, Remainder graph18_26.1 B m keys) :
      Remainder graph18_26.1 s18_26_9 m keys :=
    reduce 0xba9876532104 8 maps18_26_1 pass18_26_1 h
  private theorem pass18_26_2 : allSteps graph18_26.1 kids18_26_2 (starPaths graph18_26.1 s18_26_10 0xba9876532104 8) maps18_26_2 = true := by decide +kernel
  theorem branch18_26_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_26_2, Remainder graph18_26.1 B m keys) :
      Remainder graph18_26.1 s18_26_10 m keys :=
    reduce 0xba9876532104 8 maps18_26_2 pass18_26_2 h
  private theorem pass18_26_3LLL : allSteps graph18_26.1 kids18_26_3 (List.take 8 (List.take 17 (List.take 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)))) (List.take 8 (List.take 17 (List.take 34 maps18_26_3))) = true := by decide +kernel
  private theorem pass18_26_3LLR : allSteps graph18_26.1 kids18_26_3 (List.drop 8 (List.take 17 (List.take 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)))) (List.drop 8 (List.take 17 (List.take 34 maps18_26_3))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_26_3LL : allSteps graph18_26.1 kids18_26_3 (List.take 17 (List.take 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8))) (List.take 17 (List.take 34 maps18_26_3)) = true := divide 8 pass18_26_3LLL pass18_26_3LLR
  private theorem pass18_26_3LRL : allSteps graph18_26.1 kids18_26_3 (List.take 8 (List.drop 17 (List.take 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)))) (List.take 8 (List.drop 17 (List.take 34 maps18_26_3))) = true := by decide +kernel
  private theorem pass18_26_3LRR : allSteps graph18_26.1 kids18_26_3 (List.drop 8 (List.drop 17 (List.take 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)))) (List.drop 8 (List.drop 17 (List.take 34 maps18_26_3))) = true := by decide +kernel
  private theorem pass18_26_3LR : allSteps graph18_26.1 kids18_26_3 (List.drop 17 (List.take 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8))) (List.drop 17 (List.take 34 maps18_26_3)) = true := divide 8 pass18_26_3LRL pass18_26_3LRR
  private theorem pass18_26_3L : allSteps graph18_26.1 kids18_26_3 (List.take 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)) (List.take 34 maps18_26_3) = true := divide 17 pass18_26_3LL pass18_26_3LR
  private theorem pass18_26_3RLL : allSteps graph18_26.1 kids18_26_3 (List.take 8 (List.take 17 (List.drop 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)))) (List.take 8 (List.take 17 (List.drop 34 maps18_26_3))) = true := by decide +kernel
  private theorem pass18_26_3RLR : allSteps graph18_26.1 kids18_26_3 (List.drop 8 (List.take 17 (List.drop 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)))) (List.drop 8 (List.take 17 (List.drop 34 maps18_26_3))) = true := by decide +kernel
  private theorem pass18_26_3RL : allSteps graph18_26.1 kids18_26_3 (List.take 17 (List.drop 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8))) (List.take 17 (List.drop 34 maps18_26_3)) = true := divide 8 pass18_26_3RLL pass18_26_3RLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_26_3RRL : allSteps graph18_26.1 kids18_26_3 (List.take 8 (List.drop 17 (List.drop 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)))) (List.take 8 (List.drop 17 (List.drop 34 maps18_26_3))) = true := by decide +kernel
  private theorem pass18_26_3RRR : allSteps graph18_26.1 kids18_26_3 (List.drop 8 (List.drop 17 (List.drop 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)))) (List.drop 8 (List.drop 17 (List.drop 34 maps18_26_3))) = true := by decide +kernel
  private theorem pass18_26_3RR : allSteps graph18_26.1 kids18_26_3 (List.drop 17 (List.drop 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8))) (List.drop 17 (List.drop 34 maps18_26_3)) = true := divide 8 pass18_26_3RRL pass18_26_3RRR
  private theorem pass18_26_3R : allSteps graph18_26.1 kids18_26_3 (List.drop 34 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8)) (List.drop 34 maps18_26_3) = true := divide 17 pass18_26_3RL pass18_26_3RR
  private theorem pass18_26_3 : allSteps graph18_26.1 kids18_26_3 (starPaths graph18_26.1 s18_26_11 0xba9876542103 8) maps18_26_3 = true := divide 34 pass18_26_3L pass18_26_3R
  theorem branch18_26_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_26_3, Remainder graph18_26.1 B m keys) :
      Remainder graph18_26.1 s18_26_11 m keys :=
    reduce 0xba9876542103 8 maps18_26_3 pass18_26_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_26 : List Nat := [0x78a68b67945635834729a27b23619b16a1481250ab089057024013]
theorem sub18_26 : reps18_26 ⊆ reps18_26 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_26_0 : Remainder graph18_26.1 s18_26_0 18 reps18_26 :=
    close reps18_26 [x4,x0,x1,x8,x9,x11,x14,x18,x19,x23] [] sub18_26 (by decide +kernel)
  theorem end18_26_1 : Remainder graph18_26.1 s18_26_1 18 reps18_26 :=
    close reps18_26 [x4,x0,x1,x8,x9,x14,x17,x18,x19,x23,x27,x28] [] sub18_26 (by decide +kernel)
  theorem end18_26_2 : Remainder graph18_26.1 s18_26_2 18 reps18_26 :=
    close reps18_26 [x14] [] sub18_26 (by decide +kernel)
  theorem end18_26_3 : Remainder graph18_26.1 s18_26_3 18 reps18_26 :=
    close reps18_26 [x14,x45,x0,x1,x6,x8,x9,x18,x19,x24,x25,x53,x54,x56,x60,x61] [789160803757264789012073236758528, 941278875784652604296153866272768, 784407114006408658540482957508608, 946032565535508481440265105932288, 860466150020102439518783752470528, 869973529521814447134485271379968] sub18_26 (by decide +kernel)
  theorem end18_26_4 : Remainder graph18_26.1 s18_26_4 18 reps18_26 :=
    close reps18_26 [x14,x47,x6,x8,x9,x11,x18,x19,x24,x25,x27,x28,x52,x51,x60,x61] [869955420114133600464058951139328, 946014456127827634769838785691648, 860448040612421592848357432229888, 941260766376971757625727546032128, 784389004598727811870056637267968, 789142694349583942341646916517888] sub18_26 (by decide +kernel)
  theorem end18_26_5 : Remainder graph18_26.1 s18_26_5 18 reps18_26 :=
    close reps18_26 [x4,x45] [] sub18_26 (by decide +kernel)
  theorem end18_26_6 : Remainder graph18_26.1 s18_26_6 18 reps18_26 :=
    close reps18_26 [x14] [] sub18_26 (by decide +kernel)
  theorem end18_26_7 : Remainder graph18_26.1 s18_26_7 18 reps18_26 :=
    close reps18_26 [x23,x45] [] sub18_26 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_26_0 : Remainder graph18_26.1 s18_26_8 18 reps18_26 := by
    apply branch18_26_0
    unfold kids18_26_0
    exact List.forall_mem_cons.mpr ⟨end18_26_0,List.forall_mem_cons.mpr ⟨end18_26_1,(by simp)⟩⟩
  private theorem joined18_26_1 : Remainder graph18_26.1 s18_26_9 18 reps18_26 := by
    apply branch18_26_1
    unfold kids18_26_1
    exact List.forall_mem_cons.mpr ⟨end18_26_2,List.forall_mem_cons.mpr ⟨end18_26_3,List.forall_mem_cons.mpr ⟨end18_26_4,List.forall_mem_cons.mpr ⟨end18_26_5,List.forall_mem_cons.mpr ⟨end18_26_6,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_26_2 : Remainder graph18_26.1 s18_26_10 18 reps18_26 := by
    apply branch18_26_2
    unfold kids18_26_2
    exact List.forall_mem_cons.mpr ⟨end18_26_7,(by simp)⟩
  private theorem joined18_26_3 : Remainder graph18_26.1 s18_26_11 18 reps18_26 := by
    apply branch18_26_3
    unfold kids18_26_3
    exact List.forall_mem_cons.mpr ⟨joined18_26_0,List.forall_mem_cons.mpr ⟨joined18_26_1,List.forall_mem_cons.mpr ⟨joined18_26_2,(by simp)⟩⟩⟩
end
theorem checked18_26 : Pack.Checked graph18_26.1 18 reps18_26 :=
  Orchard.Stage.finish joined18_26_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_26 : passes 18 reps18_26 = true := by decide +kernel
theorem valid18_26 : ∀ k ∈ reps18_26, Packing (Keys.row 18 k) := sound good18_26
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_26 : List Nat := [0x78a68b67945635834729a27b23619b16a1481250ab089057024013]
def set18_26_0 : List Pair := (Classify.Pack.Term.reps18_26.drop 0).zip [.k]
set_option maxHeartbeats 4000000 in
private theorem pass18_26_0 : good 18 openCases18_26 set18_26_0 = true := by decide +kernel
def table18_26 := set18_26_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_26 : Eliminate 18 Classify.Pack.Term.reps18_26 openCases18_26 := by
  exact Audit.Short.finish table18_26 pass18_26_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_26 : List Nat := []
theorem final18_26 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_26 retained18_26 :=
  finish18 _ _ _ screened18_26 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_27 : Certificate := ([(0,6),(1,7),(2,8),(3,9),(3,10),(3,11),(4,9),(4,10),(4,11),(5,11),(9,11),(10,11)],[5,11,3,4,9,10,0,6,1,7,2,8],4656060,384)
end Orchard.Orbit
namespace Orchard.Stage
def s18_27_0 : List Triple := Classify.Keys.row 8 0x8b16b27b05a159256358457
def s18_27_1 : List Triple := Classify.Keys.row 8 0x8b16b27b05a159256345578
def s18_27_2 : List Triple := Classify.Keys.row 8 0x8b16b27b05a159245358567
def s18_27_3 : List Triple := Classify.Keys.row 8 0x8b16b27b05a159245357568
def s18_27_4 : List Triple := Classify.Keys.row 8 0x8b16b27b05a159245356578
def s18_27_5 : List Triple := Classify.Keys.row 8 0x8b16b27b05a158256345579
def s18_27_6 : List Triple := Classify.Keys.row 8 0x8b16b27b05a158245357569
def s18_27_7 : List Triple := Classify.Keys.row 8 0x8b16b27b05a158245356579
def s18_27_8 : List Triple := Classify.Keys.row 8 0x8b16b27b05a125345569578
def s18_27_9 : List Triple := Classify.Keys.row 8 0x8b16b27b05a125345568579
def s18_27_10 : List Triple := Classify.Keys.row 8 0x8b16b27b05a125345567589
def s18_27_11 : List Triple := Classify.Keys.row 8 0x8b16b27b05715825634559a
def s18_27_12 : List Triple := Classify.Keys.row 8 0x8b16b27b05712534556859a
def s18_27_13 : List Triple := Classify.Keys.row 3 0x8b16b27b
def s18_27_14 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_27_0 : List (List Triple) := [s18_27_0,s18_27_1,s18_27_2,s18_27_3,s18_27_4,s18_27_5,s18_27_6,s18_27_7,s18_27_8,s18_27_9,s18_27_10,s18_27_11,s18_27_12]
private def maps18_27_0 : List Nat := [913681480414924966006345363980297,945985678554611309484148344619012,941231988803755432340037104959492,913698888947765046082454827941898,941252879043163528431368461713411,946006568794019405575479701372931,913660590175516869915014007226376,946023977326859485651589165334530,941270287576003608507477925675010,913788484848340774872977558765577,945985678271269320511968625164292,941231988520413443367857385504772,913788484848340774872977558765578,941252878759821539459188742258691,946006568510677416603299981918211,913788484848340774872977558765576,946023977043517496679409445879810,941270287292661619535298206220290,946113573227435214442111896158220,945985678554611309484148344619009,941231988803755432340037104959489,913660590175516869915014007226369,913660589892174864054336691765249,945985678554611309484148344619016,946023977326859485651589165334538,946006568794019405575479701372937,913698888947765046082454827941890,913681480131582960145668048519171,913698888664423040221777512480770,913660590175516869915014007226372,913681480414924966006345363980291,913660589892174864054336691765252,946113573227435214442111896158216,946113573227435214442111896158218,946113573227435214442111896158217,908945199196909185826841184288770,908927790380727099890054404866051,908945198913567179966163868827650,908906900424661009659400363573252,908927790664069105750731720327171,908906900141319003798723048112132,913681480414924966006345363980298,945985678554611309484148344619011,941231988803755432340037104959491,913698888947765046082454827941896,941252879043163528431368461713410,946006568794019405575479701372930,913660590175516869915014007226377,946023977326859485651589165334532,941270287576003608507477925675012,913805893381180854825391957229578,945985678271269320511968625164291,941231988520413443367857385504771,913805893381180854825391957229576,941252878759821539459188742258690,946006568510677416603299981918210,913805893381180854825391957229577,946023977043517496679409445879812,941270287292661619535298206220292,946130981760275294394526294622220,946023977326859485651589165334529,941270287576003608507477925675009,913698888947765046082454827941889,913698888664423040221777512480769,945985678554611309484148344619017,946023977326859485651589165334536,946006568794019405575479701372938,913698888947765046082454827941892,913681480131582960145668048519170,913698888664423040221777512480772,913660590175516869915014007226371,913681480414924966006345363980290,913660589892174864054336691765251,946130981760275294394526294622217,946130981760275294394526294622216,946130981760275294394526294622218,908945199196909185826841184288772,908927790380727099890054404866050,908945198913567179966163868827652,908906900424661009659400363573251,908927790664069105750731720327170,908906900141319003798723048112131,913681480414924966006345363980296,945985678554611309484148344619010,941231988803755432340037104959490,913698888947765046082454827941897,941252879043163528431368461713412,946006568794019405575479701372932,913660590175516869915014007226378,946023977326859485651589165334531,941270287576003608507477925675011,913826783337246945117893531271169,945985678554611309484148344619008,941231988803755432340037104959488,909073093586391084862279887618050,909073093586391084862279887618051,909073093586391084862279887618052,913826783337246945117893531271170,913826783337246945117893531271171,913826783337246945117893531271172,913788484848340774872977558765569,946023977043517496679409445879808,941270287292661619535298206220288,913698888947765046082454827941893,913681480414924966006345363980294,946006568794019405575479701372935,913826783337246945117893531271174,941252879043163528431368461713415,909034795097484914617363915112452,909034795097484914617363915112450,909034795097484914617363915112451,941377291726077428278235335507975,946023977326859485651589165334534,941377291726077428278235335507970,941377291726077428278235335507972,941377291726077428278235335507971,913788484848340774872977558765572,913788484848340774872977558765570,913788484848340774872977558765571,946130981476933305422346575167495,941270287576003608507477925675014,946130981476933305422346575167490,946130981476933305422346575167492,946130981476933305422346575167491,913826783620588950978570846732296,945985678271269320511968625164290,941231988520413443367857385504770,913826783620588950978570846732297,941252878759821539459188742258692,946006568510677416603299981918212,913826783620588950978570846732298,946023977043517496679409445879811,941270287292661619535298206220291,913826783620588950978570846732289,945985678271269320511968625164288,941231988520413443367857385504768,909073093869733090722957203079170,909073093869733090722957203079171,909073093869733090722957203079172,913826783620588950978570846732290,913826783620588950978570846732291,913826783620588950978570846732292,913788484564998769012300243304449,946023977326859485651589165334528,941270287576003608507477925675008,913826783620588950978570846732293,913681480131582960145668048519174,946006568510677416603299981918215,913826783620588950978570846732294,941252878759821539459188742258695,909034794814142908756686599651332,909034794814142908756686599651330,909034794814142908756686599651331,941377292009419417250415054962695,941377292009419417250415054962694,941377292009419417250415054962690,941377292009419417250415054962692,941377292009419417250415054962691,913788484564998769012300243304452,913788484564998769012300243304450,913788484564998769012300243304451,946130981760275294394526294622215,946130981760275294394526294622214,946130981760275294394526294622210,946130981760275294394526294622212,946130981760275294394526294622211,908945198913567179966163868827660,941252879043163528431368461713409,946006568794019405575479701372929,913681480131582960145668048519169,913681480414924966006345363980289,913805893097838848964714641768449,941252879043163528431368461713408,946006568794019405575479701372928,913660590175516869915014007226373,945985678554611309484148344619014,941359883193237348325820937043975,941231988803755432340037104959494,946113572944093225469932176703495,913805893381180854825391957229569,941252878759821539459188742258688,946006568510677416603299981918208,913805893381180854825391957229573,941359883476579337298000656498694,941359883476579337298000656498695,946113573227435214442111896158214,946113573227435214442111896158215,913681480414924966006345363980293,913788484848340774872977558765573,908906900141319003798723048112139,946006568794019405575479701372933,946113573227435214442111896158213,945985678554611309484148344619015,913660590175516869915014007226374,945985678271269320511968625164295,913660589892174864054336691765254,945985678554611309484148344619013,941377292009419417250415054962689,941377292009419417250415054962688,941377291726077428278235335507968,941231988803755432340037104959495,913788484564998769012300243304454,941231988520413443367857385504775,913788484848340774872977558765574,946130981760275294394526294622213,946130981760275294394526294622209,946130981760275294394526294622208,946130981476933305422346575167488,945985678554611309484148344619018,946023977326859485651589165334537,946006568794019405575479701372936,913698888947765046082454827941891,913681480131582960145668048519172,913698888664423040221777512480771,913660590175516869915014007226370,913681480414924966006345363980292,913660589892174864054336691765250,909052203346982988709100998115331,909052203346982988709100998115332,909052203346982988709100998115330,913698888947765046082454827941894,946023977326859485651589165334535,946113572944093225469932176703491,946113572944093225469932176703490,946113572944093225469932176703492,909052203630324994569778313576451,909052203630324994569778313576452,909052203630324994569778313576450,913698888664423040221777512480774,946023977043517496679409445879815,946113573227435214442111896158211,946113573227435214442111896158210,946113573227435214442111896158212,941398181965485524431414225010695,946006568794019405575479701372934,941398182248827513403593944465415,941398182248827513403593944465414,946023977326859485651589165334533,946113573227435214442111896158209,946113572944093225469932176703488,946113573227435214442111896158208,941398181965485524431414225010692,941398181965485524431414225010691,941398181965485524431414225010690,941398182248827513403593944465412,941398182248827513403593944465411,941398182248827513403593944465410,941398182248827513403593944465409,941398181965485524431414225010688,941398182248827513403593944465408,941231988520413443367857385504778,941270287292661619535298206220297,941252878759821539459188742258696,908945199196909185826841184288771,908927790380727099890054404866052,908945198913567179966163868827651,908906900424661009659400363573250,908927790664069105750731720327172,908906900141319003798723048112130,913805893097838848964714641768451,913805893097838848964714641768452,913805893097838848964714641768450,913805893097838848964714641768454,941270287576003608507477925675015,941359883193237348325820937043971,941359883193237348325820937043970,941359883193237348325820937043972,913805893381180854825391957229571,913805893381180854825391957229572,913805893381180854825391957229570,913805893381180854825391957229574,941270287292661619535298206220295,941359883476579337298000656498691,941359883476579337298000656498690,941359883476579337298000656498692,946151871716341401575525464670215,941252879043163528431368461713414,908927790380727099890054404866055,941252878759821539459188742258694,941270287292661619535298206220293,941359883476579337298000656498689,941359883193237348325820937043968,941359883476579337298000656498688,946151871716341401575525464670212,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871716341401575525464670208,908906900141319003798723048112128]
def kids18_27_1 : List (List Triple) := [s18_27_13]
private def maps18_27_1 : List Nat := [946125875258194314287095617159168,946007033021506467478621491560448,946033029762995543343406896119808,946025602123202552893138253119488,946014460661299458324714296967168,946133302897987305133188422565888,946144444359890400097436541124608,908906900141319003798723048112128]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_27_0LLLLL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LLLLR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LLLL : allSteps graph18_27.1 kids18_27_0 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps18_27_0)))) = true := divide 9 pass18_27_0LLLLL pass18_27_0LLLLR
  private theorem pass18_27_0LLLRL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LLLRR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LLLR : allSteps graph18_27.1 kids18_27_0 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps18_27_0)))) = true := divide 9 pass18_27_0LLLRL pass18_27_0LLLRR
  private theorem pass18_27_0LLL : allSteps graph18_27.1 kids18_27_0 (List.take 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))) (List.take 36 (List.take 73 (List.take 146 maps18_27_0))) = true := divide 18 pass18_27_0LLLL pass18_27_0LLLR
  private theorem pass18_27_0LLRLL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_27_0LLRLR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LLRL : allSteps graph18_27.1 kids18_27_0 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps18_27_0)))) = true := divide 9 pass18_27_0LLRLL pass18_27_0LLRLR
  private theorem pass18_27_0LLRRL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LLRRR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LLRR : allSteps graph18_27.1 kids18_27_0 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps18_27_0)))) = true := divide 9 pass18_27_0LLRRL pass18_27_0LLRRR
  private theorem pass18_27_0LLR : allSteps graph18_27.1 kids18_27_0 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))) (List.drop 36 (List.take 73 (List.take 146 maps18_27_0))) = true := divide 18 pass18_27_0LLRL pass18_27_0LLRR
  private theorem pass18_27_0LL : allSteps graph18_27.1 kids18_27_0 (List.take 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))) (List.take 73 (List.take 146 maps18_27_0)) = true := divide 36 pass18_27_0LLL pass18_27_0LLR
  private theorem pass18_27_0LRLLL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_27_0LRLLR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LRLL : allSteps graph18_27.1 kids18_27_0 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps18_27_0)))) = true := divide 9 pass18_27_0LRLLL pass18_27_0LRLLR
  private theorem pass18_27_0LRLRL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LRLRR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LRLR : allSteps graph18_27.1 kids18_27_0 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps18_27_0)))) = true := divide 9 pass18_27_0LRLRL pass18_27_0LRLRR
  private theorem pass18_27_0LRL : allSteps graph18_27.1 kids18_27_0 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))) (List.take 36 (List.drop 73 (List.take 146 maps18_27_0))) = true := divide 18 pass18_27_0LRLL pass18_27_0LRLR
  private theorem pass18_27_0LRRLL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LRRLR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_27_0LRRL : allSteps graph18_27.1 kids18_27_0 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps18_27_0)))) = true := divide 9 pass18_27_0LRRLL pass18_27_0LRRLR
  private theorem pass18_27_0LRRRL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LRRRR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0LRRR : allSteps graph18_27.1 kids18_27_0 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps18_27_0)))) = true := divide 9 pass18_27_0LRRRL pass18_27_0LRRRR
  private theorem pass18_27_0LRR : allSteps graph18_27.1 kids18_27_0 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))) (List.drop 36 (List.drop 73 (List.take 146 maps18_27_0))) = true := divide 18 pass18_27_0LRRL pass18_27_0LRRR
  private theorem pass18_27_0LR : allSteps graph18_27.1 kids18_27_0 (List.drop 73 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))) (List.drop 73 (List.take 146 maps18_27_0)) = true := divide 36 pass18_27_0LRL pass18_27_0LRR
  private theorem pass18_27_0L : allSteps graph18_27.1 kids18_27_0 (List.take 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)) (List.take 146 maps18_27_0) = true := divide 73 pass18_27_0LL pass18_27_0LR
  private theorem pass18_27_0RLLLL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_27_0RLLLR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RLLL : allSteps graph18_27.1 kids18_27_0 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps18_27_0)))) = true := divide 9 pass18_27_0RLLLL pass18_27_0RLLLR
  private theorem pass18_27_0RLLRL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RLLRR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RLLR : allSteps graph18_27.1 kids18_27_0 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps18_27_0)))) = true := divide 9 pass18_27_0RLLRL pass18_27_0RLLRR
  private theorem pass18_27_0RLL : allSteps graph18_27.1 kids18_27_0 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))) (List.take 36 (List.take 73 (List.drop 146 maps18_27_0))) = true := divide 18 pass18_27_0RLLL pass18_27_0RLLR
  private theorem pass18_27_0RLRLL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RLRLR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_27_0RLRL : allSteps graph18_27.1 kids18_27_0 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps18_27_0)))) = true := divide 9 pass18_27_0RLRLL pass18_27_0RLRLR
  private theorem pass18_27_0RLRRL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RLRRR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RLRR : allSteps graph18_27.1 kids18_27_0 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps18_27_0)))) = true := divide 9 pass18_27_0RLRRL pass18_27_0RLRRR
  private theorem pass18_27_0RLR : allSteps graph18_27.1 kids18_27_0 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))) (List.drop 36 (List.take 73 (List.drop 146 maps18_27_0))) = true := divide 18 pass18_27_0RLRL pass18_27_0RLRR
  private theorem pass18_27_0RL : allSteps graph18_27.1 kids18_27_0 (List.take 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))) (List.take 73 (List.drop 146 maps18_27_0)) = true := divide 36 pass18_27_0RLL pass18_27_0RLR
  private theorem pass18_27_0RRLLL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RRLLR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_27_0RRLL : allSteps graph18_27.1 kids18_27_0 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 maps18_27_0)))) = true := divide 9 pass18_27_0RRLLL pass18_27_0RRLLR
  private theorem pass18_27_0RRLRL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RRLRR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RRLR : allSteps graph18_27.1 kids18_27_0 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 maps18_27_0)))) = true := divide 9 pass18_27_0RRLRL pass18_27_0RRLRR
  private theorem pass18_27_0RRL : allSteps graph18_27.1 kids18_27_0 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))) (List.take 36 (List.drop 73 (List.drop 146 maps18_27_0))) = true := divide 18 pass18_27_0RRLL pass18_27_0RRLR
  private theorem pass18_27_0RRRLL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RRRLR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RRRL : allSteps graph18_27.1 kids18_27_0 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 maps18_27_0)))) = true := divide 9 pass18_27_0RRRLL pass18_27_0RRRLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_27_0RRRRL : allSteps graph18_27.1 kids18_27_0 (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RRRRR : allSteps graph18_27.1 kids18_27_0 (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 maps18_27_0))))) = true := by decide +kernel
  private theorem pass18_27_0RRRR : allSteps graph18_27.1 kids18_27_0 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))))) (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 maps18_27_0)))) = true := divide 9 pass18_27_0RRRRL pass18_27_0RRRRR
  private theorem pass18_27_0RRR : allSteps graph18_27.1 kids18_27_0 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)))) (List.drop 36 (List.drop 73 (List.drop 146 maps18_27_0))) = true := divide 18 pass18_27_0RRRL pass18_27_0RRRR
  private theorem pass18_27_0RR : allSteps graph18_27.1 kids18_27_0 (List.drop 73 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10))) (List.drop 73 (List.drop 146 maps18_27_0)) = true := divide 36 pass18_27_0RRL pass18_27_0RRR
  private theorem pass18_27_0R : allSteps graph18_27.1 kids18_27_0 (List.drop 146 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10)) (List.drop 146 maps18_27_0) = true := divide 73 pass18_27_0RL pass18_27_0RR
  private theorem pass18_27_0 : allSteps graph18_27.1 kids18_27_0 (starPaths graph18_27.1 s18_27_13 0xba9876432105 10) maps18_27_0 = true := divide 146 pass18_27_0L pass18_27_0R
  theorem branch18_27_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_27_0, Remainder graph18_27.1 B m keys) :
      Remainder graph18_27.1 s18_27_13 m keys :=
    reduce 0xba9876432105 10 maps18_27_0 pass18_27_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_27_1 : allSteps graph18_27.1 kids18_27_1 (starPaths graph18_27.1 s18_27_14 0xa9876543210b 6) maps18_27_1 = true := by decide +kernel
  theorem branch18_27_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_27_1, Remainder graph18_27.1 B m keys) :
      Remainder graph18_27.1 s18_27_14 m keys :=
    reduce 0xa9876543210b 6 maps18_27_1 pass18_27_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_27 : List Nat := [0x78967b56a45836834727a26923518a15914612b09a08b057024013,0x78967b58a45636834727a26923516a15914812b09a08b057024013,0x78967b56a46835834727a25923618a16914512b09a08b057024013,0x78a68967b45635834727925a23616a15914812b09a08b057024013,0x78967a56946835834727b25a23618a16b14512909a08b057024013,0x78a67958945636834727b26a23516b15a14812909a08b057024013]
theorem sub18_27 : reps18_27 ⊆ reps18_27 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_27_0 : Remainder graph18_27.1 s18_27_0 18 reps18_27 :=
    close reps18_27 [x6,x0,x1,x2,x3,x11,x12,x13,x17,x21,x22] [] sub18_27 (by decide +kernel)
  theorem end18_27_1 : Remainder graph18_27.1 s18_27_1 18 reps18_27 :=
    close reps18_27 [x8,x0,x1,x2,x3,x11,x12,x13,x17,x21,x22] [] sub18_27 (by decide +kernel)
  theorem end18_27_2 : Remainder graph18_27.1 s18_27_2 18 reps18_27 :=
    close reps18_27 [x8,x0,x1,x2,x3,x11,x12,x13,x17,x21,x24,x30,x40,x52,x57] [941270751803490670435358726012928] sub18_27 (by decide +kernel)
  theorem end18_27_3 : Remainder graph18_27.1 s18_27_3 18 reps18_27 :=
    close reps18_27 [x6,x0,x1,x2,x11,x12,x13,x21,x24,x30,x40,x51,x60] [913800322368270806954142174117891] sub18_27 (by decide +kernel)
  theorem end18_27_4 : Remainder graph18_27.1 s18_27_4 18 reps18_27 :=
    close reps18_27 [x8,x0,x1,x2,x3,x11,x12,x13,x17,x21,x24,x30,x39,x51,x52,x57,x60] [908914328064454000109669006573570, 945993106194404299934416987619329] sub18_27 (by decide +kernel)
  theorem end18_27_5 : Remainder graph18_27.1 s18_27_5 18 reps18_27 :=
    close reps18_27 [x6,x0,x1,x2,x3,x11,x12,x13,x18,x21,x22] [] sub18_27 (by decide +kernel)
  theorem end18_27_6 : Remainder graph18_27.1 s18_27_6 18 reps18_27 :=
    close reps18_27 [x6,x0,x1,x2,x11,x12,x13,x24] [] sub18_27 (by decide +kernel)
  theorem end18_27_7 : Remainder graph18_27.1 s18_27_7 18 reps18_27 :=
    close reps18_27 [x6,x0,x1,x2,x3,x11,x12,x13,x18,x24,x30,x33,x39,x51,x52,x56,x60] [946130981760275294394526294622212, 941231988803755432340037104959493] sub18_27 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_27_8 : Remainder graph18_27.1 s18_27_8 18 reps18_27 :=
    close reps18_27 [x12,x0,x1,x2,x3,x6,x13,x18,x21,x22,x27] [] sub18_27 (by decide +kernel)
  theorem end18_27_9 : Remainder graph18_27.1 s18_27_9 18 reps18_27 :=
    close reps18_27 [x6,x0,x1,x12,x13,x18,x21,x22] [] sub18_27 (by decide +kernel)
  theorem end18_27_10 : Remainder graph18_27.1 s18_27_10 18 reps18_27 :=
    close reps18_27 [x12,x0,x1,x2,x3,x6,x13,x18,x21,x22,x27] [] sub18_27 (by decide +kernel)
  theorem end18_27_11 : Remainder graph18_27.1 s18_27_11 18 reps18_27 :=
    close reps18_27 [x2,x0,x1,x3,x8] [] sub18_27 (by decide +kernel)
  theorem end18_27_12 : Remainder graph18_27.1 s18_27_12 18 reps18_27 :=
    close reps18_27 [x2,x0,x1,x3,x8] [] sub18_27 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_27_0 : Remainder graph18_27.1 s18_27_13 18 reps18_27 := by
    apply branch18_27_0
    unfold kids18_27_0
    exact List.forall_mem_cons.mpr ⟨end18_27_0,List.forall_mem_cons.mpr ⟨end18_27_1,List.forall_mem_cons.mpr ⟨end18_27_2,List.forall_mem_cons.mpr ⟨end18_27_3,List.forall_mem_cons.mpr ⟨end18_27_4,List.forall_mem_cons.mpr ⟨end18_27_5,List.forall_mem_cons.mpr ⟨end18_27_6,List.forall_mem_cons.mpr ⟨end18_27_7,List.forall_mem_cons.mpr ⟨end18_27_8,List.forall_mem_cons.mpr ⟨end18_27_9,List.forall_mem_cons.mpr ⟨end18_27_10,List.forall_mem_cons.mpr ⟨end18_27_11,List.forall_mem_cons.mpr ⟨end18_27_12,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_27_1 : Remainder graph18_27.1 s18_27_14 18 reps18_27 := by
    apply branch18_27_1
    unfold kids18_27_1
    exact List.forall_mem_cons.mpr ⟨joined18_27_0,(by simp)⟩
end
theorem checked18_27 : Pack.Checked graph18_27.1 18 reps18_27 :=
  Orchard.Stage.finish joined18_27_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_27 : passes 18 reps18_27 = true := by decide +kernel
theorem valid18_27 : ∀ k ∈ reps18_27, Packing (Keys.row 18 k) := sound good18_27
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_27 : List Nat := []
def set18_27_0 : List Pair := (Classify.Pack.Term.reps18_27.drop 0).zip [.s 0x10006010201010080000801130142006d002d0154026408200111020101700014010d,.s 0x200070308014501820008012100520231051d0140044d08280100021100790114041f,.a 0xb0812a09189162583546f623070534f51400132413240 0x20830000 1 [0xc0000127a,0x80000156a],.s 0x22012300450106000210030403027005010001020508380008101900a10216030f,.s 0x100101020400060006000208000294000001000001000c001800110a0904100006,.a 0xb0816a09159125881436f645070534f52300132413240 0xa0830136 35 [0x11001701040226a,0xc082482047041242015040341080627b,0x220011c20820811810830414800880805010008679,0x6042241040278a]]
set_option maxHeartbeats 4000000 in
private theorem pass18_27_0 : good 18 openCases18_27 set18_27_0 = true := by decide +kernel
def table18_27 := set18_27_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_27 : Eliminate 18 Classify.Pack.Term.reps18_27 openCases18_27 := by
  exact Audit.Short.finish table18_27 pass18_27_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_27 : List Nat := []
theorem final18_27 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_27 retained18_27 :=
  finish18 _ _ _ screened18_27 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_28 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(1,10),(1,11),(2,8),(2,10),(2,11),(3,9),(4,11),(5,11)],[10,11,3,9,4,5,0,6,1,2,7,8],1964020,24)
end Orchard.Orbit
namespace Orchard.Stage
def s18_28_0 : List Triple := Classify.Keys.row 6 0x3ab69b78b49a58a67a
def s18_28_1 : List Triple := Classify.Keys.row 6 0x3ab69b78b48a56a79a
def s18_28_2 : List Triple := Classify.Keys.row 6 0x3ab69b78b45a68a79a
def s18_28_3 : List Triple := Classify.Keys.row 6 0x38b6ab79b37a49a58a
def s18_28_4 : List Triple := Classify.Keys.row 6 0x38b6ab79b37a45a89a
def s18_28_5 : List Triple := Classify.Keys.row 6 0x38b6ab79b35a49a78a
def s18_28_6 : List Triple := Classify.Keys.row 3 0x3ab69b78b
def s18_28_7 : List Triple := Classify.Keys.row 3 0x38b6ab79b
def s18_28_8 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_28_0 : List (List Triple) := [s18_28_0,s18_28_1,s18_28_2]
private def maps18_28_0 : List Nat := [946133302897987305133188422565890,946151867466211566992829672849410,946133298364515481578312911290369,946151867466211566992829672849409,946133302897987305133188422565889,946133298364515481578312911290368,946151871999683390547705184124929,946151867466211566992829672849408,946133302897987305133188422565888,946151871999683390547705184124928]
def kids18_28_1 : List (List Triple) := [s18_28_3,s18_28_4,s18_28_5]
private def maps18_28_1 : List Nat := [944231827110981749864415814483968,946151867466211566992829672849410,944231822577509926309540303208448,944231822577509926309540303208450,944231822577509926309540303208449,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_28_2 : List (List Triple) := [s18_28_6,s18_28_7]
private def maps18_28_2 : List Nat := [944250396212677835278932576043008,946112412658579209041857065811969,946130981760275294394526294622209,944249235643821829940525278445568,946113573227435214442111896158209,946133302897987305133188422565889,944212097440429659173339288076288,946150711430827385209297886527489,944231822577509926309540303208449,946113573227435214442111896158208,946150711430827385209297886527488,946133298364515481578312911290368]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_28_0 : allSteps graph18_28.1 kids18_28_0 (starPaths graph18_28.1 s18_28_6 0xb9876543210a 8) maps18_28_0 = true := by decide +kernel
  theorem branch18_28_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_28_0, Remainder graph18_28.1 B m keys) :
      Remainder graph18_28.1 s18_28_6 m keys :=
    reduce 0xb9876543210a 8 maps18_28_0 pass18_28_0 h
  private theorem pass18_28_1 : allSteps graph18_28.1 kids18_28_1 (starPaths graph18_28.1 s18_28_7 0xb9876543210a 8) maps18_28_1 = true := by decide +kernel
  theorem branch18_28_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_28_1, Remainder graph18_28.1 B m keys) :
      Remainder graph18_28.1 s18_28_7 m keys :=
    reduce 0xb9876543210a 8 maps18_28_1 pass18_28_1 h
  private theorem pass18_28_2 : allSteps graph18_28.1 kids18_28_2 (starPaths graph18_28.1 s18_28_8 0xa9876543210b 6) maps18_28_2 = true := by decide +kernel
  theorem branch18_28_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_28_2, Remainder graph18_28.1 B m keys) :
      Remainder graph18_28.1 s18_28_8 m keys :=
    reduce 0xa9876543210b 6 maps18_28_2 pass18_28_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_28 : List Nat := [0x9ab78b68a67947a45636b35a348259237158149126089057024013,0x9ab78b68a67947a45936b35a348256237158146129089057024013,0x9ab78b68a56747a46936b35a348259237189145126079058024013,0x9ab78b68a56947945a37a36b348267235158146129089057024013,0x9ab78b68a56946745a37a36b348279235158149126089057024013,0x9ab78b58a56947946a37a36b348267235168145129089057024013,0x9ab78b67a56846945a38a36b347279235159148126089057024013,0x9ab78b67a56847945a38a36b259246237169148135089057034012,0x9ab78b67a56946845a38a36b347279235158149126089057024013,0x9ab78b57a56948946a38a36b347267235168145129079058024013,0x9ab78b68957a46a45938a36b347267235156148129079058024013,0x9ab78b67957a56846a38a36b347249235159148126089045027013,0x9ab78b67956a47a46838a36b345259237158149126089057024013,0x9ab78b67956a47a45838a36b259246237168149135089057034012,0x8ab79b69a57a56846737836b34a249235159148126089045027013,0x8ab79b67a59a47846936b35834a256237168145129089057024013,0x8ab79b67a59a47845636b35834a269237168149125089057024013,0x8ab79b69a67847a45636b35a348259237158149126089057024013,0x8ab79b69a67847a45936b35a348256237158146129089057024013,0x8ab79b67a56849a47836b35a269245237159146138089057034012,0x8ab79b69a56847845a37a36b267249235159146138089057034012,0x8ab79b59a56847846a37a36b267249235169145138089057034012,0x8ab79b68956a49a45737a36b348267235158146129078059024013,0x89b7ab68a59a46945737836b34a267235156148129079058024013,0x89b7ab68a67949a45737836b35a256234158146129059048027013,0x89b7ab69a67847945a38a36b357256234158146129059048027013,0x89b7ab69a56746845a38a36b347279235158149126078059024013,0x89b7ab59a56747846a38a36b345269237168149125079058024013,0x89b7ab67957856a49a38a36b347246235168145129059048027013,0x9ab78a68b56a46745937b35834a279236169148125089057024013,0x9ab78a68b56947945a37b36a348267235158146129089057024013,0x9ab78a68b56946745a37b36a348279235158149126089057024013,0x9ab68b58a56747a46937b36a348279235189145126078059024013,0x9ab68b67a56947845a38a37b346279235158149126089057024013,0x9ab68b67957856a47a38a37b346249235159148126089045027013,0x8ab79a69b57856a46737b36834a249235159148126089045027013,0x8ab79a69b56a47845937b36834a267235158146129089057024013,0x8ab79a69b56a48945737b36834a267235158146129078059024013,0x8ab69b67a59a47845637b36834a279235158149126089057024013,0x8ab69b67a59a47845637b35834a279236168149125089057024013,0x8ab69b67a57949a47837b36835a256234158146129089045027013,0x8ab69b67a56849a47837b35a279245236159146138089057034012,0x8ab79a69b56847845a37b36a267249235159146138089057034012,0x8ab69b67859a47a45637b36a348279235158149126089057024013,0x8ab69b57a56849a46737b36a348279235189145126078059024013,0x8ab78969b57a49a46737b36a358256234168145129059048027013,0x89b78a6ab59a46945737b36834a267235156148129079058024013,0x89b78a6ab67949a45737b36835a256234158146129059048027013,0x89b6ab57a56949a47838a37b346267235168145129079058024013,0x9ab68a67b57a47846938b35634a259237189145126079058024013,0x9ab78a67b56847946a38b35a269245237159148136089057034012,0x9ab78a67b56846a45938b35a347279236169148125089057024013,0x9ab78a67b56946a45838b35a347279236168149125089057024013,0x9ab78a67b56846945a38b36a347279235159148126089057024013,0x9ab78a67b56847945a38b36a259246237169148135089057034012,0x9ab78a67b56946845a38b36a347279235158149126089057024013,0x9ab78967b58a47a46938b36a357256234168145129059048027013,0x9ab67b57a56848a46938b36a347279235189145126078059024013,0x9ab68967b57a48a45638b36a347279235158149126078059024013,0x9ab68a67b56947845a38b37a346279235158149126089057024013,0x9ab67b58a56947846a38b37a345279236168149125089057024013,0x9ab67b58a56947846a38b37a279245236168149135089057034012,0x9ab68967b56a48a45738b37a346279235158149126078059024013,0x89a7ab69b56a46745838b35734a279236168149125078059024013,0x89a7ab69b56a46845738b36734a279235158149126078059024013,0x7ab69b68a59a47845638b36734a279235158149126089057024013,0x89a7ab69b56746a45838b35a347279236168149125078059024013,0x7ab69b68a56749a47838b35a346259237189145126079058024013,0x7ab69b68a57949a47838b36735a256234158146129089045027013,0x7ab78969b68a49a45738b36735a256234158146129059048027013,0x89a7ab69b67847945a38b36a357256234158146129059048027013,0x89a7ab69b56746845a38b36a347279235158149126078059024013,0x7ab69b67859a48a45638b36a347279235158149126089057024013,0x7ab69b67859a48a47938b36a345256237158146129089057024013,0x7ab69b67859a48a47938b36a357256234158146129089045027013,0x7ab78969b58a49a46738b36a357256234168145129059048027013,0x7ab78969b58a56749a38b36a347246235168145129059048027013,0x7ab69b58a56749a46838b36a347279235189145126078059024013,0x7ab69b67858a49a45638b36a347279235159148126089057024013,0x79b78a6ab59a46745838b35634a269237168149125089057024013,0x79b78a6ab68949a45738b36735a256234158146129059048027013,0x79b78a6ab56849a46738b35a269245237159148136089057034012,0x79b6ab67859a48a45638b37a269247235158149136089057034012,0x79b6ab58a56949a47838b37a346267235168145129089057024013,0x79b6ab67858a49a45638b37a259247236169148135089057034012,0x79b6ab67858a49a45638b37a269247235159148136089057034012,0x89b78a67b59a46a4573ab356348269237168149125079058024013,0x89b78a69a67b47945a3ab368357256234158146129059048027013,0x89b69a67b58a47a4563ab357348279236168149125078059024013,0x89b69a67b57a48a4563ab358347279236168149125078059024013,0x89b69a67b57a48a4563ab368347279235158149126078059024013,0x79b78a68b56a49a4673ab358269245237159148136089057034012,0x79b68b67a59a48a4563ab378269247235158149136089057034012,0x79b68b67a58a49a4783ab356269245237159146138089057034012,0x79b68b67a58a49a4563ab378259247236169148135089057034012,0x79b68b67a58a49a4563ab378269247235159148136089057034012,0x79b78a69a68b46745a3ab356348259237158149126089057024013,0x79b69a68b58a56747a3ab378346249235159148126089045027013,0x79b69a68b58a47a4593ab378346267235156148129089057024013,0x89a78b69b57a46a4593ab368347267235156148129079058024013,0x79a78b69b58a56746a3ab368347249235159148126089045027013,0x79a78b69b58a46a4593ab368347267235156148129089057024013,0x79a78b69b56a48a4673ab368345259237158149126089057024013,0x79a78b69b56a48a4593ab368347267235158146129089057024013,0x89a78b69b67a47945a3ab368357256234158146129059048027013,0x78b69b67a59a48a4793ab358346256237168145129089057024013,0x78b69b67a59a48a4793ab368345256237158146129089057024013,0x78b69b67a59a48a4793ab368357256234158146129089045027013,0x78b69b67a59a48a4563ab358347279236168149125089057024013,0x78b69b67a59a48a4563ab368347279235158149126089057024013,0x78b69b67a58a49a4563ab368347279235159148126089057024013,0x78b69b67a58a49a4684573ab356279234159138126089037025014,0x79a78b69b68a46745a3ab356348259237158149126089057024013,0x78b69b68a59a47a4563ab367348279235158149126089057024013,0x78b69b68a57a49a4673ab356348259237189145126079058024013,0x78b69b68a57a49a4674583ab356279234159138126089037025014]
theorem sub18_28 : reps18_28 ⊆ reps18_28 := fun _ h => h
private def u18_28_0x0 := Classify.Keys.row 7 0x3ab69b78b49a58a67a089
private def u18_28_0x1 := Classify.Keys.row 7 0x3ab69b78b49a58a67a189
private def u18_28_1x0 := Classify.Keys.row 7 0x3ab69b78b48a56a79a168
private def u18_28_1x1 := Classify.Keys.row 7 0x3ab69b78b48a56a79a368
private def u18_28_2x0 := Classify.Keys.row 7 0x3ab69b78b45a68a79a267
private def u18_28_2x1 := Classify.Keys.row 7 0x3ab69b78b45a68a79a367
private def u18_28_2x2 := Classify.Keys.row 7 0x3ab69b78b45a68a79a467
private def u18_28_2x2x0 := Classify.Keys.row 8 0x3ab69b78b45a68a79a467126
private def u18_28_2x2x1 := Classify.Keys.row 8 0x3ab69b78b45a68a79a467136
private def u18_28_2x2x2 := Classify.Keys.row 8 0x3ab69b78b45a68a79a467156
private def u18_28_2x3 := Classify.Keys.row 7 0x3ab69b78b45a68a79a567
private def u18_28_2x3x0 := Classify.Keys.row 8 0x3ab69b78b45a68a79a567126
private def u18_28_2x3x1 := Classify.Keys.row 8 0x3ab69b78b45a68a79a567136
private def u18_28_2x3x2 := Classify.Keys.row 8 0x3ab69b78b45a68a79a567146
private def u18_28_3x0 := Classify.Keys.row 7 0x38b6ab79b37a49a58a078
private def u18_28_3x1 := Classify.Keys.row 7 0x38b6ab79b37a49a58a478
private def u18_28_3x2 := Classify.Keys.row 7 0x38b6ab79b37a49a58a678
private def u18_28_4x0 := Classify.Keys.row 7 0x38b6ab79b37a45a89a013
private def u18_28_4x1 := Classify.Keys.row 7 0x38b6ab79b37a45a89a023
private def u18_28_4x2 := Classify.Keys.row 7 0x38b6ab79b37a45a89a034
private def u18_28_4x3 := Classify.Keys.row 7 0x38b6ab79b37a45a89a035
private def u18_28_5x0 := Classify.Keys.row 7 0x38b6ab79b35a49a78a037
private def u18_28_5x0x0 := Classify.Keys.row 8 0x38b6ab79b35a49a78a037123
private def u18_28_5x0x1 := Classify.Keys.row 8 0x38b6ab79b35a49a78a037134
private def u18_28_5x0x2 := Classify.Keys.row 8 0x38b6ab79b35a49a78a037136
private def u18_28_5x1 := Classify.Keys.row 7 0x38b6ab79b35a49a78a237
private def u18_28_5x2 := Classify.Keys.row 7 0x38b6ab79b35a49a78a347
private def u18_28_5x3 := Classify.Keys.row 7 0x38b6ab79b35a49a78a367
private def u18_28_5x3x0 := Classify.Keys.row 8 0x38b6ab79b35a49a78a367013
private def u18_28_5x3x1 := Classify.Keys.row 8 0x38b6ab79b35a49a78a367023
private def u18_28_5x3x2 := Classify.Keys.row 8 0x38b6ab79b35a49a78a367034
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_28_0x0 : Remainder graph18_28.1 u18_28_0x0 18 reps18_28 :=
    close reps18_28 [x57,x52,x17,x34,x18,x6,x0,x1,x2,x3,x15,x24,x32,x39,x25,x33,x40,x11,x12,x13,x21,x22,x30] [946112408125107385486981554536534, 946151867466211566992829672849516, 946151867466211566992829672849517, 946151871999683390547705184125038, 946151871999683390547705184125039, 946133302897987305133188422566002, 944210932338101830218208946454580, 946151867466211566992829672849513, 946151867466211566992829672849515, 946151867466211566992829672849514, 944229505973269739125753686540337, 944210932338101830218208946454579] sub18_28 (by decide +kernel)
  private theorem end18_28_0x1 : Remainder graph18_28.1 u18_28_0x1 18 reps18_28 :=
    close reps18_28 [x52,x7,x57,x8,x27,x15,x0,x11,x12,x13,x24,x32,x39,x6,x25,x33,x40,x1,x2,x3,x21,x22,x30] [946133298364515481578312911290481, 946150711430827385209297886527582, 946150706897355561654422375252060, 946150711430827385209297886527583, 944231822577509926309540303208448, 944231822577509926309540303208449, 946133302897987305133188422566003, 944210932338101830218208946454578, 946113573227435214442111896158299, 946150711430827385209297886527581, 944231822577509926309540303208450, 944212097440429659173339288076317] sub18_28 (by decide +kernel)
  theorem end18_28_0 : Remainder graph18_28.1 s18_28_0 18 reps18_28 := by
    apply split_at [x60]
    have h : ends graph18_28.1 s18_28_0 [x60] = [u18_28_0x0,u18_28_0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_0x0,List.forall_mem_cons.mpr ⟨end18_28_0x1,(by simp)⟩⟩
  private theorem end18_28_1x0 : Remainder graph18_28.1 u18_28_1x0 18 reps18_28 :=
    close reps18_28 [x60,x51,x24,x32,x7,x34,x18,x0,x11,x12,x13,x6,x25,x33,x40,x8,x27,x42,x1,x2,x3,x21,x22,x30] [946130977226803470839650783346777, 946130981760275294394526294622296, 946133298364515481578312911290467, 946130977226803470839650783346778, 944210936871573653773084457730108, 944210936871573653773084457730109, 944250391679206011724057064767493, 944231822577509926309540303208457, 944229501439797915570878175264826, 944231822577509926309540303208458, 944249231110350006385649767170080, 944229501439797915570878175264825] sub18_28 (by decide +kernel)
  private theorem end18_28_1x1 : Remainder graph18_28.1 u18_28_1x1 18 reps18_28 :=
    close reps18_28 [x51,x15,x60,x7,x17,x33,x2,x12,x21,x30,x6,x25,x40,x8,x18,x27,x42,x0,x1,x3,x11,x13,x22] [946151871999683390547705184125031, 946151867466211566992829672849509, 944231827110981749864415814483981, 946150706897355561654422375252066, 944210932338101830218208946454590, 944229505973269739125753686540344, 946151871999683390547705184125030, 946151867466211566992829672849508, 944231827110981749864415814483980, 946150706897355561654422375252065, 944231822577509926309540303208459, 944212092906957835618463776800802] sub18_28 (by decide +kernel)
  theorem end18_28_1 : Remainder graph18_28.1 s18_28_1 18 reps18_28 := by
    apply split_at [x52]
    have h : ends graph18_28.1 s18_28_1 [x52] = [u18_28_1x0,u18_28_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_1x0,List.forall_mem_cons.mpr ⟨end18_28_1x1,(by simp)⟩⟩
  private theorem end18_28_2x0 : Remainder graph18_28.1 u18_28_2x0 18 reps18_28 :=
    close reps18_28 [x39,x15,x32,x6,x33,x40,x27,x1,x11,x21,x22,x60,x7,x17,x34,x41,x8] [944249231110350006385649767170078, 944250396212677835278932576043011, 944250391679206011724057064767491, 944249235643821829940525278445598] sub18_28 (by decide +kernel)
  private theorem end18_28_2x1 : Remainder graph18_28.1 u18_28_2x1 18 reps18_28 :=
    close reps18_28 [x39,x15,x24,x6,x25,x40,x34,x2,x12,x21,x30,x60,x7,x17,x8,x18] [946133298364515481578312911290472, 946130981760275294394526294622295, 946130977226803470839650783346775, 946133302897987305133188422565992] sub18_28 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_28_2x2x0 : Remainder graph18_28.1 u18_28_2x2x0 18 reps18_28 :=
    close reps18_28 [x32,x25,x6,x33,x13,x17,x18,x0,x12,x22,x27,x1,x41,x60,x7] [944250396212677835278932576043012, 946151871999683390547705184125040, 944231827110981749864415814483976, 944231822577509926309540303208454] sub18_28 (by decide +kernel)
  private theorem end18_28_2x2x1 : Remainder graph18_28.1 u18_28_2x2x1 18 reps18_28 :=
    close reps18_28 [x24,x33,x6,x25,x13,x17,x18,x0,x11,x30,x34,x2,x41,x42,x60,x8] [944212097440429659173339288076321, 944229501439797915570878175264822, 944229505973269739125753686540343, 944229501439797915570878175264821] sub18_28 (by decide +kernel)
  private theorem end18_28_2x2x2 : Remainder graph18_28.1 u18_28_2x2x2 18 reps18_28 :=
    close reps18_28 [x24,x46,x6,x25,x13,x17,x18,x0,x11,x41,x42,x3,x22,x47,x48] [944210936871573653773084457730107, 944231822577509926309540303208455, 944249235643821829940525278445599, 946150711430827385209297886527584] sub18_28 (by decide +kernel)
  private theorem end18_28_2x2 : Remainder graph18_28.1 u18_28_2x2 18 reps18_28 := by
    apply split_at [x15]
    have h : ends graph18_28.1 u18_28_2x2 [x15] = [u18_28_2x2x0,u18_28_2x2x1,u18_28_2x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_2x2x0,List.forall_mem_cons.mpr ⟨end18_28_2x2x1,List.forall_mem_cons.mpr ⟨end18_28_2x2x2,(by simp)⟩⟩⟩
  private theorem end18_28_2x3x0 : Remainder graph18_28.1 u18_28_2x3x0 18 reps18_28 :=
    close reps18_28 [x32,x25,x6,x33,x14,x17,x18,x0,x12,x23,x27,x1,x47,x60,x7] [944250391679206011724057064767492, 946151867466211566992829672849520, 944231822577509926309540303208456, 944231827110981749864415814483974] sub18_28 (by decide +kernel)
  private theorem end18_28_2x3x1 : Remainder graph18_28.1 u18_28_2x3x1 18 reps18_28 :=
    close reps18_28 [x24,x33,x6,x25,x14,x17,x18,x0,x11,x31,x34,x2,x47,x48,x60,x8] [944212092906957835618463776800801, 944229505973269739125753686540342, 944229501439797915570878175264823, 944229505973269739125753686540341] sub18_28 (by decide +kernel)
  private theorem end18_28_2x3x2 : Remainder graph18_28.1 u18_28_2x3x2 18 reps18_28 :=
    close reps18_28 [x24,x40,x6,x25,x14,x17,x18,x0,x11,x41,x42,x3,x47,x48,x4] [944210932338101830218208946454587, 944231827110981749864415814483975, 944249231110350006385649767170079, 946150706897355561654422375252064] sub18_28 (by decide +kernel)
  private theorem end18_28_2x3 : Remainder graph18_28.1 u18_28_2x3 18 reps18_28 := by
    apply split_at [x15]
    have h : ends graph18_28.1 u18_28_2x3 [x15] = [u18_28_2x3x0,u18_28_2x3x1,u18_28_2x3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_2x3x0,List.forall_mem_cons.mpr ⟨end18_28_2x3x1,List.forall_mem_cons.mpr ⟨end18_28_2x3x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_28_2 : Remainder graph18_28.1 s18_28_2 18 reps18_28 := by
    apply split_at [x51]
    have h : ends graph18_28.1 s18_28_2 [x51] = [u18_28_2x0,u18_28_2x1,u18_28_2x2,u18_28_2x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_2x0,List.forall_mem_cons.mpr ⟨end18_28_2x1,List.forall_mem_cons.mpr ⟨end18_28_2x2,List.forall_mem_cons.mpr ⟨end18_28_2x3,(by simp)⟩⟩⟩⟩
  private theorem end18_28_3x0 : Remainder graph18_28.1 u18_28_3x0 18 reps18_28 :=
    close reps18_28 [x60,x25,x40,x46,x17,x41,x2,x8,x0,x1,x3,x12,x21,x30,x31,x18,x27,x48,x11,x13,x14] [946113568693963390887236384882715, 946112408125107385486981554536469, 944212097440429659173339288076351, 944212092906957835618463776800834, 946150711430827385209297886527564, 946113573227435214442111896158236, 946150711430827385209297886527563, 944210936871573653773084457730084, 944210936871573653773084457730085, 946112412658579209041857065811990] sub18_28 (by decide +kernel)
  private theorem end18_28_3x1 : Remainder graph18_28.1 u18_28_3x1 18 reps18_28 :=
    close reps18_28 [x6,x25,x46,x60,x7,x17,x30,x2,x12,x21,x31,x3,x13,x22,x38,x8,x18,x27,x48] [946150711430827385209297886527565, 946130981760275294394526294622252, 944210936871573653773084457730083, 944229505973269739125753686540302, 946151871999683390547705184125011, 946133302897987305133188422565936, 946130981760275294394526294622253, 944212097440429659173339288076352] sub18_28 (by decide +kernel)
  private theorem end18_28_3x2 : Remainder graph18_28.1 u18_28_3x2 18 reps18_28 :=
    close reps18_28 [x60,x6,x25,x40,x7,x17,x32,x2,x12,x21,x30,x53,x15,x24,x39,x8,x18,x27,x0,x11,x13] [944229501439797915570878175264785, 946130977226803470839650783346731, 944229501439797915570878175264786, 946151867466211566992829672849490, 946151871999683390547705184125013, 946151871999683390547705184125012, 946150711430827385209297886527566, 946150706897355561654422375252040, 946150706897355561654422375252041, 946150706897355561654422375252042] sub18_28 (by decide +kernel)
  theorem end18_28_3 : Remainder graph18_28.1 s18_28_3 18 reps18_28 := by
    apply split_at [x56]
    have h : ends graph18_28.1 s18_28_3 [x56] = [u18_28_3x0,u18_28_3x1,u18_28_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_3x0,List.forall_mem_cons.mpr ⟨end18_28_3x1,List.forall_mem_cons.mpr ⟨end18_28_3x2,(by simp)⟩⟩⟩
  private theorem end18_28_4x0 : Remainder graph18_28.1 u18_28_4x0 18 reps18_28 :=
    close reps18_28 [x30,x21,x31,x6,x7,x8,x1,x3,x17,x18,x11,x13,x14,x56,x25,x40,x46,x27,x42,x48] [946150706897355561654422375252039, 946150711430827385209297886527558, 946150711430827385209297886527559, 946150706897355561654422375252038] sub18_28 (by decide +kernel)
  private theorem end18_28_4x1 : Remainder graph18_28.1 u18_28_4x1 18 reps18_28 :=
    close reps18_28 [x30,x12,x31,x6,x7,x8,x0,x3,x25,x27,x11,x22,x23,x56,x40,x46,x17,x41,x47,x18,x42,x48] [946113568693963390887236384882714, 946113573227435214442111896158233, 946113568693963390887236384882713, 946113573227435214442111896158234] sub18_28 (by decide +kernel)
  private theorem end18_28_4x2 : Remainder graph18_28.1 u18_28_4x2 18 reps18_28 :=
    close reps18_28 [x12,x21,x31,x6,x7,x8,x0,x1,x40,x41,x42,x13,x22,x56,x25,x46,x17,x47,x18,x27] [944249235643821829940525278445594, 946130977226803470839650783346730, 944212097440429659173339288076359, 946112408125107385486981554536468] sub18_28 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_28_4x3 : Remainder graph18_28.1 u18_28_4x3 18 reps18_28 :=
    close reps18_28 [x12,x21,x30,x6,x7,x8,x0,x1,x46,x47,x48,x14,x23,x56,x25,x40,x17,x41,x18,x27] [944249231110350006385649767170074, 946130981760275294394526294622250, 944212092906957835618463776800839, 946112412658579209041857065811988] sub18_28 (by decide +kernel)
  theorem end18_28_4 : Remainder graph18_28.1 s18_28_4 18 reps18_28 := by
    apply split_at [x2]
    have h : ends graph18_28.1 s18_28_4 [x2] = [u18_28_4x0,u18_28_4x1,u18_28_4x2,u18_28_4x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_4x0,List.forall_mem_cons.mpr ⟨end18_28_4x1,List.forall_mem_cons.mpr ⟨end18_28_4x2,List.forall_mem_cons.mpr ⟨end18_28_4x3,(by simp)⟩⟩⟩⟩
  private theorem end18_28_5x0x0 : Remainder graph18_28.1 u18_28_5x0x0 18 reps18_28 :=
    close reps18_28 [x30,x25,x40,x46,x0,x1,x7,x8,x3,x17,x18,x13,x14,x27,x22,x23,x60,x41,x47] [946112408125107385486981554536464, 946112408125107385486981554536463, 946130977226803470839650783346727, 944250396212677835278932576043054] sub18_28 (by decide +kernel)
  private theorem end18_28_5x0x1 : Remainder graph18_28.1 u18_28_5x0x1 18 reps18_28 :=
    close reps18_28 [x21,x40,x25,x46,x0,x3,x7,x8,x1,x17,x18,x11,x14,x41,x22,x38,x60,x27,x48] [946130981760275294394526294622249, 944212092906957835618463776800835, 944210936871573653773084457730087, 944210936871573653773084457730086] sub18_28 (by decide +kernel)
  private theorem end18_28_5x0x2 : Remainder graph18_28.1 u18_28_5x0x2 18 reps18_28 :=
    close reps18_28 [x21,x51,x25,x40,x0,x7,x8,x1,x3,x17,x18,x11,x13,x52,x53] [944231827110981749864415814484047, 944229505973269739125753686540304, 944231822577509926309540303208529, 946112412658579209041857065811987] sub18_28 (by decide +kernel)
  private theorem end18_28_5x0 : Remainder graph18_28.1 u18_28_5x0 18 reps18_28 := by
    apply split_at [x12]
    have h : ends graph18_28.1 u18_28_5x0 [x12] = [u18_28_5x0x0,u18_28_5x0x1,u18_28_5x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_5x0x0,List.forall_mem_cons.mpr ⟨end18_28_5x0x1,List.forall_mem_cons.mpr ⟨end18_28_5x0x2,(by simp)⟩⟩⟩
  private theorem end18_28_5x1 : Remainder graph18_28.1 u18_28_5x1 18 reps18_28 :=
    close reps18_28 [x2,x12,x30,x6,x40,x46,x27,x1,x11,x22,x23,x60,x7,x17,x41,x47,x18] [944212092906957835618463776800836, 946151867466211566992829672849487, 944212097440429659173339288076353, 946151871999683390547705184125009] sub18_28 (by decide +kernel)
  private theorem end18_28_5x2 : Remainder graph18_28.1 u18_28_5x2 18 reps18_28 :=
    close reps18_28 [x2,x12,x21,x6,x25,x46,x41,x3,x13,x22,x38,x60,x7,x17,x47,x8,x18,x27,x48] [944210932338101830218208946454568, 946150711430827385209297886527555, 944249235643821829940525278445591, 944229505973269739125753686540303] sub18_28 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_28_5x3x0 : Remainder graph18_28.1 u18_28_5x3x0 18 reps18_28 :=
    close reps18_28 [x21,x6,x25,x40,x7,x8,x1,x3,x15,x17,x18,x11,x13,x52,x53,x24,x39] [946151871999683390547705184125008, 946150706897355561654422375252033, 946150711430827385209297886527557, 946150711430827385209297886527556] sub18_28 (by decide +kernel)
  private theorem end18_28_5x3x1 : Remainder graph18_28.1 u18_28_5x3x1 18 reps18_28 :=
    close reps18_28 [x12,x6,x25,x7,x8,x0,x24,x27,x11,x52,x53,x15,x39,x60,x17,x41] [946133302897987305133188422565935, 946133298364515481578312911290414, 946113573227435214442111896158232, 946113568693963390887236384882711] sub18_28 (by decide +kernel)
  private theorem end18_28_5x3x2 : Remainder graph18_28.1 u18_28_5x3x2 18 reps18_28 :=
    close reps18_28 [x12,x6,x40,x7,x8,x0,x39,x41,x13,x52,x53,x15,x24,x60,x18,x27] [944250391679206011724057064767535, 946130977226803470839650783346726, 944231822577509926309540303208528, 946130981760275294394526294622248] sub18_28 (by decide +kernel)
  private theorem end18_28_5x3 : Remainder graph18_28.1 u18_28_5x3 18 reps18_28 := by
    apply split_at [x2]
    have h : ends graph18_28.1 u18_28_5x3 [x2] = [u18_28_5x3x0,u18_28_5x3x1,u18_28_5x3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_5x3x0,List.forall_mem_cons.mpr ⟨end18_28_5x3x1,List.forall_mem_cons.mpr ⟨end18_28_5x3x2,(by simp)⟩⟩⟩
  theorem end18_28_5 : Remainder graph18_28.1 s18_28_5 18 reps18_28 := by
    apply split_at [x33]
    have h : ends graph18_28.1 s18_28_5 [x33] = [u18_28_5x0,u18_28_5x1,u18_28_5x2,u18_28_5x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_28_5x0,List.forall_mem_cons.mpr ⟨end18_28_5x1,List.forall_mem_cons.mpr ⟨end18_28_5x2,List.forall_mem_cons.mpr ⟨end18_28_5x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_28_0 : Remainder graph18_28.1 s18_28_6 18 reps18_28 := by
    apply branch18_28_0
    unfold kids18_28_0
    exact List.forall_mem_cons.mpr ⟨end18_28_0,List.forall_mem_cons.mpr ⟨end18_28_1,List.forall_mem_cons.mpr ⟨end18_28_2,(by simp)⟩⟩⟩
  private theorem joined18_28_1 : Remainder graph18_28.1 s18_28_7 18 reps18_28 := by
    apply branch18_28_1
    unfold kids18_28_1
    exact List.forall_mem_cons.mpr ⟨end18_28_3,List.forall_mem_cons.mpr ⟨end18_28_4,List.forall_mem_cons.mpr ⟨end18_28_5,(by simp)⟩⟩⟩
  private theorem joined18_28_2 : Remainder graph18_28.1 s18_28_8 18 reps18_28 := by
    apply branch18_28_2
    unfold kids18_28_2
    exact List.forall_mem_cons.mpr ⟨joined18_28_0,List.forall_mem_cons.mpr ⟨joined18_28_1,(by simp)⟩⟩
end
theorem checked18_28 : Pack.Checked graph18_28.1 18 reps18_28 :=
  Orchard.Stage.finish joined18_28_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_28LLL : passes 18 (((reps18_28.take 58).take 29).take 14) = true := by decide +kernel
  private theorem good18_28LLR : passes 18 (((reps18_28.take 58).take 29).drop 14) = true := by decide +kernel
  private theorem good18_28LL : passes 18 ((reps18_28.take 58).take 29) = true := divide 14 good18_28LLL good18_28LLR
  private theorem good18_28LRL : passes 18 (((reps18_28.take 58).drop 29).take 14) = true := by decide +kernel
  private theorem good18_28LRR : passes 18 (((reps18_28.take 58).drop 29).drop 14) = true := by decide +kernel
  private theorem good18_28LR : passes 18 ((reps18_28.take 58).drop 29) = true := divide 14 good18_28LRL good18_28LRR
  private theorem good18_28L : passes 18 (reps18_28.take 58) = true := divide 29 good18_28LL good18_28LR
  private theorem good18_28RLL : passes 18 (((reps18_28.drop 58).take 29).take 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_28RLR : passes 18 (((reps18_28.drop 58).take 29).drop 14) = true := by decide +kernel
  private theorem good18_28RL : passes 18 ((reps18_28.drop 58).take 29) = true := divide 14 good18_28RLL good18_28RLR
  private theorem good18_28RRL : passes 18 (((reps18_28.drop 58).drop 29).take 14) = true := by decide +kernel
  private theorem good18_28RRR : passes 18 (((reps18_28.drop 58).drop 29).drop 14) = true := by decide +kernel
  private theorem good18_28RR : passes 18 ((reps18_28.drop 58).drop 29) = true := divide 14 good18_28RRL good18_28RRR
  private theorem good18_28R : passes 18 (reps18_28.drop 58) = true := divide 29 good18_28RL good18_28RR
  private theorem good18_28 : passes 18 reps18_28 = true := divide 58 good18_28L good18_28R
end
theorem valid18_28 : ∀ k ∈ reps18_28, Packing (Keys.row 18 k) := sound good18_28
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_28 : List Nat := []
def set18_28_0 : List Pair := (Classify.Pack.Term.reps18_28.drop 0).zip [.s 0xc0009000c05480000000c08280001020100040a20002e0201000101100119,.s 0x4040001220027100c040000440744018600501a0c03410a18082810c905510018001a,.s 0x8001000000186021401d40c00000600240003066502000001042e05d8123009041002,.s 0x500020004000500140000002a0200021501050250042002080009002c0103,.s 0xc0002040c000c00140000080a000202380100000004000009050900160003,.s 0x100100011100e2010403110600090000200541040d00d0004804100ac8013000200403,.s 0x18000200040a0c0006000008200200025900000200040000090920033c010a,.s 0x14040900020900001100000000002208060100040005540012090000380402]
def set18_28_8 : List Pair := (Classify.Pack.Term.reps18_28.drop 8).zip [.s 0x18000100050928050000000802000000090444000400060008090101081008,.s 0x4000402010413040503050144004401b0084204080044004c04060ad1007104181112,.s 0x40004040c02030300010d0042004400ba0343025104480a04001602c1013804200103,.s 0x404000014001000000c010150006000180001000008050260000602c5046100141100,.s 0x90005001400440500000000440001020100400800002e0000000101201008,.s 0x100009000800030001000009040514000001060102006600120c0a006a0622,.a 0xb3679a345770283612858901491524f23500134513450 0xc0020000 34 [0x1f0c096101c410003467,0x2a1001c1000269a,0x1408070000028ab],.s 0x404000000040000010425004800a40060030020040404020d010206d00120002a010a]
def set18_28_16 : List Pair := (Classify.Pack.Term.reps18_28.drop 16).zip [.s 0x10200000f020c01090018030001200c0c00e2082805d50401201203c1003100280608,.s 0x404000224002d100005050044020c08ec0042280102010201211e12d9006000380302,.s 0x20042204000065100c04053042044400200002228500040818110212d00560010c0003,.s 0x170001030100010000090800400122080c0140004c0006000a0900017a0327,.s 0x100010000000000000100010201200104000c0006000a000a01380726,.s 0x101060401002301020011044103110782003a201e0994016a01d409c8017808120116,.s 0x4000400120002040c02410442001400d20310005d0900020c080003c00c5003240100,.s 0x2400060103000b2009000402222230051202d1005104410844041602190159011e0100]
def set18_28_24 : List Pair := (Classify.Pack.Term.reps18_28.drop 24).zip [.s 0x2700431003010111120000020a02530055011021590a08004c0104090e0802,.s 0x2000a0000000000000400001202040100010002040401000c0a0c0003,.s 0xa000800000000000004220202022904000204040000090110003c0103,.s 0x2000010010000c00005092105000a00040600a3022005440050012001c0002000021009,.a 0xb367aa384990512681248045751423f47300132713270 0xe0040000 44 [0x50401d830378201b01000456a,0xc8201e010002679,0x541009c0000289b],.a 0xb3768a345670592691239084581435f51200132413240 0xa0060000 1 [0x101407440200c01c20004467,0x141000178a,0x1104010000029ab],.a 0xb3768a364570526614959081281534f52300132413240 0x100000000 29 [0x2584030e181920803b82019c00005479,0x558200ac0000278a,0xa020008000029ab],.s 0x60002000c05010485020006500042080803e1044000040034002201080059021a0012]
def set18_28_32 : List Pair := (Classify.Pack.Term.reps18_28.drop 32).zip [.a 0xb3768a3647807917925690546f6120514230132413240 0x40040000 2 [0x86030a061006181c20005348,0x141000158a,0x8000019ab],.s 0x60024020000011004012405441244089802c102010444002508040201007801161016,.s 0x2004240085110344120c050122002400ea0200045108010054042c00d00820040a1017,.s 0x1800000100001008070000000410001002002311000210020200050544001e0115,.s 0x404020400030802000004005002a605600251001401010645102002d00059082a0014,.a 0xb3769a345678026614838159490512f52300132413240 0x80060137 3 [0x8280c10080602410004457,0x3060182000279a,0x502028000028ab],.s 0x40224044810080004200d120001a00c300080000900050021201202d10548001e0414,.a 0xb3769a345990814705848163562345f51200132413240 0xc0060896 1 [0xc0a027100b2180f02000467a,0x30080e8000028ab]]
def set18_28_40 : List Pair := (Classify.Pack.Term.reps18_28.drop 40).zip [.s 0x8042400031404042300e31450010a02420a43285102010059032204d400710f060606,.s 0x53000711010023000009021404003800460146214c0426040a09020168032d,.s 0x100010000000000000100010201200104000c0006000a000a01380726,.s 0x40224000d04020400010d1214005608ca1080227901010001291e00d90569001e0001,.s 0x10300021101010311082502000c00011004e0040801c00458213003d10030281a0112,.s 0x5001800050001041104210018054810c80001200102c40048010e1045100c000a0011,.a 0xb376aa345990712726456158380514f52300132413240 0x140040000 1 [0x40200102380744603080a07f9100a1018043c20007469,0x400000178a,0x4001000189b],.s 0x4401000024204410020100300010ba010a000200500254200002020040014d003c0012]
def set18_28_48 : List Pair := (Classify.Pack.Term.reps18_28.drop 48).zip [.s 0x1000300210144040000000108030100050010004d04160401005000040114,.s 0x1010c0224020112110100110a0182090a000008d500c10059083600d0024809041308,.s 0x401080011008500100013084102400500004001040206107604ae02ca0940007c0409,.s 0x101040011008c030900000800040601500100044000d00650000a00c8086004080017,.s 0x400000009000c0104000004000050000002000001040100340001005001300006,.s 0x40000000000040200000000060072020000400000020001000009007103360100,.s 0x1010000110080010200030800030001040042000600d20052112200c2093000200222,.s 0x40000000000040200000000060072020000400000020001000009007103360100]
def set18_28_56 : List Pair := (Classify.Pack.Term.reps18_28.drop 56).zip [.s 0xc0400000c0106001004c2005003480018015304060344011402000009006500120001,.s 0x30200021201100114002001000c06001000c1044104c1000008140ad1002000341013,.s 0x200000000a000c01050000000604101003006904000005090612180118000a0000,.s 0x2400000003100500140000140008580103022800040015040400080530010e0006,.s 0x4002100140014000004000050000002000c0400210020080000400100000c,.a 0xb3867a3746890167059291456f6230513240123412340 0x80020000 14 [0x3810001478,0x618020803020580000458a,0x8000019ab],.s 0x340000000a000c001400000006043210030060080002010d0414180919012c0104,.a 0xb3869a345680716623747923590514f51200132413240 0x80060136 7 [0xc28110c048804820004458,0x708040200c0000389a]]
def set18_28_64 : List Pair := (Classify.Pack.Term.reps18_28.drop 64).zip [.s 0x9000000000009000d0005000000062400010300210444203501060009011100340000,.s 0xa02000044120a048c200004000116140a00c10248040400202108109105190010041a,.s 0x10c040009000003840404010c008240800000024000c40828010000c100210538101c,.s 0x8010000000104022100a40500030000040041060104840240002c00d80021213a1305,.s 0x1410003100101000000010201000001000400512149042410410040051a060a,.s 0x40000020062002002100001100020a035300450100010d02040440004d00300402,.s 0x2000a0000000000000400001202040100010002040401000c0a0c0003,.s 0xa000800000000000004220202022904000204040000090110003c0103]
def set18_28_72 : List Pair := (Classify.Pack.Term.reps18_28.drop 72).zip [.s 0x400000a000c010100000006001a000200610400040001060000001901240009,.s 0xa082402830403012110a4101203420026035102d001452a5d042604d000310024051b,.s 0xc082401800403012114a01018034801e20241080502512949042604d5003400140413,.s 0xd00000105001301230000050a0130030204440054004c021602041045023c0601,.s 0x110003000300000a00010200530405090000590202000101000502010a,.s 0x1100030011092400000c0001100022042805000478051403000100000a0102,.a 0xb3869a364990815814677053461245f52300132413240 0xa0040000 28 [0x303012080ec10003279,0x1c20020004c1000358a],.s 0x20000822406030040000105200c0196098200e31070030100612134018900290106071a]
def set18_28_80 : List Pair := (Classify.Pack.Term.reps18_28.drop 80).zip [.s 0x44000000442045100a0001300011b0040a0203024500042118020e044900200002040f,.s 0x80000000300120041000002000500017600000102110400260008005001020602,.s 0x49000b110801030000100201020802006204460406093e001a004a007a042a,.s 0x60006001004400c0005040024024401e803c104090810200d100200190140001e010b,.s 0x2400220003040804080003002210620502000209fa1102040a1120004200402050062b,.s 0xa0008000a0003000002000024084a000204040c200000010800400008001a,.s 0x12800000008110000490000040211040003022010550411011001090258012a011f,.s 0x44000000062400200a0600001810a8048203420007020401050a040401100c03240212]
def set18_28_88 : List Pair := (Classify.Pack.Term.reps18_28.drop 88).zip [.s 0x21000001001000000c00000420010012000209004500090030004902000118010f,.s 0x2100001000010009040000010004201200020800450208001600490001013e030e,.a 0xb3a67a485790514780348153661245f52300132413240 0x40040000 1 [0x108070c0c101410004279,0xc0000189b],.a 0xb3a68a495690815814356137470523f52400123412340 0xa0000000 28 [0x60408800002269,0x82002000301000378a,0x2040300000279b],.s 0x22020010000011000010030046000a0130050201000902004a001201300324,.s 0x2200240200000400001100000a01821106002201e0010409260c100008004a01000708,.a 0xb3a68a495890816814377052462345f51300123412340 0x20000129 1 [0xc00001259],.s 0x2210000200110000001100004601080120010004100904004a00020038032e]
def set18_28_96 : List Pair := (Classify.Pack.Term.reps18_28.drop 96).zip [.s 0x420002000c24001004040c00060464088a022302f001000801000221080049003a001c,.s 0xc00000084111004420c851424012401da10010402000500740402020509540618091e,.s 0xc000000841108048d00101424012401da0200000010040451002002010059013e091c,.s 0x12000a00820084010d0c0002040020009342490400020408160208100901300111,.s 0x20000140014011004920c070014002400980042042309040064070602400541242c001b,.s 0x4000000000008000c000400000000006a020202000400040000000009006900320002,.s 0x40008200140085050001042812006200360a21429103400221050e2309007800280304,.s 0x600060009050c0001001403660090009000100541061508220200000000220510]
def set18_28_104 : List Pair := (Classify.Pack.Term.reps18_28.drop 104).zip [.s 0x40000000002403200b060100001000044000430006000401490206040010680a26000c,.s 0xa0c0002000404040000a0008200462026020100d80001000100200440004801040016,.s 0xa0c0002411404000510a0008200260046230000d80004284c04020601006901180007,.s 0xc0c0000000405010000a0008800200090000300070244210100060644013000000204,.a 0xb3a69a485990814816357053462345f51200132413240 0x20000896 1 [0x800001279],.s 0x4410000400210000000046002a12010010010006010904004900010110011d,.s 0x4404001000002100000046000a100310200501020009020049002101300116,.s 0xc000c00180028002800000040040000080002042000000402092100010010]
def set18_28_112 : List Pair := (Classify.Pack.Term.reps18_28.drop 112).zip [.s 0x4800000000210c1005051800000442002800200204014512200112230105190106011a,.s 0x4481000000c204500000106086a0001021901000601010a1249050900160517,.s 0x20400004402061600012400820062002e026206f113000200011a05d10330202e1104,.s 0xc000c00180028002800000041040000080002082000000402052100010010]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_28_0 : good 18 openCases18_28 set18_28_0 = true := by decide +kernel
  private theorem pass18_28_8 : good 18 openCases18_28 set18_28_8 = true := by decide +kernel
  private theorem pass18_28_16 : good 18 openCases18_28 set18_28_16 = true := by decide +kernel
  private theorem pass18_28_24 : good 18 openCases18_28 set18_28_24 = true := by decide +kernel
  private theorem pass18_28_32 : good 18 openCases18_28 set18_28_32 = true := by decide +kernel
  private theorem pass18_28_40 : good 18 openCases18_28 set18_28_40 = true := by decide +kernel
  private theorem pass18_28_48 : good 18 openCases18_28 set18_28_48 = true := by decide +kernel
  private theorem pass18_28_56 : good 18 openCases18_28 set18_28_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_28_64 : good 18 openCases18_28 set18_28_64 = true := by decide +kernel
  private theorem pass18_28_72 : good 18 openCases18_28 set18_28_72 = true := by decide +kernel
  private theorem pass18_28_80 : good 18 openCases18_28 set18_28_80 = true := by decide +kernel
  private theorem pass18_28_88 : good 18 openCases18_28 set18_28_88 = true := by decide +kernel
  private theorem pass18_28_96 : good 18 openCases18_28 set18_28_96 = true := by decide +kernel
  private theorem pass18_28_104 : good 18 openCases18_28 set18_28_104 = true := by decide +kernel
  private theorem pass18_28_112 : good 18 openCases18_28 set18_28_112 = true := by decide +kernel
end
def table18_28 := set18_28_0 ++ set18_28_8 ++ set18_28_16 ++ set18_28_24 ++ set18_28_32 ++ set18_28_40 ++ set18_28_48 ++ set18_28_56 ++ set18_28_64 ++ set18_28_72 ++ set18_28_80 ++ set18_28_88 ++ set18_28_96 ++ set18_28_104 ++ set18_28_112
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_28 : Eliminate 18 Classify.Pack.Term.reps18_28 openCases18_28 := by
  exact Audit.Short.finish table18_28 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_28_0 pass18_28_8) pass18_28_16) pass18_28_24) pass18_28_32) pass18_28_40) pass18_28_48) pass18_28_56) pass18_28_64) pass18_28_72) pass18_28_80) pass18_28_88) pass18_28_96) pass18_28_104) pass18_28_112) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_28 : List Nat := []
theorem final18_28 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_28 retained18_28 :=
  finish18 _ _ _ screened18_28 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_29 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(1,10),(1,11),(2,8),(3,9),(4,11),(5,11),(6,10),(6,11)],[1,7,10,11,0,6,4,5,2,8,3,9],3025980,32)
end Orchard.Orbit
namespace Orchard.Stage
def s18_29_0 : List Triple := Classify.Keys.row 6 0x2ab38b79b37a49a58a
def s18_29_1 : List Triple := Classify.Keys.row 6 0x2ab38b79b37a45a89a
def s18_29_2 : List Triple := Classify.Keys.row 6 0x2ab38b79b35a49a78a
def s18_29_3 : List Triple := Classify.Keys.row 6 0x2ab38b79b35a47a89a
def s18_29_4 : List Triple := Classify.Keys.row 6 0x29b38b7ab25a34a89a
def s18_29_5 : List Triple := Classify.Keys.row 6 0x29b38b7ab23a45a89a
def s18_29_6 : List Triple := Classify.Keys.row 3 0x2ab38b79b
def s18_29_7 : List Triple := Classify.Keys.row 3 0x29b38b7ab
def s18_29_8 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_29_0 : List (List Triple) := [s18_29_0,s18_29_1,s18_29_2,s18_29_3]
private def maps18_29_0 : List Nat := [946151867466211566992829672849411,946151867466211566992829672849410,946151407772196328644563393937411,946151407772196328644563393937410,946151403238724505089687882661889,946151867466211566992829672849408,946151407772196328644563393937408]
def kids18_29_1 : List (List Triple) := [s18_29_4,s18_29_5]
private def maps18_29_1 : List Nat := [943833979587893735984348801630209,943834448348852621442366103093248,944131553975989988074634288037888,945854766372546023915436999180288,945854297611587138457419697717248]
def kids18_29_2 : List (List Triple) := [s18_29_6,s18_29_7]
private def maps18_29_2 : List Nat := [943953290585540474979850989600768,946033029762995543343406896119808,944250396212677835278932576043009,943834448348852621442366103093248,945735924135858170377952112672768,944131553975989988074634288037888,943833979587893735984348801630209,945854766372546023915436999180288,944250396212677835278932576043008,946151403238724505089687882661888]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_29_0 : allSteps graph18_29.1 kids18_29_0 (starPaths graph18_29.1 s18_29_6 0xb9876543210a 8) maps18_29_0 = true := by decide +kernel
  theorem branch18_29_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_29_0, Remainder graph18_29.1 B m keys) :
      Remainder graph18_29.1 s18_29_6 m keys :=
    reduce 0xb9876543210a 8 maps18_29_0 pass18_29_0 h
  private theorem pass18_29_1 : allSteps graph18_29.1 kids18_29_1 (starPaths graph18_29.1 s18_29_7 0xb9876543210a 8) maps18_29_1 = true := by decide +kernel
  theorem branch18_29_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_29_1, Remainder graph18_29.1 B m keys) :
      Remainder graph18_29.1 s18_29_7 m keys :=
    reduce 0xb9876543210a 8 maps18_29_1 pass18_29_1 h
  private theorem pass18_29_2 : allSteps graph18_29.1 kids18_29_2 (starPaths graph18_29.1 s18_29_8 0xa9876543210b 6) maps18_29_2 = true := by decide +kernel
  theorem branch18_29_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_29_2, Remainder graph18_29.1 B m keys) :
      Remainder graph18_29.1 s18_29_8 m keys :=
    reduce 0xa9876543210b 6 maps18_29_2 pass18_29_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_29 : List Nat := [0x9ab78b58a46745937a36827925624a23b169148135089057034012,0x9ab78b58a47945637a36826725924a23b169148135089057034012,0x9ab78b58a47946837a35626725924a23b169145138089057034012,0x9ab78b56748a45937a36826925a24723b189146135079058034012,0x9ab78b56948a45737a36826725a24923b189146135079058034012,0x9ab78b68948a45737a35626725a24923b159146138079058034012,0x9ab78b56947a46838a35726725a24923b189145136079058034012,0x9ab78b68947a45638a35726725a24923b159148136079058034012,0x9ab78b56847a45938a36727925a24623b169148135089057034012,0x9ab78b56947a45838a36727925a24623b168149135089057034012,0x9ab78b56848a47936735a27a25924623b169145138089057034012,0x9ab78b56848a47936735a27a26924523b159146138089057034012,0x9ab78b68948a45736735a27a25624923b159146138079058034012,0x9ab78b68948a45736735a27a25924623b156149138079058034012,0x9ab78b56847945a38a36727a25924623b169148135089057034012,0x8ab79b56849a47836735a27a25924623b169145138089057034012,0x8ab79b56849a47836735a27a26924523b159146138089057034012,0x8ab79b56847a46937835a29a26724523b159148136089057034012,0x8ab79b56947a46837835a29a26724523b158149136089057034012,0x8ab79b67849a45637a35826925a24723b159148136089057034012,0x8ab79b67849a45837a35626925a24723b159146138089057034012,0x8ab79b56749a45837a36826925a24723b189146135078059034012,0x8ab79b67846945a37a35829a25624723b159148136089057034012,0x89b7ab59a47845638a36726925724a23b168149135079058034012,0x89b7ab56849a45738a36727925a24623b169148135078059034012,0x89b7ab67849a45638a35726925a24723b159148136079058034012,0x89b7ab56947845a38a36729a25724623b168149135079058034012,0x89b7ab56847945a38a36729a25724623b169148135078059034012,0x89b7ab67846945a38a35729a25624723b159148136079058034012,0x9ab78a56847945a38b36727b25924623a169148135089057034012,0x9ab57a56848a47938b36727b26924523a189146135078059034012,0x9ab67858a47945638b37a27b25924a236169148135089057034012,0x9ab67958a47845638b37a27b25924a236168149135089057034012,0x9ab67858a47945638b37a27b26924a235159148136089057034012,0x9ab67856948a45738b37a27b25a249236189146135079058034012,0x9ab67956848a45738b37a27b25a249236189146135078059034012,0x89b78a59a4684573ab36727b26924a235156149138079058034012,0x8ab79a67846945a37b35829b25624723a159148136089057034012,0x8ab67957a49a45837b36829b25624723a189146135078059034012,0x8ab67957a49a46837b35829b25624723a189145136078059034012,0x8ab57a56949a47837b36829b26724523a189146135079058034012,0x8ab68957a49a47837b35629b26724523a159146138079058034012,0x8ab67956849a47837b35a29b27a245236159146138089057034012,0x8ab68956749a47837b35a29b27a245236159146138079058034012,0x89a7ab56947845a38b36729b25724623a168149135079058034012,0x89a7ab56847945a38b36729b25724623a169148135078059034012,0x89a7ab67846945a38b35729b25624723a159148136079058034012,0x7ab67859a48a46938b35729b25624723a189145136079058034012,0x7ab67958a49a46838b35729b25624723a189145136078059034012,0x89a7ab67846945738b35a29b25624a237159148136079058034012,0x79a78b58a4674593ab36829b25624a237169148135089057034012,0x78b68959a48a4573ab36729b27a246235156149138079058034012,0x78b68959a48a4673ab35729b27a245236156149138079058034012,0x78b59a56848a4793ab36729b27a246235169145138089057034012,0x89b67859a47a45638a37b2ab257249236169148135079058034012,0x89b67857a49a45638a37b2ab259247236169148135079058034012,0x89b67857a49a45638a37b2ab269247235159148136079058034012,0x79b67859a48a45638b37a2ab269247235158149136089057034012,0x79b67858a49a45638b37a2ab259247236169148135089057034012,0x79b67858a49a45638b37a2ab269247235159148136089057034012]
theorem sub18_29 : reps18_29 ⊆ reps18_29 := fun _ h => h
private def u18_29_0x0 := Classify.Keys.row 7 0x2ab38b79b37a49a58a078
private def u18_29_0x1 := Classify.Keys.row 7 0x2ab38b79b37a49a58a478
private def u18_29_0x2 := Classify.Keys.row 7 0x2ab38b79b37a49a58a678
private def u18_29_1x0 := Classify.Keys.row 7 0x2ab38b79b37a45a89a013
private def u18_29_1x1 := Classify.Keys.row 7 0x2ab38b79b37a45a89a023
private def u18_29_1x2 := Classify.Keys.row 7 0x2ab38b79b37a45a89a034
private def u18_29_1x3 := Classify.Keys.row 7 0x2ab38b79b37a45a89a035
private def u18_29_2x0 := Classify.Keys.row 7 0x2ab38b79b35a49a78a037
private def u18_29_2x0x0 := Classify.Keys.row 8 0x2ab38b79b35a49a78a037123
private def u18_29_2x0x1 := Classify.Keys.row 8 0x2ab38b79b35a49a78a037134
private def u18_29_2x0x2 := Classify.Keys.row 8 0x2ab38b79b35a49a78a037136
private def u18_29_2x1 := Classify.Keys.row 7 0x2ab38b79b35a49a78a237
private def u18_29_2x2 := Classify.Keys.row 7 0x2ab38b79b35a49a78a347
private def u18_29_2x3 := Classify.Keys.row 7 0x2ab38b79b35a49a78a367
private def u18_29_2x3x0 := Classify.Keys.row 8 0x2ab38b79b35a49a78a367013
private def u18_29_2x3x1 := Classify.Keys.row 8 0x2ab38b79b35a49a78a367023
private def u18_29_2x3x2 := Classify.Keys.row 8 0x2ab38b79b35a49a78a367034
private def u18_29_3x0 := Classify.Keys.row 7 0x2ab38b79b35a47a89a037
private def u18_29_3x1 := Classify.Keys.row 7 0x2ab38b79b35a47a89a237
private def u18_29_3x2 := Classify.Keys.row 7 0x2ab38b79b35a47a89a367
private def u18_29_5x0 := Classify.Keys.row 7 0x29b38b7ab23a45a89a012
private def u18_29_5x1 := Classify.Keys.row 7 0x29b38b7ab23a45a89a024
private def u18_29_5x2 := Classify.Keys.row 7 0x29b38b7ab23a45a89a025
private def u18_29_5x3 := Classify.Keys.row 7 0x29b38b7ab23a45a89a027
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_29_0x0 : Remainder graph18_29.1 u18_29_0x0 18 reps18_29 :=
    close reps18_29 [x60,x25,x40,x46,x17,x41,x2,x8,x0,x1,x3,x12,x21,x30,x31,x18,x27,x48,x11,x13,x14] [945735459908371108474810322485259, 945735459908371108474810322485258, 945735459908371108474810322485261, 945735459908371108474810322485260, 946151407772196328644563393937467, 946151407772196328644563393937466, 946151403238724505089687882661945, 945854766372546023915436999180340, 945854766372546023915436999180339, 943953290585540474979850989600804] sub18_29 (by decide +kernel)
  private theorem end18_29_0x1 : Remainder graph18_29.1 u18_29_0x1 18 reps18_29 :=
    close reps18_29 [x6,x25,x46,x60,x7,x17,x30,x2,x12,x21,x31,x3,x13,x22,x38,x8,x18,x27,x48] [946032565535508481440265105932307, 946032565535508481440265105932308, 946033029762995543343406896119829, 945854302145058962012295208992821, 945854766372546023915436999180341, 946032565535508481440265105932309, 946033029762995543343406896119828, 946033029762995543343406896119827] sub18_29 (by decide +kernel)
  private theorem end18_29_0x2 : Remainder graph18_29.1 u18_29_0x2 18 reps18_29 :=
    close reps18_29 [x60,x6,x25,x40,x7,x17,x32,x2,x12,x21,x30,x53,x15,x24,x39,x8,x18,x27,x0,x11,x13] [945854302145058962012295208992819, 943952826358053413076709199413284, 945854302145058962012295208992820, 946151867466211566992829672849465, 946151871999683390547705184124987, 946151871999683390547705184124986, 945735924135858170377952112672781, 945735924135858170377952112672780, 945735924135858170377952112672779, 945735924135858170377952112672778] sub18_29 (by decide +kernel)
  theorem end18_29_0 : Remainder graph18_29.1 s18_29_0 18 reps18_29 := by
    apply split_at [x56]
    have h : ends graph18_29.1 s18_29_0 [x56] = [u18_29_0x0,u18_29_0x1,u18_29_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_29_0x0,List.forall_mem_cons.mpr ⟨end18_29_0x1,List.forall_mem_cons.mpr ⟨end18_29_0x2,(by simp)⟩⟩⟩
  private theorem end18_29_1x0 : Remainder graph18_29.1 u18_29_1x0 18 reps18_29 :=
    close reps18_29 [x30,x21,x31,x6,x7,x8,x1,x3,x17,x18,x11,x13,x14,x56,x25,x40,x46,x27,x42,x48] [946032561002036657885389594656790, 945735919602386346823076601397262, 946032565535508481440265105932310, 945735924135858170377952112672782] sub18_29 (by decide +kernel)
  private theorem end18_29_1x1 : Remainder graph18_29.1 u18_29_1x1 18 reps18_29 :=
    close reps18_29 [x30,x12,x31,x6,x7,x8,x0,x3,x25,x27,x11,x22,x23,x56,x40,x46,x17,x41,x47,x18,x42,x48] [944131549442518164519758776762405, 943834448348852621442366103093277, 943834443815380797887490591817757, 944131553975989988074634288037925] sub18_29 (by decide +kernel)
  private theorem end18_29_1x2 : Remainder graph18_29.1 u18_29_1x2 18 reps18_29 :=
    close reps18_29 [x12,x21,x31,x6,x7,x8,x0,x1,x40,x41,x42,x13,x22,x56,x25,x46,x17,x47,x18,x27] [944131089748502926171492497850405, 943833979587893735984348801630237, 946033029762995543343406896119830, 945735459908371108474810322485262] sub18_29 (by decide +kernel)
  private theorem end18_29_1x3 : Remainder graph18_29.1 u18_29_1x3 18 reps18_29 :=
    close reps18_29 [x12,x21,x30,x6,x7,x8,x0,x1,x46,x47,x48,x14,x23,x56,x25,x40,x17,x41,x18,x27] [944131085215031102616616986574885, 943833984121365559539224312905757, 946033025229523719788531384844310, 945735455374899284919934811209742] sub18_29 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_29_1 : Remainder graph18_29.1 s18_29_1 18 reps18_29 := by
    apply split_at [x2]
    have h : ends graph18_29.1 s18_29_1 [x2] = [u18_29_1x0,u18_29_1x1,u18_29_1x2,u18_29_1x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_29_1x0,List.forall_mem_cons.mpr ⟨end18_29_1x1,List.forall_mem_cons.mpr ⟨end18_29_1x2,List.forall_mem_cons.mpr ⟨end18_29_1x3,(by simp)⟩⟩⟩⟩
  private theorem end18_29_2x0x0 : Remainder graph18_29.1 u18_29_2x0x0 18 reps18_29 :=
    close reps18_29 [x30,x25,x40,x46,x0,x1,x7,x8,x3,x17,x18,x13,x14,x27,x22,x23,x60,x41,x47] [946032565535508481440265105932304, 946032565535508481440265105932303, 943833979587893735984348801630242, 943834443815380797887490591817763] sub18_29 (by decide +kernel)
  private theorem end18_29_2x0x1 : Remainder graph18_29.1 u18_29_2x0x1 18 reps18_29 :=
    close reps18_29 [x21,x40,x25,x46,x0,x3,x7,x8,x1,x17,x18,x11,x14,x41,x22,x38,x60,x27,x48] [943833984121365559539224312905759, 943833984121365559539224312905761, 944131085215031102616616986574890, 944131549442518164519758776762411] sub18_29 (by decide +kernel)
  private theorem end18_29_2x0x2 : Remainder graph18_29.1 u18_29_2x0x2 18 reps18_29 :=
    close reps18_29 [x21,x51,x25,x40,x0,x7,x8,x1,x3,x17,x18,x11,x13,x52,x53] [945735459908371108474810322485253, 945735459908371108474810322485252, 945735455374899284919934811209730, 945735455374899284919934811209729] sub18_29 (by decide +kernel)
  private theorem end18_29_2x0 : Remainder graph18_29.1 u18_29_2x0 18 reps18_29 := by
    apply split_at [x12]
    have h : ends graph18_29.1 u18_29_2x0 [x12] = [u18_29_2x0x0,u18_29_2x0x1,u18_29_2x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_29_2x0x0,List.forall_mem_cons.mpr ⟨end18_29_2x0x1,List.forall_mem_cons.mpr ⟨end18_29_2x0x2,(by simp)⟩⟩⟩
  private theorem end18_29_2x1 : Remainder graph18_29.1 u18_29_2x1 18 reps18_29 :=
    close reps18_29 [x2,x12,x30,x6,x40,x46,x27,x1,x11,x22,x23,x60,x7,x17,x41,x47,x18] [945735919602386346823076601397248, 945854761839074200360561487904818, 945854297611587138457419697717298, 945735455374899284919934811209728] sub18_29 (by decide +kernel)
  private theorem end18_29_2x2 : Remainder graph18_29.1 u18_29_2x2 18 reps18_29 :=
    close reps18_29 [x2,x12,x21,x6,x25,x46,x41,x3,x13,x22,x38,x60,x7,x17,x47,x8,x18,x27,x48] [945735924135858170377952112672771, 943833984121365559539224312905760, 943834448348852621442366103093280, 945735459908371108474810322485251] sub18_29 (by decide +kernel)
  private theorem end18_29_2x3x0 : Remainder graph18_29.1 u18_29_2x3x0 18 reps18_29 :=
    close reps18_29 [x21,x6,x25,x40,x7,x8,x1,x3,x15,x17,x18,x11,x13,x52,x53,x24,x39] [945735924135858170377952112672772, 945735924135858170377952112672773, 945735919602386346823076601397249, 945735919602386346823076601397250] sub18_29 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_29_2x3x1 : Remainder graph18_29.1 u18_29_2x3x1 18 reps18_29 :=
    close reps18_29 [x12,x6,x25,x7,x8,x0,x24,x27,x11,x52,x53,x15,x39,x60,x17,x41] [944131549442518164519758776762410, 944131085215031102616616986574891, 943834448348852621442366103093279, 943834448348852621442366103093281] sub18_29 (by decide +kernel)
  private theorem end18_29_2x3x2 : Remainder graph18_29.1 u18_29_2x3x2 18 reps18_29 :=
    close reps18_29 [x12,x6,x40,x7,x8,x0,x39,x41,x13,x52,x53,x15,x24,x60,x18,x27] [943834443815380797887490591817762, 943833979587893735984348801630243, 946033029762995543343406896119824, 946033029762995543343406896119823] sub18_29 (by decide +kernel)
  private theorem end18_29_2x3 : Remainder graph18_29.1 u18_29_2x3 18 reps18_29 := by
    apply split_at [x2]
    have h : ends graph18_29.1 u18_29_2x3 [x2] = [u18_29_2x3x0,u18_29_2x3x1,u18_29_2x3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_29_2x3x0,List.forall_mem_cons.mpr ⟨end18_29_2x3x1,List.forall_mem_cons.mpr ⟨end18_29_2x3x2,(by simp)⟩⟩⟩
  theorem end18_29_2 : Remainder graph18_29.1 s18_29_2 18 reps18_29 := by
    apply split_at [x33]
    have h : ends graph18_29.1 s18_29_2 [x33] = [u18_29_2x0,u18_29_2x1,u18_29_2x2,u18_29_2x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_29_2x0,List.forall_mem_cons.mpr ⟨end18_29_2x1,List.forall_mem_cons.mpr ⟨end18_29_2x2,List.forall_mem_cons.mpr ⟨end18_29_2x3,(by simp)⟩⟩⟩⟩
  private theorem end18_29_3x0 : Remainder graph18_29.1 u18_29_3x0 18 reps18_29 :=
    close reps18_29 [x56,x12,x21,x30,x25,x7,x8,x0,x1,x3,x17,x41,x18,x27,x42,x48,x11,x13,x14,x22,x38] [944131085215031102616616986574887, 944131085215031102616616986574886, 945735459908371108474810322485255, 945735459908371108474810322485254, 944131549442518164519758776762408, 943834443815380797887490591817758, 944131549442518164519758776762409, 944250391679206011724057064767544, 944250391679206011724057064767543, 944250396212677835278932576043062] sub18_29 (by decide +kernel)
  private theorem end18_29_3x1 : Remainder graph18_29.1 u18_29_3x1 18 reps18_29 :=
    close reps18_29 [x2,x12,x30,x56,x6,x46,x27,x1,x11,x22,x23,x7,x17,x41,x47,x8,x18,x42,x48] [946032565535508481440265105932306, 946032565535508481440265105932305, 945735924135858170377952112672777, 945735924135858170377952112672776, 945735459908371108474810322485256, 945735459908371108474810322485257, 946033029762995543343406896119825, 946033029762995543343406896119826] sub18_29 (by decide +kernel)
  private theorem end18_29_3x2 : Remainder graph18_29.1 u18_29_3x2 18 reps18_29 :=
    close reps18_29 [x56,x2,x12,x21,x6,x25,x52,x53,x15,x24,x39,x7,x17,x41,x8,x18,x27,x42,x0,x3,x11,x13,x22] [944249927451718949820915274580023, 944249931985190773375790785855542, 944131085215031102616616986574889, 944249927451718949820915274580024, 944131085215031102616616986574888, 943833979587893735984348801630238, 945735924135858170377952112672775, 945735924135858170377952112672774, 944131549442518164519758776762407, 944131549442518164519758776762406] sub18_29 (by decide +kernel)
  theorem end18_29_3 : Remainder graph18_29.1 s18_29_3 18 reps18_29 := by
    apply split_at [x33]
    have h : ends graph18_29.1 s18_29_3 [x33] = [u18_29_3x0,u18_29_3x1,u18_29_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_29_3x0,List.forall_mem_cons.mpr ⟨end18_29_3x1,List.forall_mem_cons.mpr ⟨end18_29_3x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_29_4 : Remainder graph18_29.1 s18_29_4 18 reps18_29 :=
    close reps18_29 [x21,x1,x11,x22,x24,x2,x12,x31,x32,x7,x17,x41,x47,x52,x8,x18,x42,x48,x53,x3,x13,x38] [945735455374899284919934811209753, 945735459908371108474810322485271, 944249927451718949820915274579991, 944249931985190773375790785855513, 944131549442518164519758776762415, 943834443815380797887490591817776, 944131553975989988074634288037936, 943834448348852621442366103093295, 944250391679206011724057064767511, 944250396212677835278932576043033, 945735924135858170377952112672791, 945735919602386346823076601397273, 946151867466211566992829672849457, 944250396212677835278932576043032, 945735919602386346823076601397272, 945854766372546023915436999180337] sub18_29 (by decide +kernel)
  private theorem end18_29_5x0 : Remainder graph18_29.1 u18_29_5x0 18 reps18_29 :=
    close reps18_29 [x22,x23,x2,x7,x8,x12,x17,x18,x30,x31,x32,x41,x47,x52,x42,x48,x53] [946151871999683390547705184124972, 946151871999683390547705184124973, 946151867466211566992829672849454, 944250396212677835278932576043035, 944250391679206011724057064767516, 944250396212677835278932576043034, 946151871999683390547705184124974, 944250391679206011724057064767515, 946151867466211566992829672849452, 946151867466211566992829672849453, 944250391679206011724057064767514, 944250396212677835278932576043036] sub18_29 (by decide +kernel)
  private theorem end18_29_5x1 : Remainder graph18_29.1 u18_29_5x1 18 reps18_29 :=
    close reps18_29 [x11,x23,x24,x2,x7,x8,x30,x12,x31,x32,x41,x42,x17,x47,x52,x18,x48,x53] [945854766372546023915436999180333, 945854766372546023915436999180332, 946033025229523719788531384844316, 943953290585540474979850989600794, 944131549442518164519758776762414, 943953290585540474979850989600795, 945735919602386346823076601397275, 945854766372546023915436999180334, 946033025229523719788531384844314, 943953290585540474979850989600796, 944131549442518164519758776762412, 943834443815380797887490591817773] sub18_29 (by decide +kernel)
  private theorem end18_29_5x2 : Remainder graph18_29.1 u18_29_5x2 18 reps18_29 :=
    close reps18_29 [x11,x22,x24,x2,x7,x8,x31,x12,x30,x32,x47,x48,x17,x41,x52,x18,x42,x53] [945854761839074200360561487904813, 945854761839074200360561487904812, 946033029762995543343406896119836, 943953286052068651424975478325274, 944131553975989988074634288037934, 943953286052068651424975478325275, 945735924135858170377952112672795, 945854761839074200360561487904814, 946033029762995543343406896119834, 943953286052068651424975478325276, 944131553975989988074634288037932, 943834448348852621442366103093293] sub18_29 (by decide +kernel)
  private theorem end18_29_5x3 : Remainder graph18_29.1 u18_29_5x3 18 reps18_29 :=
    close reps18_29 [x22,x11,x23,x2,x7,x8,x33,x12,x30,x31,x56,x57,x17,x41,x47,x18,x42,x48] [945735924135858170377952112672794, 945735919602386346823076601397276, 946033029762995543343406896119835, 943834443815380797887490591817774, 944131553975989988074634288037933, 943834448348852621442366103093292, 945735924135858170377952112672796, 945735919602386346823076601397274, 944131549442518164519758776762413, 943834443815380797887490591817772, 946033025229523719788531384844315, 943834448348852621442366103093294] sub18_29 (by decide +kernel)
  theorem end18_29_5 : Remainder graph18_29.1 s18_29_5 18 reps18_29 := by
    apply split_at [x1]
    have h : ends graph18_29.1 s18_29_5 [x1] = [u18_29_5x0,u18_29_5x1,u18_29_5x2,u18_29_5x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_29_5x0,List.forall_mem_cons.mpr ⟨end18_29_5x1,List.forall_mem_cons.mpr ⟨end18_29_5x2,List.forall_mem_cons.mpr ⟨end18_29_5x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_29_0 : Remainder graph18_29.1 s18_29_6 18 reps18_29 := by
    apply branch18_29_0
    unfold kids18_29_0
    exact List.forall_mem_cons.mpr ⟨end18_29_0,List.forall_mem_cons.mpr ⟨end18_29_1,List.forall_mem_cons.mpr ⟨end18_29_2,List.forall_mem_cons.mpr ⟨end18_29_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_29_1 : Remainder graph18_29.1 s18_29_7 18 reps18_29 := by
    apply branch18_29_1
    unfold kids18_29_1
    exact List.forall_mem_cons.mpr ⟨end18_29_4,List.forall_mem_cons.mpr ⟨end18_29_5,(by simp)⟩⟩
  private theorem joined18_29_2 : Remainder graph18_29.1 s18_29_8 18 reps18_29 := by
    apply branch18_29_2
    unfold kids18_29_2
    exact List.forall_mem_cons.mpr ⟨joined18_29_0,List.forall_mem_cons.mpr ⟨joined18_29_1,(by simp)⟩⟩
end
theorem checked18_29 : Pack.Checked graph18_29.1 18 reps18_29 :=
  Orchard.Stage.finish joined18_29_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_29LL : passes 18 ((reps18_29.take 30).take 15) = true := by decide +kernel
  private theorem good18_29LR : passes 18 ((reps18_29.take 30).drop 15) = true := by decide +kernel
  private theorem good18_29L : passes 18 (reps18_29.take 30) = true := divide 15 good18_29LL good18_29LR
  private theorem good18_29RL : passes 18 ((reps18_29.drop 30).take 15) = true := by decide +kernel
  private theorem good18_29RR : passes 18 ((reps18_29.drop 30).drop 15) = true := by decide +kernel
  private theorem good18_29R : passes 18 (reps18_29.drop 30) = true := divide 15 good18_29RL good18_29RR
  private theorem good18_29 : passes 18 reps18_29 = true := divide 30 good18_29L good18_29R
end
theorem valid18_29 : ∀ k ∈ reps18_29, Packing (Keys.row 18 k) := sound good18_29
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_29 : List Nat := []
def set18_29_0 : List Pair := (Classify.Pack.Term.reps18_29.drop 0).zip [.s 0x80002001b02020001040c05240412000005040402000400080562015e060b,.s 0x5020002002a02100040060a042c01140000050400601010010a0542006c0533,.s 0x5001300200008002a060c030c0100000003020168042404020100006e0603,.a 0xb2378a253780591340515946761492f47200127912790 0x220060000 1883 [0x2d901804d404502367c1003b7c430004368,0x370e4201bd900403a34c0000348a,0x3cc43002a4008004f54100039ab],.s 0x2000200020408000302100241031c0414004600500000010a001200c8045a1146052f,.a 0xb2378a253780513340566147259174f49200127912790 0xc0060000 28 [0x30080e80000248a,0x18500b0803e0c0b01004c10005689,0xc08028000029ab],.s 0x400040002020301010048011200080314010650000204004a001000c2003a0138030d,.s 0x8000100080402000206000004000001000004010200080202024e022d]
def set18_29_8 : List Pair := (Classify.Pack.Term.reps18_29.drop 8).zip [.a 0xb2378a253870592340515946869124f48100128912890 0x140060000 147 [0x180c02491409e020080030004367,0x7a0808900000247a,0x4a080528000029ab],.s 0x2020000080408004304130242002e01420418006003020520014001c8055a18540711,.s 0x2010600010203000002000112022e0042010a115000000044109600c003580114010b,.s 0x8010c0103012200c30100000300060100003611000100012810de00d8001801140704,.s 0x200000a000303000600000c011a002400000100000e00000000052802020006,.s 0x200020000020a0003000a0412022e01520006005003000014000401c8045203120020,.s 0xa010b00000000030100000424040e000000100420000a0102042201360016,.s 0x8020a0003022101c100030112020a00660006005000060044003601ca03700130001a]
def set18_29_16 : List Pair := (Classify.Pack.Term.reps18_29.drop 16).zip [.s 0x102060002022200220222001106140342011c11500006012000e004ca032800360400,.s 0x100120041000000420606040400020000020400040006000800080100000b,.s 0x20200020600020101000b0040024401220028006002000020051801d8032800580436,.s 0xa000a0003000a002100240606080e0000060008020000030003020118001a,.s 0x102060101040800210049000301020600000411500006002000fa04da03322050042b,.s 0x101000a00200003010000040506010200000400011a0148001a0020011e022c,.s 0x10101020142020000010500000401420000044200100032001a0050012a2107,.s 0x10800020000012202040402000000000012011001100212041200340128]
def set18_29_24 : List Pair := (Classify.Pack.Term.reps18_29.drop 24).zip [.s 0x102000101220302010105000022000400000016004a012e001a040200600805,.s 0x10000012200000203040000000006000004000002001c0018000801020004,.a 0xb237aa2938907148051672536f6240f51300123412340 0x60017ab1 1 [0x8209020641054100c1094004c000c0080845a,0xc309430602050200820901048100810808478,0x82050200c104c100c004c00006569],.s 0x4000400010003004301520052060600040122300001060050003602c004280144050b,.s 0x60006000201010102024a004003420114004830300046000000240012034800602200,.s 0xa010b00000000030100000424040e000000100420000a0102042201360016,.s 0x3000300010302002301120391021201860008016604c0012a015c0680002a0174052b,.s 0x411102010111030000100200000020010609020010046a0016010a006000700137]
def set18_29_32 : List Pair := (Classify.Pack.Term.reps18_29.drop 32).zip [.a 0xb2738a243789016705969142562345f51300123412340 0x20020000 1 [0xc00001478,0xc0000158a],.s 0x8008001000280010210000000140001144100000200020046102400da002801240506,.a 0xb2738a2537805917904592456f5130614230123412340 0xe0000587 7 [0x44700c060060502a4400f0302702014c100cc0000848a,0x802008410104000039ab],.a 0xb2738a2537807917459690524f5130614230123412340 0x20040597 1 [0x204080000248a,0x3040c00002568],.s 0x41010e010200090119001105c22200000211120070000e005611f62040015005080124,.s 0x103000800000000022100000416010800000604003001100202001a002c010c,.s 0x100830202010000031000011011000104011a001400c00038010603d2004a01282304,.s 0x48120210000001000000210000090608060014020400200106000a0262013c0201]
def set18_29_40 : List Pair := (Classify.Pack.Term.reps18_29.drop 40).zip [.s 0x302000100010002210042020203420110000a003005c0002a01040652001a01203408,.s 0x302010200020203000003000000420110010801720004002a01d8005800220142050a,.a 0xb2937a2735908157058481356f5240614230123412340 0x120000578 7 [0xd01c08c4600b81407a0402250c06102008e0404bc0000849a,0x684202c0040484000038ab],.a 0xb2937a2735907157845680513f5240614230123412340 0x20060587 1 [0x304080000249a],.a 0xb2938907148051672536f6240a2345f51300123412340 0x60030000 4 [0x830001478,0x1020502018101010404569,0xc200810200000389a],.s 0x5000a00010080001300420002060a0480012220120106006200360008010a006e050b,.s 0x126002000c32101010212420001024200140008202200420824103a00c201420174002b,.s 0xa0000000000200000010200000012090a00000400001a0100000a012001240102]
def set18_29_48 : List Pair := (Classify.Pack.Term.reps18_29.drop 48).zip [.s 0xa0000000000200000010200000022090a00000404002a0100000a012001140102,.s 0x80109020a0000000000000102000000060406080001260018000a01160204,.s 0x4004c0050800000102221200c32006000205825020000204421130008200700130012e,.s 0x20000018a020301420a000302080004a601084052000e0444010600c201500136012c,.a 0xb293aa274890714805137354661523f52400123412340 0x80040000 7 [0x80c0a040481000359a,0x20402810002689,0x240000178b],.a 0xb293aa2748908168135670536f6240514230123412340 0x80020000 14 [0x20406010002479,0x20400c1000259a,0x180000178b],.s 0x4a000b12080101100100000000044604061038010208020164001a004a017c040d,.s 0x900080009000301000000000004040c2000000014084a00020108004000100021]
def set18_29_56 : List Pair := (Classify.Pack.Term.reps18_29.drop 56).zip [.s 0x6000a008b050b000103620aa00a4400220caa082a055008420100010000002076020a,.s 0x49000b1108010300001002000001020802006204460406093e001a004a007a042a,.s 0x6000a0282040200010a0000c20a44010008a0011a000208021022004a0000215e0207,.s 0xa0008000a00030000020000000024084a000204040c200000010800400008001a]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_29_0 : good 18 openCases18_29 set18_29_0 = true := by decide +kernel
  private theorem pass18_29_8 : good 18 openCases18_29 set18_29_8 = true := by decide +kernel
  private theorem pass18_29_16 : good 18 openCases18_29 set18_29_16 = true := by decide +kernel
  private theorem pass18_29_24 : good 18 openCases18_29 set18_29_24 = true := by decide +kernel
  private theorem pass18_29_32 : good 18 openCases18_29 set18_29_32 = true := by decide +kernel
  private theorem pass18_29_40 : good 18 openCases18_29 set18_29_40 = true := by decide +kernel
  private theorem pass18_29_48 : good 18 openCases18_29 set18_29_48 = true := by decide +kernel
  private theorem pass18_29_56 : good 18 openCases18_29 set18_29_56 = true := by decide +kernel
end
def table18_29 := set18_29_0 ++ set18_29_8 ++ set18_29_16 ++ set18_29_24 ++ set18_29_32 ++ set18_29_40 ++ set18_29_48 ++ set18_29_56
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_29 : Eliminate 18 Classify.Pack.Term.reps18_29 openCases18_29 := by
  exact Audit.Short.finish table18_29 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_29_0 pass18_29_8) pass18_29_16) pass18_29_24) pass18_29_32) pass18_29_40) pass18_29_48) pass18_29_56) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_29 : List Nat := []
theorem final18_29 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_29 retained18_29 :=
  finish18 _ _ _ screened18_29 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_30 : Certificate := ([(0,7),(0,8),(0,11),(1,7),(2,8),(3,9),(4,9),(5,10),(6,10),(7,11),(8,11),(9,10)],[0,11,1,2,7,8,9,10,3,4,5,6],1575900,32)
end Orchard.Orbit
namespace Orchard.Stage
def s18_30_0 : List Triple := Classify.Keys.row 8 0x1a02903604519b2ab35b46b
def s18_30_1 : List Triple := Classify.Keys.row 8 0x1a02903604519b2ab34b56b
def s18_30_2 : List Triple := Classify.Keys.row 8 0x1a02903604519b26b35b4ab
def s18_30_3 : List Triple := Classify.Keys.row 8 0x1a02903604519b24b3ab56b
def s18_30_4 : List Triple := Classify.Keys.row 8 0x1a02903604516b24b3ab59b
def s18_30_5 : List Triple := Classify.Keys.row 8 0x1a02903604516b23b4ab59b
def s18_30_6 : List Triple := Classify.Keys.row 8 0x1a02903604514b26b3ab59b
def s18_30_7 : List Triple := Classify.Keys.row 8 0x1a02903604514b25b3ab69b
def s18_30_8 : List Triple := Classify.Keys.row 8 0x1a02903604512b3ab46b59b
def s18_30_9 : List Triple := Classify.Keys.row 8 0x1a02903405619b2ab36b45b
def s18_30_10 : List Triple := Classify.Keys.row 8 0x1a02903405619b26b3ab45b
def s18_30_11 : List Triple := Classify.Keys.row 8 0x1a02903405616b24b3ab59b
def s18_30_12 : List Triple := Classify.Keys.row 8 0x1a02903405614b26b3ab59b
def s18_30_13 : List Triple := Classify.Keys.row 8 0x1a02903405612b3ab46b59b
def s18_30_14 : List Triple := Classify.Keys.row 7 0x1a02603405919b279689
def s18_30_15 : List Triple := Classify.Keys.row 7 0x1a02603405918929b679
def s18_30_16 : List Triple := Classify.Keys.row 7 0x1a02603405918927969b
def s18_30_17 : List Triple := Classify.Keys.row 7 0x1a02603405916929b789
def s18_30_18 : List Triple := Classify.Keys.row 7 0x1a02603405912969b789
def s18_30_19 : List Triple := Classify.Keys.row 4 0x1a024036059
def s18_30_20 : List Triple := Classify.Keys.row 8 0x1602403a0591ab29b36b45b
def s18_30_21 : List Triple := Classify.Keys.row 8 0x1602403a0591ab29b35b46b
def s18_30_22 : List Triple := Classify.Keys.row 8 0x1602403a0591ab29b34b56b
def s18_30_23 : List Triple := Classify.Keys.row 8 0x1602403a0591ab25b34b69b
def s18_30_24 : List Triple := Classify.Keys.row 8 0x1602403a0591ab23b45b69b
def s18_30_25 : List Triple := Classify.Keys.row 8 0x1602403a05919b2ab36b45b
def s18_30_26 : List Triple := Classify.Keys.row 8 0x1602403a05919b2ab35b46b
def s18_30_27 : List Triple := Classify.Keys.row 8 0x1602403a05919b2ab34b56b
def s18_30_28 : List Triple := Classify.Keys.row 8 0x1602403a05919b26b35b4ab
def s18_30_29 : List Triple := Classify.Keys.row 8 0x1602403a05919b25b36b4ab
def s18_30_30 : List Triple := Classify.Keys.row 8 0x1602403a05919b23b4ab56b
def s18_30_31 : List Triple := Classify.Keys.row 8 0x1602403a05915b23b4ab69b
def s18_30_32 : List Triple := Classify.Keys.row 8 0x1602403a05913b25b4ab69b
def s18_30_33 : List Triple := Classify.Keys.row 8 0x1602403a05912b35b4ab69b
def s18_30_34 : List Triple := Classify.Keys.row 8 0x1203a0460591ab29b36b45b
def s18_30_35 : List Triple := Classify.Keys.row 8 0x1203a0460591ab29b34b56b
def s18_30_36 : List Triple := Classify.Keys.row 8 0x1203a0460591ab25b34b69b
def s18_30_37 : List Triple := Classify.Keys.row 8 0x1203a0460591ab24b35b69b
def s18_30_38 : List Triple := Classify.Keys.row 8 0x1203a0460591ab23b45b69b
def s18_30_39 : List Triple := Classify.Keys.row 8 0x1203a04605915b23b4ab69b
def s18_30_40 : List Triple := Classify.Keys.row 4 0x1a029036045
def s18_30_41 : List Triple := Classify.Keys.row 4 0x1a029034056
def s18_30_42 : List Triple := Classify.Keys.row 4 0x1a026034059
def s18_30_43 : List Triple := Classify.Keys.row 4 0x1602403a059
def s18_30_44 : List Triple := Classify.Keys.row 4 0x1203a046059
def s18_30_45 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_30_0 : List (List Triple) := [s18_30_0,s18_30_1,s18_30_2,s18_30_3,s18_30_4,s18_30_5,s18_30_6,s18_30_7,s18_30_8]
private def maps18_30_0 : List Nat := [946151799180792224697517284261896,941379449375461802069199338078216,946151799180792224697517284261894,946151799180792224697517284261895,941379376556570636219011438215170,941379376556570636219011438215175,941379449375461802069199338078214,941379449375461802069199338078210,946151799180792224697517284261892,946151799180792224697517284261893,941379376556570636219011438215171,941379376556570636219011438215173,941379449375461802069199338078212,941379449375461802069199338078211,946151799180792224697517284261891,946151871999683390547705184124931,946151799180792224697517284261890,946151871999683390547705184124930,941379376556570636219011438215169,941379376556570636219011438215168]
def kids18_30_1 : List (List Triple) := [s18_30_9,s18_30_10,s18_30_11,s18_30_12,s18_30_13]
private def maps18_30_1 : List Nat := [946151799180792224697517284261892,946151871716341401575525464670212,946151799464134213669697003716612,941379449375461802069199338078212,946151799180792224697517284261891,946151871716341401575525464670211,941379376556570636219011438215169,941379449092119813096762927218689,946151799464134213669697003716611,941379449375461802069199338078211,941379376839912625191447849074689,941379449375461802069199338078209,946151799180792224697517284261890,946151799464134213669697003716610,946151871716341401575525464670210,941379449375461802069199338078210,946151799180792224697517284261889,946151799464134213669697003716609,946151871716341401575525464670209,946151871999683390547705184124929,946151799464134213669697003716608,941379376556570636219011438215168]
def kids18_30_2 : List (List Triple) := [s18_30_14,s18_30_15,s18_30_16,s18_30_17,s18_30_18]
private def maps18_30_2 : List Nat := [946151871716341401575525464670212,946151871716341401575525464670211,946151871716341401575525464670210,946151871716341401575525464670209,946151871716341401575525464670208]
def kids18_30_3 : List (List Triple) := [s18_30_20,s18_30_21,s18_30_22,s18_30_23,s18_30_24,s18_30_25,s18_30_26,s18_30_27,s18_30_28,s18_30_29,s18_30_30,s18_30_31,s18_30_32,s18_30_33]
private def maps18_30_3 : List Nat := [941379449375461802069199338078221,941379449375461802069199338078220,941379449375461802069199338078211,941379449375461802069199338078217,941379449375461802069199338078216,941379449375461802069199338078219,941379449375461802069199338078212,941379449375461802069199338078218,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,941379449375461802069199338078215,941379449375461802069199338078214,941379449375461802069199338078213,946151871999683390547705184124932,946151871999683390547705184124931,941379449375461802069199338078210,941379449375461802069199338078209,941379449375461802069199338078208]
def kids18_30_4 : List (List Triple) := [s18_30_34,s18_30_35,s18_30_36,s18_30_37,s18_30_38,s18_30_39]
private def maps18_30_4 : List Nat := [941398018477157887483716099637253,941379449375461802069199338078210,946133302897987305133188422565892,946133302897987305133188422565891,941379449375461802069199338078213,941379449375461802069199338078212,946133302897987305133188422565890,941379449375461802069199338078211,941398018477157887483716099637250,941398018477157887483716099637252,941398018477157887483716099637251,941398018477157887483716099637249,941398018477157887483716099637248,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,941379449375461802069199338078209,941379449375461802069199338078208]
def kids18_30_5 : List (List Triple) := [s18_30_40,s18_30_41,s18_30_42,s18_30_19,s18_30_43,s18_30_44]
private def maps18_30_5 : List Nat := [946151799180792224697517284261893,946151871716341401575525464670213,946151799464134213669697003716613,941379449375461802069199338078213,941397945658266721633528199774212,941398018193815898511279688777732,941379449092119813096762927218690,946133230079096139283000522702851,946133302614645316161008703111171,941397945941608710605964610633732,941398018477157887483716099637252,941379449375461802069199338078210,946133230362438128255180242157571,946133302897987305133188422565891,946151799180792224697517284261892,946151799464134213669697003716612,941379376556570636219011438215171,941379376839912625191447849074691,946133230362438128255180242157570,946151871716341401575525464670212,941379449375461802069199338078212,941379449092119813096762927218691,941379449375461802069199338078211,946133302897987305133188422565890,941398018193815898511279688777730,941398018477157887483716099637250,941397945658266721633528199774211,941397945941608710605964610633731,941398018193815898511279688777731,941398018477157887483716099637251,941398018477157887483716099637249,941398018193815898511279688777728,941398018477157887483716099637248,946151799180792224697517284261891,946151871716341401575525464670211,946151799464134213669697003716611,946151871999683390547705184124931,946151799464134213669697003716610,946151871716341401575525464670210,941379376556570636219011438215169,946151799464134213669697003716608,941379376556570636219011438215168]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_30_0L : allSteps graph18_30.1 kids18_30_0 (List.take 10 (starPaths graph18_30.1 s18_30_40 0xa9876543210b 8)) (List.take 10 maps18_30_0) = true := by decide +kernel
  private theorem pass18_30_0R : allSteps graph18_30.1 kids18_30_0 (List.drop 10 (starPaths graph18_30.1 s18_30_40 0xa9876543210b 8)) (List.drop 10 maps18_30_0) = true := by decide +kernel
  private theorem pass18_30_0 : allSteps graph18_30.1 kids18_30_0 (starPaths graph18_30.1 s18_30_40 0xa9876543210b 8) maps18_30_0 = true := divide 10 pass18_30_0L pass18_30_0R
  theorem branch18_30_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_30_0, Remainder graph18_30.1 B m keys) :
      Remainder graph18_30.1 s18_30_40 m keys :=
    reduce 0xa9876543210b 8 maps18_30_0 pass18_30_0 h
  private theorem pass18_30_1L : allSteps graph18_30.1 kids18_30_1 (List.take 11 (starPaths graph18_30.1 s18_30_41 0xa9876543210b 8)) (List.take 11 maps18_30_1) = true := by decide +kernel
  private theorem pass18_30_1R : allSteps graph18_30.1 kids18_30_1 (List.drop 11 (starPaths graph18_30.1 s18_30_41 0xa9876543210b 8)) (List.drop 11 maps18_30_1) = true := by decide +kernel
  private theorem pass18_30_1 : allSteps graph18_30.1 kids18_30_1 (starPaths graph18_30.1 s18_30_41 0xa9876543210b 8) maps18_30_1 = true := divide 11 pass18_30_1L pass18_30_1R
  theorem branch18_30_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_30_1, Remainder graph18_30.1 B m keys) :
      Remainder graph18_30.1 s18_30_41 m keys :=
    reduce 0xa9876543210b 8 maps18_30_1 pass18_30_1 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_30_2 : allSteps graph18_30.1 kids18_30_2 (starPaths graph18_30.1 s18_30_42 0xba8765432109 8) maps18_30_2 = true := by decide +kernel
  theorem branch18_30_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_30_2, Remainder graph18_30.1 B m keys) :
      Remainder graph18_30.1 s18_30_42 m keys :=
    reduce 0xba8765432109 8 maps18_30_2 pass18_30_2 h
  private theorem pass18_30_3L : allSteps graph18_30.1 kids18_30_3 (List.take 9 (starPaths graph18_30.1 s18_30_43 0xa9876543210b 8)) (List.take 9 maps18_30_3) = true := by decide +kernel
  private theorem pass18_30_3R : allSteps graph18_30.1 kids18_30_3 (List.drop 9 (starPaths graph18_30.1 s18_30_43 0xa9876543210b 8)) (List.drop 9 maps18_30_3) = true := by decide +kernel
  private theorem pass18_30_3 : allSteps graph18_30.1 kids18_30_3 (starPaths graph18_30.1 s18_30_43 0xa9876543210b 8) maps18_30_3 = true := divide 9 pass18_30_3L pass18_30_3R
  theorem branch18_30_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_30_3, Remainder graph18_30.1 B m keys) :
      Remainder graph18_30.1 s18_30_43 m keys :=
    reduce 0xa9876543210b 8 maps18_30_3 pass18_30_3 h
  private theorem pass18_30_4L : allSteps graph18_30.1 kids18_30_4 (List.take 9 (starPaths graph18_30.1 s18_30_44 0xa9876543210b 8)) (List.take 9 maps18_30_4) = true := by decide +kernel
  private theorem pass18_30_4R : allSteps graph18_30.1 kids18_30_4 (List.drop 9 (starPaths graph18_30.1 s18_30_44 0xa9876543210b 8)) (List.drop 9 maps18_30_4) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_30_4 : allSteps graph18_30.1 kids18_30_4 (starPaths graph18_30.1 s18_30_44 0xa9876543210b 8) maps18_30_4 = true := divide 9 pass18_30_4L pass18_30_4R
  theorem branch18_30_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_30_4, Remainder graph18_30.1 B m keys) :
      Remainder graph18_30.1 s18_30_44 m keys :=
    reduce 0xa9876543210b 8 maps18_30_4 pass18_30_4 h
  private theorem pass18_30_5LL : allSteps graph18_30.1 kids18_30_5 (List.take 10 (List.take 21 (starPaths graph18_30.1 s18_30_45 0xba9876543210 8))) (List.take 10 (List.take 21 maps18_30_5)) = true := by decide +kernel
  private theorem pass18_30_5LR : allSteps graph18_30.1 kids18_30_5 (List.drop 10 (List.take 21 (starPaths graph18_30.1 s18_30_45 0xba9876543210 8))) (List.drop 10 (List.take 21 maps18_30_5)) = true := by decide +kernel
  private theorem pass18_30_5L : allSteps graph18_30.1 kids18_30_5 (List.take 21 (starPaths graph18_30.1 s18_30_45 0xba9876543210 8)) (List.take 21 maps18_30_5) = true := divide 10 pass18_30_5LL pass18_30_5LR
  private theorem pass18_30_5RL : allSteps graph18_30.1 kids18_30_5 (List.take 10 (List.drop 21 (starPaths graph18_30.1 s18_30_45 0xba9876543210 8))) (List.take 10 (List.drop 21 maps18_30_5)) = true := by decide +kernel
  private theorem pass18_30_5RR : allSteps graph18_30.1 kids18_30_5 (List.drop 10 (List.drop 21 (starPaths graph18_30.1 s18_30_45 0xba9876543210 8))) (List.drop 10 (List.drop 21 maps18_30_5)) = true := by decide +kernel
  private theorem pass18_30_5R : allSteps graph18_30.1 kids18_30_5 (List.drop 21 (starPaths graph18_30.1 s18_30_45 0xba9876543210 8)) (List.drop 21 maps18_30_5) = true := divide 10 pass18_30_5RL pass18_30_5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_30_5 : allSteps graph18_30.1 kids18_30_5 (starPaths graph18_30.1 s18_30_45 0xba9876543210 8) maps18_30_5 = true := divide 21 pass18_30_5L pass18_30_5R
  theorem branch18_30_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_30_5, Remainder graph18_30.1 B m keys) :
      Remainder graph18_30.1 s18_30_45 m keys :=
    reduce 0xba9876543210 8 maps18_30_5 pass18_30_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_30 : List Nat := [0x78a67958946b3ab35734825b24723619b16814512a05604a029013,0x67958947845b3ab36835727a26b23419b18a14612505604a029013,0x68957947845b3ab36735827a26b23419b18a14612505604a029013,0x68957947845b37a36b3582ab26723419b18a14612505604a029013,0x78959b46845737a36b3582ab26723418a16914b12505604a029013,0x78a69b57945836835b34726724b23a1ab18914612505604a029013,0x78959b46845738a36734b27a26b2351ab16915812405604a029013,0x69b67857945838a35b34727a24b2361ab18914612505604a029013,0x78a59b46745836835734b27926b23a1ab18915612406904a025013,0x78a59b46845736735834b27926b23a1ab18915612406904a025013,0x67858947a46b3ab35734827925b23619b18a15612406904502a013,0x67858946b45737a35b3482ab27923619b18a15612406904a025013,0x78a57946845b36b35834729b26723a1ab18915612406904a025013,0x67857956b48a37a35834b29b2472361ab18914612506904502a013,0x78a57946b45836835b34729b26723a1ab18915612406904a025013,0x67857946b45838a35b34729b27a2361ab18915612406904a025013,0x78959b5674683ab35834727a24b23618a16b14512906904a025013,0x78959b4674583ab36835727a26b23418a15614b12906904a025013,0x78959b4684573ab36735827a26b23418a15614b12906904a025013,0x78959b56746837a35834b2ab24723618a16b14512906904a025013,0x78959b46845737a36b3582ab26723418a15614b12906904a025013,0x78956746b45838a35b34729b27a2361ab16815912406904a025013,0x78956b46745838a35734b29b27a2361ab16815912406904a025013,0x78956746845b3ab35834729b27a23618a16b15912406904a025013,0x78956846745b3ab35734829b27a23618a16b15912406904a025013,0x78956b48a46737a35834b29b2572361ab16815912406904502a013,0x78956847a46b38a36735b29b2572341ab15914812606904502a013,0x7895684ab46737a35b34829b25723618a16b15912406904502a013]
theorem sub18_30 : reps18_30 ⊆ reps18_30 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_30_0 : Remainder graph18_30.1 s18_30_0 18 reps18_30 :=
    close reps18_30 [x48,x53,x57,x36,x43,x58,x11,x12,x13,x14,x15,x21,x22,x23] [] sub18_30 (by decide +kernel)
  theorem end18_30_1 : Remainder graph18_30.1 s18_30_1 18 reps18_30 :=
    close reps18_30 [x48,x53,x36,x43,x11,x12,x13,x14,x15,x21,x22,x23] [] sub18_30 (by decide +kernel)
  theorem end18_30_2 : Remainder graph18_30.1 s18_30_2 18 reps18_30 :=
    close reps18_30 [x28,x48,x53,x57,x36,x58,x11,x12,x13,x14,x15,x21,x22,x23,x30,x33,x39] [48953354279286684549833825107994] sub18_30 (by decide +kernel)
  theorem end18_30_3 : Remainder graph18_30.1 s18_30_3 18 reps18_30 :=
    close reps18_30 [x28,x48,x53,x43,x11,x12,x13,x14,x15,x21,x23,x33,x39] [53707207518470198641386498736131] sub18_30 (by decide +kernel)
  theorem end18_30_4 : Remainder graph18_30.1 s18_30_4 18 reps18_30 :=
    close reps18_30 [x18,x53,x28,x43,x11,x12,x13,x21] [] sub18_30 (by decide +kernel)
  theorem end18_30_5 : Remainder graph18_30.1 s18_30_5 18 reps18_30 :=
    close reps18_30 [x18,x53,x28,x36,x11,x12,x22,x23,x30,x31,x39,x40,x45,x46] [53707207801812187613566218190859, 48971923380982769964350586667019] sub18_30 (by decide +kernel)
  theorem end18_30_6 : Remainder graph18_30.1 s18_30_6 18 reps18_30 :=
    close reps18_30 [x18,x53,x57,x28,x43,x58,x11,x12,x14,x21,x22,x23,x30,x31,x39,x45] [48953353995944695577397414248460, 53725776620166284055903260295180] sub18_30 (by decide +kernel)
  theorem end18_30_7 : Remainder graph18_30.1 s18_30_7 18 reps18_30 :=
    close reps18_30 [x18,x48,x57,x28,x43,x58,x11,x12,x14,x15,x21,x22,x24,x30,x31,x33,x39,x45,x51] [53725849155715460933911440703509, 48953426531493872455148903251982, 53725849155715460933911440703502, 48953426531493872455148903251989, 53725849155715460933911440703503, 48953426531493872455148903251983] sub18_30 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_30_8 : Remainder graph18_30.1 s18_30_8 18 reps18_30 :=
    close reps18_30 [x18,x53,x57,x28,x43,x58,x12,x13,x14,x21,x22,x23,x24] [] sub18_30 (by decide +kernel)
  theorem end18_30_9 : Remainder graph18_30.1 s18_30_9 18 reps18_30 :=
    close reps18_30 [x48,x53,x36,x43,x11,x12,x13,x14,x15,x21,x22,x23] [] sub18_30 (by decide +kernel)
  theorem end18_30_10 : Remainder graph18_30.1 s18_30_10 18 reps18_30 :=
    close reps18_30 [x48,x53,x28,x43,x58,x11,x12,x13,x14,x15,x21,x22,x23,x31,x33,x39] [48953353995944695577397414248473, 48953353995944695577397414248461] sub18_30 (by decide +kernel)
  theorem end18_30_11 : Remainder graph18_30.1 s18_30_11 18 reps18_30 :=
    close reps18_30 [x18,x53,x28,x43,x11,x12,x13,x23] [] sub18_30 (by decide +kernel)
  theorem end18_30_12 : Remainder graph18_30.1 s18_30_12 18 reps18_30 :=
    close reps18_30 [x18,x53,x57,x28,x43,x58,x11,x12,x14,x21,x22,x31,x32,x38,x39] [53725776620166284055903260295190, 48953353995944695577397414248470] sub18_30 (by decide +kernel)
  theorem end18_30_13 : Remainder graph18_30.1 s18_30_13 18 reps18_30 :=
    close reps18_30 [x18,x53,x57,x28,x43,x58,x12,x13,x21,x22,x23,x24] [] sub18_30 (by decide +kernel)
  theorem end18_30_14 : Remainder graph18_30.1 s18_30_14 18 reps18_30 :=
    close reps18_30 [x11,x15,x17,x28,x29,x21,x22,x51,x55,x56,x58,x33,x40,x61,x34,x41,x65,x37,x44] [941379376839912625191447849074692, 941379376839912625191447849074691, 941379376556570636219011438215172, 941379376556570636219011438215171] sub18_30 (by decide +kernel)
  theorem end18_30_15 : Remainder graph18_30.1 s18_30_15 18 reps18_30 :=
    close reps18_30 [x65,x11,x15,x20,x12,x13,x25,x28,x21,x22,x52,x55,x32,x39,x56,x58,x33,x40,x61,x34,x41] [941379376556570636219011438215175, 941379376839912625191447849074694, 941379376839912625191447849074695, 941379376556570636219011438215174] sub18_30 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_30_16 : Remainder graph18_30.1 s18_30_16 18 reps18_30 :=
    close reps18_30 [x15,x11,x20,x12,x13,x28,x29,x21,x22,x51,x52,x32,x39,x56,x58,x33,x40,x61,x34,x41,x65,x37,x44] [53725849155715460933911440703496, 53725849155715460933911440703497, 941379376839912625191447849074690, 941379376839912625191447849074689, 53725849439057449906091160158217, 53725849439057449906091160158216, 941379376556570636219011438215169, 941379376556570636219011438215170] sub18_30 (by decide +kernel)
  theorem end18_30_17 : Remainder graph18_30.1 s18_30_17 18 reps18_30 :=
    close reps18_30 [x61,x11,x17,x20,x25,x28,x21,x22,x51,x52,x55,x58,x33,x40,x65] [941379376839912625191447849074693, 53725849439057449906091160158214, 53725849155715460933911440703494, 941379376556570636219011438215173] sub18_30 (by decide +kernel)
end
private def u18_30_18x0 := Classify.Keys.row 8 0x01a02603405912969b78938a
private def u18_30_18x1 := Classify.Keys.row 8 0x01a02603405912969b78948a
private def u18_30_19x0 := Classify.Keys.row 5 0x01a024036059279
private def u18_30_19x1 := Classify.Keys.row 5 0x01a024036059679
private def u18_30_19x2 := Classify.Keys.row 5 0x01a024036059789
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_30_18x0 : Remainder graph18_30.1 u18_30_18x0 18 reps18_30 :=
    close reps18_30 [x58,x17,x52,x41,x28,x65,x12,x15,x20,x13,x21,x25,x29,x22,x33,x37,x51] [53707280337361364491574398599187, 941379376556570636219011438215168] sub18_30 (by decide +kernel)
  private theorem end18_30_18x1 : Remainder graph18_30.1 u18_30_18x1 18 reps18_30 :=
    close reps18_30 [x58,x17,x52,x34,x28,x65,x13,x15,x20,x12,x22,x25,x29,x21,x40,x44,x51] [53707280054019375519394679144467, 941379376839912625191447849074688] sub18_30 (by decide +kernel)
  theorem end18_30_18 : Remainder graph18_30.1 s18_30_18 18 reps18_30 := by
    apply split_at [x61]
    have h : ends graph18_30.1 s18_30_18 [x61] = [u18_30_18x0,u18_30_18x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_30_18x0,List.forall_mem_cons.mpr ⟨end18_30_18x1,(by simp)⟩⟩
  private theorem end18_30_19x0 : Remainder graph18_30.1 u18_30_19x0 18 reps18_30 :=
    close reps18_30 [x60,x18,x53,x28,x11,x21,x23,x24,x58,x33,x40,x46,x51,x36,x43,x61,x12,x13,x14,x15,x30,x31,x34,x38,x39,x45] [48953426814835861427585314111512, 48953426814835861427585314111511, 48971995916531946842102075670530, 48971995916531946842102075670529, 48953354279286684549833825107995, 946133230079096139283000522702861] sub18_30 (by decide +kernel)
  private theorem end18_30_19x1 : Remainder graph18_30.1 u18_30_19x1 18 reps18_30 :=
    close reps18_30 [x60,x27,x15,x24,x39,x45,x52,x58,x25,x33,x40,x46,x28,x36,x43,x61,x11,x12,x13,x14,x21,x31] [53725776903508273028082979749895, 53725776903508273028082979749893, 48971995633189957869665664811018, 946133230079096139283000522702858] sub18_30 (by decide +kernel)
  private theorem end18_30_19x2 : Remainder graph18_30.1 u18_30_19x2 18 reps18_30 :=
    close reps18_30 [x61,x18,x27,x53,x58,x25,x33,x40,x46,x17,x34,x41,x47,x28,x36,x43,x11,x12,x13,x14,x15,x21,x23,x30,x31,x39,x45] [53707280337361364491574398599188, 53707280337361364491574398599172, 946133230079096139283000522702874, 48971995633189957869665664811008, 946133230079096139283000522702875, 946133230079096139283000522702873] sub18_30 (by decide +kernel)
  theorem end18_30_19 : Remainder graph18_30.1 s18_30_19 18 reps18_30 := by
    apply split_at [x57]
    have h : ends graph18_30.1 s18_30_19 [x57] = [u18_30_19x0,u18_30_19x1,u18_30_19x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_30_19x0,List.forall_mem_cons.mpr ⟨end18_30_19x1,List.forall_mem_cons.mpr ⟨end18_30_19x2,(by simp)⟩⟩⟩
  theorem end18_30_20 : Remainder graph18_30.1 s18_30_20 18 reps18_30 :=
    close reps18_30 [x18,x53,x28,x43,x11,x12,x13,x21] [] sub18_30 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_30_21 : Remainder graph18_30.1 s18_30_21 18 reps18_30 :=
    close reps18_30 [x18,x53,x28,x43,x11,x12,x13,x21,x23,x30,x32,x33,x38,x45,x46] [946133230079096139283000522702859, 941397945658266721633528199774219] sub18_30 (by decide +kernel)
  theorem end18_30_22 : Remainder graph18_30.1 s18_30_22 18 reps18_30 :=
    close reps18_30 [x18,x53,x28,x43,x11,x12,x13,x23] [] sub18_30 (by decide +kernel)
  theorem end18_30_23 : Remainder graph18_30.1 s18_30_23 18 reps18_30 :=
    close reps18_30 [x28,x18,x27,x57,x43,x12,x13,x21,x31,x39,x45] [946133230079096139283000522702867] sub18_30 (by decide +kernel)
  theorem end18_30_24 : Remainder graph18_30.1 s18_30_24 18 reps18_30 :=
    close reps18_30 [x28,x18,x27,x57,x43,x12,x13,x14,x23,x31,x32,x39] [946133230079096139283000522702868] sub18_30 (by decide +kernel)
  theorem end18_30_25 : Remainder graph18_30.1 s18_30_25 18 reps18_30 :=
    close reps18_30 [x27,x53,x57,x19,x43,x58,x11,x12,x13,x14,x21,x23,x30,x31,x39,x45] [941397945658266721633528199774220, 946133230079096139283000522702860] sub18_30 (by decide +kernel)
  theorem end18_30_26 : Remainder graph18_30.1 s18_30_26 18 reps18_30 :=
    close reps18_30 [x27,x53,x57,x19,x43,x58,x11,x12,x13,x14,x21,x23,x30,x32,x33,x38,x45,x46] [946133230079096139283000522702869, 941397945658266721633528199774222, 946133230079096139283000522702862, 941397945658266721633528199774229, 946133230079096139283000522702863, 941397945658266721633528199774223] sub18_30 (by decide +kernel)
  theorem end18_30_27 : Remainder graph18_30.1 s18_30_27 18 reps18_30 :=
    close reps18_30 [x27,x53,x57,x19,x43,x58,x11,x12,x13,x14,x21,x23,x31,x32,x38,x39] [946133230079096139283000522702870, 941397945658266721633528199774230] sub18_30 (by decide +kernel)
  theorem end18_30_28 : Remainder graph18_30.1 s18_30_28 18 reps18_30 :=
    close reps18_30 [x27,x53,x19,x28,x58,x12,x13,x14,x21] [] sub18_30 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_30_29 : Remainder graph18_30.1 s18_30_29 18 reps18_30 :=
    close reps18_30 [x27,x53,x57,x19,x28,x58,x11,x12,x13,x14,x21,x30,x31,x39,x45] [946133230079096139283000522702872, 946133230079096139283000522702871] sub18_30 (by decide +kernel)
  theorem end18_30_30 : Remainder graph18_30.1 s18_30_30 18 reps18_30 :=
    close reps18_30 [x27,x53,x57,x19,x28,x58,x11,x12,x13,x14,x23,x31,x32,x38,x39] [941397945658266721633528199774216, 941397945658266721633528199774217] sub18_30 (by decide +kernel)
  theorem end18_30_31 : Remainder graph18_30.1 s18_30_31 18 reps18_30 :=
    close reps18_30 [x18,x27,x57,x19,x28,x58,x12,x23,x31,x32,x38,x39] [946133230079096139283000522702866, 946133230079096139283000522702865, 941397945658266721633528199774225, 941397945658266721633528199774226] sub18_30 (by decide +kernel)
  theorem end18_30_32 : Remainder graph18_30.1 s18_30_32 18 reps18_30 :=
    close reps18_30 [x18,x27,x57,x19,x28,x58,x13,x21,x30,x31,x39,x45] [53725849439057449906091160158224, 946133230079096139283000522702864, 941397945658266721633528199774224, 48953426814835861427585314111504] sub18_30 (by decide +kernel)
  theorem end18_30_33 : Remainder graph18_30.1 s18_30_33 18 reps18_30 :=
    close reps18_30 [x18,x27,x19] [] sub18_30 (by decide +kernel)
  theorem end18_30_34 : Remainder graph18_30.1 s18_30_34 18 reps18_30 :=
    close reps18_30 [x18,x53,x57,x28,x43,x58,x12,x13,x14,x21,x22,x23,x24] [] sub18_30 (by decide +kernel)
  theorem end18_30_35 : Remainder graph18_30.1 s18_30_35 18 reps18_30 :=
    close reps18_30 [x18,x53,x57,x28,x43,x58,x12,x13,x21,x22,x23,x24] [] sub18_30 (by decide +kernel)
  theorem end18_30_36 : Remainder graph18_30.1 s18_30_36 18 reps18_30 :=
    close reps18_30 [x18,x27,x28,x58,x12,x13,x21] [] sub18_30 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_30_37 : Remainder graph18_30.1 s18_30_37 18 reps18_30 :=
    close reps18_30 [x18,x27,x28] [] sub18_30 (by decide +kernel)
  theorem end18_30_38 : Remainder graph18_30.1 s18_30_38 18 reps18_30 :=
    close reps18_30 [x18,x27,x28,x58,x12,x13,x14,x23] [] sub18_30 (by decide +kernel)
  theorem end18_30_39 : Remainder graph18_30.1 s18_30_39 18 reps18_30 :=
    close reps18_30 [x18,x27,x19] [] sub18_30 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_30_0 : Remainder graph18_30.1 s18_30_40 18 reps18_30 := by
    apply branch18_30_0
    unfold kids18_30_0
    exact List.forall_mem_cons.mpr ⟨end18_30_0,List.forall_mem_cons.mpr ⟨end18_30_1,List.forall_mem_cons.mpr ⟨end18_30_2,List.forall_mem_cons.mpr ⟨end18_30_3,List.forall_mem_cons.mpr ⟨end18_30_4,List.forall_mem_cons.mpr ⟨end18_30_5,List.forall_mem_cons.mpr ⟨end18_30_6,List.forall_mem_cons.mpr ⟨end18_30_7,List.forall_mem_cons.mpr ⟨end18_30_8,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_30_1 : Remainder graph18_30.1 s18_30_41 18 reps18_30 := by
    apply branch18_30_1
    unfold kids18_30_1
    exact List.forall_mem_cons.mpr ⟨end18_30_9,List.forall_mem_cons.mpr ⟨end18_30_10,List.forall_mem_cons.mpr ⟨end18_30_11,List.forall_mem_cons.mpr ⟨end18_30_12,List.forall_mem_cons.mpr ⟨end18_30_13,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_30_2 : Remainder graph18_30.1 s18_30_42 18 reps18_30 := by
    apply branch18_30_2
    unfold kids18_30_2
    exact List.forall_mem_cons.mpr ⟨end18_30_14,List.forall_mem_cons.mpr ⟨end18_30_15,List.forall_mem_cons.mpr ⟨end18_30_16,List.forall_mem_cons.mpr ⟨end18_30_17,List.forall_mem_cons.mpr ⟨end18_30_18,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_30_3 : Remainder graph18_30.1 s18_30_43 18 reps18_30 := by
    apply branch18_30_3
    unfold kids18_30_3
    exact List.forall_mem_cons.mpr ⟨end18_30_20,List.forall_mem_cons.mpr ⟨end18_30_21,List.forall_mem_cons.mpr ⟨end18_30_22,List.forall_mem_cons.mpr ⟨end18_30_23,List.forall_mem_cons.mpr ⟨end18_30_24,List.forall_mem_cons.mpr ⟨end18_30_25,List.forall_mem_cons.mpr ⟨end18_30_26,List.forall_mem_cons.mpr ⟨end18_30_27,List.forall_mem_cons.mpr ⟨end18_30_28,List.forall_mem_cons.mpr ⟨end18_30_29,List.forall_mem_cons.mpr ⟨end18_30_30,List.forall_mem_cons.mpr ⟨end18_30_31,List.forall_mem_cons.mpr ⟨end18_30_32,List.forall_mem_cons.mpr ⟨end18_30_33,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_30_4 : Remainder graph18_30.1 s18_30_44 18 reps18_30 := by
    apply branch18_30_4
    unfold kids18_30_4
    exact List.forall_mem_cons.mpr ⟨end18_30_34,List.forall_mem_cons.mpr ⟨end18_30_35,List.forall_mem_cons.mpr ⟨end18_30_36,List.forall_mem_cons.mpr ⟨end18_30_37,List.forall_mem_cons.mpr ⟨end18_30_38,List.forall_mem_cons.mpr ⟨end18_30_39,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_30_5 : Remainder graph18_30.1 s18_30_45 18 reps18_30 := by
    apply branch18_30_5
    unfold kids18_30_5
    exact List.forall_mem_cons.mpr ⟨joined18_30_0,List.forall_mem_cons.mpr ⟨joined18_30_1,List.forall_mem_cons.mpr ⟨joined18_30_2,List.forall_mem_cons.mpr ⟨end18_30_19,List.forall_mem_cons.mpr ⟨joined18_30_3,List.forall_mem_cons.mpr ⟨joined18_30_4,(by simp)⟩⟩⟩⟩⟩⟩
end
theorem checked18_30 : Pack.Checked graph18_30.1 18 reps18_30 :=
  Orchard.Stage.finish joined18_30_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_30L : passes 18 (reps18_30.take 14) = true := by decide +kernel
  private theorem good18_30R : passes 18 (reps18_30.drop 14) = true := by decide +kernel
  private theorem good18_30 : passes 18 reps18_30 = true := divide 14 good18_30L good18_30R
end
theorem valid18_30 : ∀ k ∈ reps18_30, Packing (Keys.row 18 k) := sound good18_30
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_30 : List Nat := []
def set18_30_0 : List Pair := (Classify.Pack.Term.reps18_30.drop 0).zip [.s 0x4080004004100020024000600020a020817040401000004010001110001009c00c4,.s 0x400000405030403000a01020178030201000a9d000000200190030e029d000100140610,.s 0x10000050000020210034801100311038208c40004002501b802140215018000080693,.a 0xa04188354772695902b1b364546123f25100135613560 0x40060000 1 [0xc000012ab,0x50808080c0000337a,0x1420001689],.s 0x5030005030004020202030a003000120152020c00000030000903a40208001010000443,.s 0x3000001000100000200000000000a00020004000501b001120015010108000486,.s 0x30000000d0109020407000082003100820011030000110511011e000c002110004444,.s 0x20001010000020002000000030003001b000100010101013a001c0000000400d2]
def set18_30_8 : List Pair := (Classify.Pack.Term.reps18_30.drop 8).zip [.a 0x906188364573546615b2b1a34a0423f41200132513250 0x80060000 28 [0x50201c00002279,0xc0000159b,0x501000178a],.s 0x6000c0009012d052e05300404062000031090010103080228081c02010080000e14c4,.a 0xa02188349579235906b1b254661523f24100134513450 0x80000137 2 [0x802054000023ab,0x380000147a,0x800001678],.s 0x10108000c0521000a05840440030004020221004802800439094a0130022000241215,.s 0x6000802210041004200040512060300131010000004000001258e0621000100280156,.s 0x300000000000400060106000200030300003800010005003801120100021101020282,.s 0x8014d0024002405040500040000010001000106010481209a06800001002c1386,.s 0xa0000000c0009000204040842000102020019000100010001015200010211008000d0]
def set18_30_16 : List Pair := (Classify.Pack.Term.reps18_30.drop 16).zip [.s 0x1100000020030501061106004403020203021200300081001100180800008101084244,.s 0x10200000202000a02100442000001320382049903200405010810200031009102041085,.s 0x50000000300080200062800120110008204d500240605010000180200019101020245,.s 0x101001102050204000c0046018002030303069b020109010288003c083000a104021092,.s 0x10200000202040a03080300004200110451021d022104050009102000310020020e1c49,.s 0x450500000800c6000006030000020102000008020821860401008001204254,.s 0x3000c0305000d020401060404002100a10618010105110011055e000002a1000a02c3,.s 0x3000900000449020a00400400042301a1002103210400041820840181009100a01053]
def set18_30_24 : List Pair := (Classify.Pack.Term.reps18_30.drop 24).zip [.s 0x3000000000445020e01420040042003a1008003210101041120800081008101a81293,.a 0x9061581635725a3623b5f5041b1a34f41200132a132a0 0xc0030000 23 [0x702008041b1082c0182403118861a10c05c000981000929b,0x201868430880823110320204404048060410c112102241040a467,0x18040dd08022106c02088862300c3e2182c0300b0200804110002240000c48a,0x11040221024020003789],.s 0x505000001040100000030010801000100040000040090001101360281008900020285,.s 0x4050001000a00c4000002020203008100000101020000ce0084022901820283]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_30_0 : good 18 openCases18_30 set18_30_0 = true := by decide +kernel
  private theorem pass18_30_8 : good 18 openCases18_30 set18_30_8 = true := by decide +kernel
  private theorem pass18_30_16 : good 18 openCases18_30 set18_30_16 = true := by decide +kernel
  private theorem pass18_30_24 : good 18 openCases18_30 set18_30_24 = true := by decide +kernel
end
def table18_30 := set18_30_0 ++ set18_30_8 ++ set18_30_16 ++ set18_30_24
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_30 : Eliminate 18 Classify.Pack.Term.reps18_30 openCases18_30 := by
  exact Audit.Short.finish table18_30 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_30_0 pass18_30_8) pass18_30_16) pass18_30_24) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_30 : List Nat := []
theorem final18_30 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_30 retained18_30 :=
  finish18 _ _ _ screened18_30 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_31 : Certificate := ([(0,7),(0,8),(0,11),(1,8),(2,9),(2,10),(2,11),(3,9),(4,9),(5,10),(6,10),(8,11)],[2,11,0,1,7,8,9,10,3,4,5,6],1305180,16)
end Orchard.Orbit
namespace Orchard.Stage
def s18_31_0 : List Triple := Classify.Keys.row 8 0x261272382451ab37b46b59b
def s18_31_1 : List Triple := Classify.Keys.row 8 0x261272382451ab36b47b59b
def s18_31_2 : List Triple := Classify.Keys.row 8 0x261272382451ab35b47b69b
def s18_31_3 : List Triple := Classify.Keys.row 8 0x261272382451ab35b46b79b
def s18_31_4 : List Triple := Classify.Keys.row 8 0x261272382451ab34b59b67b
def s18_31_5 : List Triple := Classify.Keys.row 8 0x261272382451ab34b57b69b
def s18_31_6 : List Triple := Classify.Keys.row 8 0x261272382451ab34b56b79b
def s18_31_7 : List Triple := Classify.Keys.row 8 0x2612723824519b3ab47b56b
def s18_31_8 : List Triple := Classify.Keys.row 8 0x2612723824519b3ab46b57b
def s18_31_9 : List Triple := Classify.Keys.row 8 0x2612723824519b37b4ab56b
def s18_31_10 : List Triple := Classify.Keys.row 8 0x2612723824519b36b4ab57b
def s18_31_11 : List Triple := Classify.Keys.row 8 0x2612723824519b35b4ab67b
def s18_31_12 : List Triple := Classify.Keys.row 8 0x2612723824519b35b46b7ab
def s18_31_13 : List Triple := Classify.Keys.row 8 0x2612723824519b34b56b7ab
def s18_31_14 : List Triple := Classify.Keys.row 8 0x2612723824516b3ab47b59b
def s18_31_15 : List Triple := Classify.Keys.row 8 0x2612723824516b37b4ab59b
def s18_31_16 : List Triple := Classify.Keys.row 8 0x2612723824516b35b47b9ab
def s18_31_17 : List Triple := Classify.Keys.row 8 0x2612723824516b34b57b9ab
def s18_31_18 : List Triple := Classify.Keys.row 8 0x2612723824515b3ab47b69b
def s18_31_19 : List Triple := Classify.Keys.row 8 0x2612723824515b36b47b9ab
def s18_31_20 : List Triple := Classify.Keys.row 8 0x2612723824515b34b67b9ab
def s18_31_21 : List Triple := Classify.Keys.row 8 0x2612723824514b3ab59b67b
def s18_31_22 : List Triple := Classify.Keys.row 8 0x2612723824514b3ab57b69b
def s18_31_23 : List Triple := Classify.Keys.row 8 0x2612723824514b36b57b9ab
def s18_31_24 : List Triple := Classify.Keys.row 8 0x2612723824514b35b67b9ab
def s18_31_25 : List Triple := Classify.Keys.row 8 0x2612723824513b4ab59b67b
def s18_31_26 : List Triple := Classify.Keys.row 8 0x2612723425809a19b579689
def s18_31_27 : List Triple := Classify.Keys.row 8 0x2612723425809a19b569789
def s18_31_28 : List Triple := Classify.Keys.row 8 0x2612723425809a16959b789
def s18_31_29 : List Triple := Classify.Keys.row 8 0x2612723425809a15969b789
def s18_31_30 : List Triple := Classify.Keys.row 8 0x2612723425809a15968979b
def s18_31_31 : List Triple := Classify.Keys.row 8 0x2612723425805919b68979a
def s18_31_32 : List Triple := Classify.Keys.row 8 0x2612723425805919a69b789
def s18_31_33 : List Triple := Classify.Keys.row 8 0x261272342580591697899ab
def s18_31_34 : List Triple := Classify.Keys.row 8 0x261272342580195697899ab
def s18_31_35 : List Triple := Classify.Keys.row 8 0x261252382471ab37b46b59b
def s18_31_36 : List Triple := Classify.Keys.row 8 0x261252382471ab37b45b69b
def s18_31_37 : List Triple := Classify.Keys.row 8 0x261252382471ab36b45b79b
def s18_31_38 : List Triple := Classify.Keys.row 8 0x261252382471ab35b46b79b
def s18_31_39 : List Triple := Classify.Keys.row 8 0x261252382471ab34b59b67b
def s18_31_40 : List Triple := Classify.Keys.row 8 0x261252382471ab34b57b69b
def s18_31_41 : List Triple := Classify.Keys.row 8 0x261252382471ab34b56b79b
def s18_31_42 : List Triple := Classify.Keys.row 8 0x2612523824719b3ab46b57b
def s18_31_43 : List Triple := Classify.Keys.row 8 0x2612523824719b3ab45b67b
def s18_31_44 : List Triple := Classify.Keys.row 8 0x2612523824719b37b4ab56b
def s18_31_45 : List Triple := Classify.Keys.row 8 0x2612523824719b36b4ab57b
def s18_31_46 : List Triple := Classify.Keys.row 8 0x2612523824719b36b45b7ab
def s18_31_47 : List Triple := Classify.Keys.row 8 0x2612523824719b35b4ab67b
def s18_31_48 : List Triple := Classify.Keys.row 8 0x2612523824719b35b46b7ab
def s18_31_49 : List Triple := Classify.Keys.row 8 0x2612523824719b34b56b7ab
def s18_31_50 : List Triple := Classify.Keys.row 8 0x2612523824717b3ab46b59b
def s18_31_51 : List Triple := Classify.Keys.row 8 0x2612523824717b3ab45b69b
def s18_31_52 : List Triple := Classify.Keys.row 8 0x2612523824717b36b4ab59b
def s18_31_53 : List Triple := Classify.Keys.row 8 0x2612523824717b36b45b9ab
def s18_31_54 : List Triple := Classify.Keys.row 8 0x2612523824717b35b46b9ab
def s18_31_55 : List Triple := Classify.Keys.row 8 0x2612523824717b34b56b9ab
def s18_31_56 : List Triple := Classify.Keys.row 8 0x2612523824716b37b4ab59b
def s18_31_57 : List Triple := Classify.Keys.row 8 0x2612523824716b37b45b9ab
def s18_31_58 : List Triple := Classify.Keys.row 8 0x2612523824716b34b57b9ab
def s18_31_59 : List Triple := Classify.Keys.row 8 0x2612523824714b3ab59b67b
def s18_31_60 : List Triple := Classify.Keys.row 8 0x2612523824714b3ab57b69b
def s18_31_61 : List Triple := Classify.Keys.row 8 0x2612523824714b36b57b9ab
def s18_31_62 : List Triple := Classify.Keys.row 8 0x2612523824714b35b67b9ab
def s18_31_63 : List Triple := Classify.Keys.row 8 0x2612523824713b4ab59b67b
def s18_31_64 : List Triple := Classify.Keys.row 8 0x2612523824713b45b67b9ab
def s18_31_65 : List Triple := Classify.Keys.row 7 0x2612523427801903a045
def s18_31_66 : List Triple := Classify.Keys.row 7 0x2612523427801403a059
def s18_31_67 : List Triple := Classify.Keys.row 7 0x2612523427801403509a
def s18_31_68 : List Triple := Classify.Keys.row 8 0x261242382571ab37b46b59b
def s18_31_69 : List Triple := Classify.Keys.row 8 0x261242382571ab37b45b69b
def s18_31_70 : List Triple := Classify.Keys.row 8 0x261242382571ab36b47b59b
def s18_31_71 : List Triple := Classify.Keys.row 8 0x261242382571ab36b45b79b
def s18_31_72 : List Triple := Classify.Keys.row 8 0x261242382571ab35b47b69b
def s18_31_73 : List Triple := Classify.Keys.row 8 0x261242382571ab35b46b79b
def s18_31_74 : List Triple := Classify.Keys.row 8 0x261242382571ab34b59b67b
def s18_31_75 : List Triple := Classify.Keys.row 8 0x261242382571ab34b56b79b
def s18_31_76 : List Triple := Classify.Keys.row 8 0x2612423825719b3ab47b56b
def s18_31_77 : List Triple := Classify.Keys.row 8 0x2612423825719b3ab45b67b
def s18_31_78 : List Triple := Classify.Keys.row 8 0x2612423825719b37b4ab56b
def s18_31_79 : List Triple := Classify.Keys.row 8 0x2612423825719b36b45b7ab
def s18_31_80 : List Triple := Classify.Keys.row 8 0x2612423825719b35b4ab67b
def s18_31_81 : List Triple := Classify.Keys.row 8 0x2612423825719b35b46b7ab
def s18_31_82 : List Triple := Classify.Keys.row 8 0x2612423825719b34b56b7ab
def s18_31_83 : List Triple := Classify.Keys.row 8 0x2612423825717b3ab46b59b
def s18_31_84 : List Triple := Classify.Keys.row 8 0x2612423825717b3ab45b69b
def s18_31_85 : List Triple := Classify.Keys.row 8 0x2612423825717b36b4ab59b
def s18_31_86 : List Triple := Classify.Keys.row 8 0x2612423825717b36b45b9ab
def s18_31_87 : List Triple := Classify.Keys.row 8 0x2612423825717b35b46b9ab
def s18_31_88 : List Triple := Classify.Keys.row 8 0x2612423825717b34b56b9ab
def s18_31_89 : List Triple := Classify.Keys.row 8 0x2612423825716b3ab47b59b
def s18_31_90 : List Triple := Classify.Keys.row 8 0x2612423825716b37b4ab59b
def s18_31_91 : List Triple := Classify.Keys.row 8 0x2612423825716b37b45b9ab
def s18_31_92 : List Triple := Classify.Keys.row 8 0x2612423825716b35b47b9ab
def s18_31_93 : List Triple := Classify.Keys.row 8 0x2612423825715b3ab47b69b
def s18_31_94 : List Triple := Classify.Keys.row 8 0x2612423825715b36b47b9ab
def s18_31_95 : List Triple := Classify.Keys.row 8 0x2612423825715b34b67b9ab
def s18_31_96 : List Triple := Classify.Keys.row 8 0x2612423825713b4ab59b67b
def s18_31_97 : List Triple := Classify.Keys.row 8 0x2612423825713b45b67b9ab
def s18_31_98 : List Triple := Classify.Keys.row 8 0x2612423725809a19b579689
def s18_31_99 : List Triple := Classify.Keys.row 8 0x2612423725809a19b569789
def s18_31_100 : List Triple := Classify.Keys.row 8 0x2612423725809a17959b689
def s18_31_101 : List Triple := Classify.Keys.row 8 0x2612423725809a16959b789
def s18_31_102 : List Triple := Classify.Keys.row 8 0x2612423725809a15969b789
def s18_31_103 : List Triple := Classify.Keys.row 8 0x2612423725809a15968979b
def s18_31_104 : List Triple := Classify.Keys.row 8 0x2612423725805919b68979a
def s18_31_105 : List Triple := Classify.Keys.row 8 0x2612423725805919a69b789
def s18_31_106 : List Triple := Classify.Keys.row 8 0x261242372580591796899ab
def s18_31_107 : List Triple := Classify.Keys.row 8 0x261242372580591697899ab
def s18_31_108 : List Triple := Classify.Keys.row 8 0x261242372580195697899ab
def s18_31_109 : List Triple := Classify.Keys.row 4 0x26124235278
def s18_31_110 : List Triple := Classify.Keys.row 8 0x122362452781ab37b46b59b
def s18_31_111 : List Triple := Classify.Keys.row 8 0x122362452781ab35b46b79b
def s18_31_112 : List Triple := Classify.Keys.row 8 0x122362452781ab34b59b67b
def s18_31_113 : List Triple := Classify.Keys.row 8 0x122362452781ab34b56b79b
def s18_31_114 : List Triple := Classify.Keys.row 8 0x1223624527817b3ab46b59b
def s18_31_115 : List Triple := Classify.Keys.row 8 0x1223624527817b35b46b9ab
def s18_31_116 : List Triple := Classify.Keys.row 8 0x1223624527817b34b56b9ab
def s18_31_117 : List Triple := Classify.Keys.row 8 0x1223624527816b3ab47b59b
def s18_31_118 : List Triple := Classify.Keys.row 8 0x1223624527816b37b4ab59b
def s18_31_119 : List Triple := Classify.Keys.row 8 0x1223624527816b35b47b9ab
def s18_31_120 : List Triple := Classify.Keys.row 8 0x1223624527816b34b57b9ab
def s18_31_121 : List Triple := Classify.Keys.row 8 0x122342562781ab37b46b59b
def s18_31_122 : List Triple := Classify.Keys.row 8 0x122342562781ab36b45b79b
def s18_31_123 : List Triple := Classify.Keys.row 8 0x1223425627817b3ab46b59b
def s18_31_124 : List Triple := Classify.Keys.row 8 0x1223425627817b36b45b9ab
def s18_31_125 : List Triple := Classify.Keys.row 8 0x1223425627816b3ab47b59b
def s18_31_126 : List Triple := Classify.Keys.row 8 0x1223425627816b37b45b9ab
def s18_31_127 : List Triple := Classify.Keys.row 4 0x26127238245
def s18_31_128 : List Triple := Classify.Keys.row 4 0x26127234258
def s18_31_129 : List Triple := Classify.Keys.row 4 0x26125238247
def s18_31_130 : List Triple := Classify.Keys.row 4 0x26125234278
def s18_31_131 : List Triple := Classify.Keys.row 4 0x26124238257
def s18_31_132 : List Triple := Classify.Keys.row 4 0x26124237258
def s18_31_133 : List Triple := Classify.Keys.row 4 0x12236245278
def s18_31_134 : List Triple := Classify.Keys.row 4 0x12234256278
def s18_31_135 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_31_0 : List (List Triple) := [s18_31_0,s18_31_1,s18_31_2,s18_31_3,s18_31_4,s18_31_5,s18_31_6,s18_31_7,s18_31_8,s18_31_9,s18_31_10,s18_31_11,s18_31_12,s18_31_13,s18_31_14,s18_31_15,s18_31_16,s18_31_17,s18_31_18,s18_31_19,s18_31_20,s18_31_21,s18_31_22,s18_31_23,s18_31_24,s18_31_25]
private def maps18_31_0 : List Nat := [941232061693482095433269934686232,941232061693482095433269934686219,941232061693482095433269934686228,941232061693482095433269934686212,941232061693482095433269934686229,941232061693482095433269934686233,946151871999683390547705184124952,941232061693482095433269934686216,941232061693482095433269934686231,941232061693482095433269934686218,941232061693482095433269934686225,941232061693482095433269934686213,941232061693482095433269934686230,946151871999683390547705184124949,946151871999683390547705184124948,941232061693482095433269934686215,941232061693482095433269934686227,941232061693482095433269934686209,941232061693482095433269934686224,941232061693482095433269934686222,941232061693482095433269934686210,941232061693482095433269934686226,946151871999683390547705184124945,941232061693482095433269934686217,946151871999683390547705184124944,941232061693482095433269934686208,941232061693482095433269934686223,946151871999683390547705184124942,941232061693482095433269934686221,941232061693482095433269934686220,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,941232061693482095433269934686214,946151871999683390547705184124933,946151871999683390547705184124932,941232061693482095433269934686211,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_31_1 : List (List Triple) := [s18_31_26,s18_31_27,s18_31_28,s18_31_29,s18_31_30,s18_31_31,s18_31_32,s18_31_33,s18_31_34]
private def maps18_31_1 : List Nat := [945985915216007598497259019173896,945985915499349587469438738628609,945985915499349587469438738628615,945985915499349587469438738628610,945985915499349587469438738628611,945985915499349587469438738628614,946151871716341401575525464670215,945985915499349587469438738628608,945985915499349587469438738628613,946151871716341401575525464670214,945985915499349587469438738628612,946151871716341401575525464670213,946151871716341401575525464670212,946151871716341401575525464670211,946151871716341401575525464670210,946151871716341401575525464670209,946151871716341401575525464670208]
def kids18_31_2 : List (List Triple) := [s18_31_35,s18_31_36,s18_31_37,s18_31_38,s18_31_39,s18_31_40,s18_31_41,s18_31_42,s18_31_43,s18_31_44,s18_31_45,s18_31_46,s18_31_47,s18_31_48,s18_31_49,s18_31_50,s18_31_51,s18_31_52,s18_31_53,s18_31_54,s18_31_55,s18_31_56,s18_31_57,s18_31_58,s18_31_59,s18_31_60,s18_31_61,s18_31_62,s18_31_63,s18_31_64]
private def maps18_31_2 : List Nat := [941232061693482095433269934686237,941232061693482095433269934686216,941232061693482095433269934686235,941232061693482095433269934686220,941232061693482095433269934686212,941232061693482095433269934686232,941232061693482095433269934686236,946151871999683390547705184124955,941232061693482095433269934686215,941232061693482095433269934686234,941232061693482095433269934686218,941232061693482095433269934686231,941232061693482095433269934686213,941232061693482095433269934686233,946151871999683390547705184124952,946151871999683390547705184124951,941232061693482095433269934686217,941232061693482095433269934686208,941232061693482095433269934686230,941232061693482095433269934686229,941232061693482095433269934686209,941232061693482095433269934686228,941232061693482095433269934686227,941232061693482095433269934686223,941232061693482095433269934686226,941232061693482095433269934686225,941232061693482095433269934686224,946151871999683390547705184124943,941232061693482095433269934686222,941232061693482095433269934686221,946151871999683390547705184124940,941232061693482095433269934686219,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,941232061693482095433269934686214,946151871999683390547705184124933,946151871999683390547705184124932,941232061693482095433269934686211,941232061693482095433269934686210,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_31_3 : List (List Triple) := [s18_31_65,s18_31_66,s18_31_67]
private def maps18_31_3 : List Nat := [946151871716341401575525464670210,946151871716341401575525464670209,946151871999683390547705184124930,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_31_4 : List (List Triple) := [s18_31_68,s18_31_69,s18_31_70,s18_31_71,s18_31_72,s18_31_73,s18_31_74,s18_31_75,s18_31_76,s18_31_77,s18_31_78,s18_31_79,s18_31_80,s18_31_81,s18_31_82,s18_31_83,s18_31_84,s18_31_85,s18_31_86,s18_31_87,s18_31_88,s18_31_89,s18_31_90,s18_31_91,s18_31_92,s18_31_93,s18_31_94,s18_31_95,s18_31_96,s18_31_97]
private def maps18_31_4 : List Nat := [941232061693482095433269934686237,941232061693482095433269934686217,941232061693482095433269934686220,941232061693482095433269934686235,941232061693482095433269934686214,941232061693482095433269934686236,946151871999683390547705184124955,941232061693482095433269934686216,941232061693482095433269934686234,941232061693482095433269934686210,941232061693482095433269934686232,941232061693482095433269934686229,941232061693482095433269934686212,941232061693482095433269934686233,941232061693482095433269934686218,946151871999683390547705184124952,941232061693482095433269934686208,941232061693482095433269934686231,941232061693482095433269934686230,941232061693482095433269934686209,946151871999683390547705184124949,941232061693482095433269934686228,941232061693482095433269934686227,941232061693482095433269934686223,941232061693482095433269934686226,941232061693482095433269934686225,941232061693482095433269934686224,946151871999683390547705184124943,941232061693482095433269934686222,941232061693482095433269934686221,946151871999683390547705184124940,941232061693482095433269934686219,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,941232061693482095433269934686215,946151871999683390547705184124934,941232061693482095433269934686213,946151871999683390547705184124932,941232061693482095433269934686211,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_31_5 : List (List Triple) := [s18_31_98,s18_31_99,s18_31_100,s18_31_101,s18_31_102,s18_31_103,s18_31_104,s18_31_105,s18_31_106,s18_31_107,s18_31_108]
private def maps18_31_5 : List Nat := [945985915216007598497259019173898,945985915216007598497259019173889,945985915216007598497259019173897,945985915216007598497259019173891,945985915216007598497259019173892,945985915216007598497259019173895,946151871999683390547705184124937,945985915216007598497259019173888,945985915216007598497259019173896,945985915216007598497259019173890,945985915216007598497259019173894,946151871999683390547705184124935,945985915216007598497259019173893,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_31_6 : List (List Triple) := [s18_31_110,s18_31_111,s18_31_112,s18_31_113,s18_31_114,s18_31_115,s18_31_116,s18_31_117,s18_31_118,s18_31_119,s18_31_120]
private def maps18_31_6 : List Nat := [941397945658266721633528199774217,945985988034898764347446919036928,941397945658266721633528199774218,941232061693482095433269934686210,941397945658266721633528199774215,941397945658266721633528199774216,941398018477157887483716099637257,945985915216007598497259019173888,941398018477157887483716099637258,941232134512373261283457834549250,941398018477157887483716099637256,941398018477157887483716099637255,946151799180792224697517284261898,945985915216007598497259019173890,946151799180792224697517284261897,946151799180792224697517284261895,941232134512373261283457834549248,946151799180792224697517284261896,945985915216007598497259019173898,945985988034898764347446919036930,941232134512373261283457834549257,941232061693482095433269934686208,941232061693482095433269934686216,941232134512373261283457834549255,941232061693482095433269934686214,941232061693482095433269934686213,946151799180792224697517284261892,941232134512373261283457834549252,941398018477157887483716099637251,941398018477157887483716099637249,941397945658266721633528199774208,941397945658266721633528199774210,941398018477157887483716099637248,941398018477157887483716099637250,941232061693482095433269934686211,946151799180792224697517284261890,946151871999683390547705184124930,941232061693482095433269934686209,946151799180792224697517284261888,946151871999683390547705184124928]
def kids18_31_7 : List (List Triple) := [s18_31_121,s18_31_122,s18_31_123,s18_31_124,s18_31_125,s18_31_126]
private def maps18_31_7 : List Nat := [941397945658266721633528199774213,945985915499349587469438738628608,941398018193815898511279688777733,945985988034898764347446919036928,941397945658266721633528199774212,941398018193815898511279688777732,941397945941608710605964610633733,945985915216007598497259019173888,941398018477157887483716099637253,945985987751556775375267199582208,941397945941608710605964610633732,941398018477157887483716099637252,946151799180792224697517284261893,941232134229031272311021423689728,946151799464134213669697003716613,946151799180792224697517284261892,941232134512373261283457834549248,946151799464134213669697003716612,946151871716341401575525464670213,941232061693482095433269934686208,941232061693482095433269934686213,946151871716341401575525464670212,941232061976824084405706345545728,941232134512373261283457834549252,946151799464134213669697003716611,946151799180792224697517284261890,941232061693482095433269934686211,946151871716341401575525464670210,946151799464134213669697003716610,941232134512373261283457834549250,941398018193815898511279688777729,941397945658266721633528199774208,941398018477157887483716099637249,941398018193815898511279688777728,941397945941608710605964610633728,941398018477157887483716099637248,946151799464134213669697003716609,946151799180792224697517284261888,941232061693482095433269934686209,946151871716341401575525464670208,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_31_8 : List (List Triple) := [s18_31_127,s18_31_128,s18_31_129,s18_31_130,s18_31_131,s18_31_132,s18_31_109,s18_31_133,s18_31_134]
private def maps18_31_8 : List Nat := [941232061693482095433269934686216,945985988034898764347446919036931,945985915499349587469438738628611,946151799464134213669697003716615,945985988034898764347446919036934,941232134512373261283457834549254,941232061693482095433269934686215,945985915499349587469438738628614,941232061976824084405706345545734,945985987751556775375267199582214,945985915216007598497259019173894,941232134512373261283457834549251,941232134229031272311021423689734,941232061693482095433269934686214,941232134229031272311021423689731,941398018193815898511279688777731,941397945658266721633528199774210,941398018193815898511279688777730,941397945658266721633528199774214,941397945658266721633528199774212,941397945658266721633528199774213,941398018193815898511279688777734,941398018193815898511279688777732,941398018193815898511279688777733,941397945658266721633528199774208,941398018193815898511279688777728,941398018193815898511279688777729,941398018477157887483716099637251,941397945941608710605964610633730,941398018477157887483716099637250,941397945941608710605964610633734,941397945941608710605964610633732,941397945941608710605964610633733,941398018477157887483716099637254,941398018477157887483716099637252,941398018477157887483716099637253,941397945941608710605964610633728,941398018477157887483716099637248,941398018477157887483716099637249,946151799180792224697517284261894,946151799180792224697517284261893,946151799180792224697517284261892,946151799464134213669697003716614,946151799464134213669697003716613,946151799464134213669697003716612,946151799464134213669697003716611,946151799180792224697517284261890,946151799464134213669697003716610,946151799464134213669697003716609,946151799180792224697517284261888,946151799464134213669697003716608,946151871716341401575525464670214,946151871716341401575525464670213,946151871716341401575525464670212,946151871999683390547705184124934,945985915216007598497259019173893,941232061693482095433269934686212,946151871716341401575525464670211,946151871716341401575525464670210,941232061693482095433269934686210,945985915216007598497259019173889,946151871716341401575525464670208,941232061693482095433269934686208]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_0LL : allSteps graph18_31.1 kids18_31_0 (List.take 10 (List.take 21 (starPaths graph18_31.1 s18_31_127 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_31_0)) = true := by decide +kernel
  private theorem pass18_31_0LR : allSteps graph18_31.1 kids18_31_0 (List.drop 10 (List.take 21 (starPaths graph18_31.1 s18_31_127 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_31_0)) = true := by decide +kernel
  private theorem pass18_31_0L : allSteps graph18_31.1 kids18_31_0 (List.take 21 (starPaths graph18_31.1 s18_31_127 0xa9876543210b 8)) (List.take 21 maps18_31_0) = true := divide 10 pass18_31_0LL pass18_31_0LR
  private theorem pass18_31_0RL : allSteps graph18_31.1 kids18_31_0 (List.take 10 (List.drop 21 (starPaths graph18_31.1 s18_31_127 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_31_0)) = true := by decide +kernel
  private theorem pass18_31_0RR : allSteps graph18_31.1 kids18_31_0 (List.drop 10 (List.drop 21 (starPaths graph18_31.1 s18_31_127 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_31_0)) = true := by decide +kernel
  private theorem pass18_31_0R : allSteps graph18_31.1 kids18_31_0 (List.drop 21 (starPaths graph18_31.1 s18_31_127 0xa9876543210b 8)) (List.drop 21 maps18_31_0) = true := divide 10 pass18_31_0RL pass18_31_0RR
  private theorem pass18_31_0 : allSteps graph18_31.1 kids18_31_0 (starPaths graph18_31.1 s18_31_127 0xa9876543210b 8) maps18_31_0 = true := divide 21 pass18_31_0L pass18_31_0R
  theorem branch18_31_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_31_0, Remainder graph18_31.1 B m keys) :
      Remainder graph18_31.1 s18_31_127 m keys :=
    reduce 0xa9876543210b 8 maps18_31_0 pass18_31_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_1L : allSteps graph18_31.1 kids18_31_1 (List.take 8 (starPaths graph18_31.1 s18_31_128 0xba8765432109 8)) (List.take 8 maps18_31_1) = true := by decide +kernel
  private theorem pass18_31_1R : allSteps graph18_31.1 kids18_31_1 (List.drop 8 (starPaths graph18_31.1 s18_31_128 0xba8765432109 8)) (List.drop 8 maps18_31_1) = true := by decide +kernel
  private theorem pass18_31_1 : allSteps graph18_31.1 kids18_31_1 (starPaths graph18_31.1 s18_31_128 0xba8765432109 8) maps18_31_1 = true := divide 8 pass18_31_1L pass18_31_1R
  theorem branch18_31_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_31_1, Remainder graph18_31.1 B m keys) :
      Remainder graph18_31.1 s18_31_128 m keys :=
    reduce 0xba8765432109 8 maps18_31_1 pass18_31_1 h
  private theorem pass18_31_2LL : allSteps graph18_31.1 kids18_31_2 (List.take 10 (List.take 21 (starPaths graph18_31.1 s18_31_129 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_31_2)) = true := by decide +kernel
  private theorem pass18_31_2LR : allSteps graph18_31.1 kids18_31_2 (List.drop 10 (List.take 21 (starPaths graph18_31.1 s18_31_129 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_31_2)) = true := by decide +kernel
  private theorem pass18_31_2L : allSteps graph18_31.1 kids18_31_2 (List.take 21 (starPaths graph18_31.1 s18_31_129 0xa9876543210b 8)) (List.take 21 maps18_31_2) = true := divide 10 pass18_31_2LL pass18_31_2LR
  private theorem pass18_31_2RL : allSteps graph18_31.1 kids18_31_2 (List.take 11 (List.drop 21 (starPaths graph18_31.1 s18_31_129 0xa9876543210b 8))) (List.take 11 (List.drop 21 maps18_31_2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_2RR : allSteps graph18_31.1 kids18_31_2 (List.drop 11 (List.drop 21 (starPaths graph18_31.1 s18_31_129 0xa9876543210b 8))) (List.drop 11 (List.drop 21 maps18_31_2)) = true := by decide +kernel
  private theorem pass18_31_2R : allSteps graph18_31.1 kids18_31_2 (List.drop 21 (starPaths graph18_31.1 s18_31_129 0xa9876543210b 8)) (List.drop 21 maps18_31_2) = true := divide 11 pass18_31_2RL pass18_31_2RR
  private theorem pass18_31_2 : allSteps graph18_31.1 kids18_31_2 (starPaths graph18_31.1 s18_31_129 0xa9876543210b 8) maps18_31_2 = true := divide 21 pass18_31_2L pass18_31_2R
  theorem branch18_31_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_31_2, Remainder graph18_31.1 B m keys) :
      Remainder graph18_31.1 s18_31_129 m keys :=
    reduce 0xa9876543210b 8 maps18_31_2 pass18_31_2 h
  private theorem pass18_31_3 : allSteps graph18_31.1 kids18_31_3 (starPaths graph18_31.1 s18_31_130 0xba9876543210 8) maps18_31_3 = true := by decide +kernel
  theorem branch18_31_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_31_3, Remainder graph18_31.1 B m keys) :
      Remainder graph18_31.1 s18_31_130 m keys :=
    reduce 0xba9876543210 8 maps18_31_3 pass18_31_3 h
  private theorem pass18_31_4LL : allSteps graph18_31.1 kids18_31_4 (List.take 10 (List.take 21 (starPaths graph18_31.1 s18_31_131 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_31_4)) = true := by decide +kernel
  private theorem pass18_31_4LR : allSteps graph18_31.1 kids18_31_4 (List.drop 10 (List.take 21 (starPaths graph18_31.1 s18_31_131 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_31_4)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_4L : allSteps graph18_31.1 kids18_31_4 (List.take 21 (starPaths graph18_31.1 s18_31_131 0xa9876543210b 8)) (List.take 21 maps18_31_4) = true := divide 10 pass18_31_4LL pass18_31_4LR
  private theorem pass18_31_4RL : allSteps graph18_31.1 kids18_31_4 (List.take 11 (List.drop 21 (starPaths graph18_31.1 s18_31_131 0xa9876543210b 8))) (List.take 11 (List.drop 21 maps18_31_4)) = true := by decide +kernel
  private theorem pass18_31_4RR : allSteps graph18_31.1 kids18_31_4 (List.drop 11 (List.drop 21 (starPaths graph18_31.1 s18_31_131 0xa9876543210b 8))) (List.drop 11 (List.drop 21 maps18_31_4)) = true := by decide +kernel
  private theorem pass18_31_4R : allSteps graph18_31.1 kids18_31_4 (List.drop 21 (starPaths graph18_31.1 s18_31_131 0xa9876543210b 8)) (List.drop 21 maps18_31_4) = true := divide 11 pass18_31_4RL pass18_31_4RR
  private theorem pass18_31_4 : allSteps graph18_31.1 kids18_31_4 (starPaths graph18_31.1 s18_31_131 0xa9876543210b 8) maps18_31_4 = true := divide 21 pass18_31_4L pass18_31_4R
  theorem branch18_31_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_31_4, Remainder graph18_31.1 B m keys) :
      Remainder graph18_31.1 s18_31_131 m keys :=
    reduce 0xa9876543210b 8 maps18_31_4 pass18_31_4 h
  private theorem pass18_31_5L : allSteps graph18_31.1 kids18_31_5 (List.take 10 (starPaths graph18_31.1 s18_31_132 0xba8765432109 8)) (List.take 10 maps18_31_5) = true := by decide +kernel
  private theorem pass18_31_5R : allSteps graph18_31.1 kids18_31_5 (List.drop 10 (starPaths graph18_31.1 s18_31_132 0xba8765432109 8)) (List.drop 10 maps18_31_5) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_5 : allSteps graph18_31.1 kids18_31_5 (starPaths graph18_31.1 s18_31_132 0xba8765432109 8) maps18_31_5 = true := divide 10 pass18_31_5L pass18_31_5R
  theorem branch18_31_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_31_5, Remainder graph18_31.1 B m keys) :
      Remainder graph18_31.1 s18_31_132 m keys :=
    reduce 0xba8765432109 8 maps18_31_5 pass18_31_5 h
  private theorem pass18_31_6LL : allSteps graph18_31.1 kids18_31_6 (List.take 10 (List.take 20 (starPaths graph18_31.1 s18_31_133 0xa9876543210b 8))) (List.take 10 (List.take 20 maps18_31_6)) = true := by decide +kernel
  private theorem pass18_31_6LR : allSteps graph18_31.1 kids18_31_6 (List.drop 10 (List.take 20 (starPaths graph18_31.1 s18_31_133 0xa9876543210b 8))) (List.drop 10 (List.take 20 maps18_31_6)) = true := by decide +kernel
  private theorem pass18_31_6L : allSteps graph18_31.1 kids18_31_6 (List.take 20 (starPaths graph18_31.1 s18_31_133 0xa9876543210b 8)) (List.take 20 maps18_31_6) = true := divide 10 pass18_31_6LL pass18_31_6LR
  private theorem pass18_31_6RL : allSteps graph18_31.1 kids18_31_6 (List.take 10 (List.drop 20 (starPaths graph18_31.1 s18_31_133 0xa9876543210b 8))) (List.take 10 (List.drop 20 maps18_31_6)) = true := by decide +kernel
  private theorem pass18_31_6RR : allSteps graph18_31.1 kids18_31_6 (List.drop 10 (List.drop 20 (starPaths graph18_31.1 s18_31_133 0xa9876543210b 8))) (List.drop 10 (List.drop 20 maps18_31_6)) = true := by decide +kernel
  private theorem pass18_31_6R : allSteps graph18_31.1 kids18_31_6 (List.drop 20 (starPaths graph18_31.1 s18_31_133 0xa9876543210b 8)) (List.drop 20 maps18_31_6) = true := divide 10 pass18_31_6RL pass18_31_6RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_6 : allSteps graph18_31.1 kids18_31_6 (starPaths graph18_31.1 s18_31_133 0xa9876543210b 8) maps18_31_6 = true := divide 20 pass18_31_6L pass18_31_6R
  theorem branch18_31_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_31_6, Remainder graph18_31.1 B m keys) :
      Remainder graph18_31.1 s18_31_133 m keys :=
    reduce 0xa9876543210b 8 maps18_31_6 pass18_31_6 h
  private theorem pass18_31_7LL : allSteps graph18_31.1 kids18_31_7 (List.take 10 (List.take 21 (starPaths graph18_31.1 s18_31_134 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_31_7)) = true := by decide +kernel
  private theorem pass18_31_7LR : allSteps graph18_31.1 kids18_31_7 (List.drop 10 (List.take 21 (starPaths graph18_31.1 s18_31_134 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_31_7)) = true := by decide +kernel
  private theorem pass18_31_7L : allSteps graph18_31.1 kids18_31_7 (List.take 21 (starPaths graph18_31.1 s18_31_134 0xa9876543210b 8)) (List.take 21 maps18_31_7) = true := divide 10 pass18_31_7LL pass18_31_7LR
  private theorem pass18_31_7RL : allSteps graph18_31.1 kids18_31_7 (List.take 10 (List.drop 21 (starPaths graph18_31.1 s18_31_134 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_31_7)) = true := by decide +kernel
  private theorem pass18_31_7RR : allSteps graph18_31.1 kids18_31_7 (List.drop 10 (List.drop 21 (starPaths graph18_31.1 s18_31_134 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_31_7)) = true := by decide +kernel
  private theorem pass18_31_7R : allSteps graph18_31.1 kids18_31_7 (List.drop 21 (starPaths graph18_31.1 s18_31_134 0xa9876543210b 8)) (List.drop 21 maps18_31_7) = true := divide 10 pass18_31_7RL pass18_31_7RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_7 : allSteps graph18_31.1 kids18_31_7 (starPaths graph18_31.1 s18_31_134 0xa9876543210b 8) maps18_31_7 = true := divide 21 pass18_31_7L pass18_31_7R
  theorem branch18_31_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_31_7, Remainder graph18_31.1 B m keys) :
      Remainder graph18_31.1 s18_31_134 m keys :=
    reduce 0xa9876543210b 8 maps18_31_7 pass18_31_7 h
  private theorem pass18_31_8LL : allSteps graph18_31.1 kids18_31_8 (List.take 15 (List.take 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8))) (List.take 15 (List.take 31 maps18_31_8)) = true := by decide +kernel
  private theorem pass18_31_8LRL : allSteps graph18_31.1 kids18_31_8 (List.take 8 (List.drop 15 (List.take 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8)))) (List.take 8 (List.drop 15 (List.take 31 maps18_31_8))) = true := by decide +kernel
  private theorem pass18_31_8LRR : allSteps graph18_31.1 kids18_31_8 (List.drop 8 (List.drop 15 (List.take 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8)))) (List.drop 8 (List.drop 15 (List.take 31 maps18_31_8))) = true := by decide +kernel
  private theorem pass18_31_8LR : allSteps graph18_31.1 kids18_31_8 (List.drop 15 (List.take 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8))) (List.drop 15 (List.take 31 maps18_31_8)) = true := divide 8 pass18_31_8LRL pass18_31_8LRR
  private theorem pass18_31_8L : allSteps graph18_31.1 kids18_31_8 (List.take 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8)) (List.take 31 maps18_31_8) = true := divide 15 pass18_31_8LL pass18_31_8LR
  private theorem pass18_31_8RLL : allSteps graph18_31.1 kids18_31_8 (List.take 8 (List.take 16 (List.drop 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8)))) (List.take 8 (List.take 16 (List.drop 31 maps18_31_8))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_8RLR : allSteps graph18_31.1 kids18_31_8 (List.drop 8 (List.take 16 (List.drop 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8)))) (List.drop 8 (List.take 16 (List.drop 31 maps18_31_8))) = true := by decide +kernel
  private theorem pass18_31_8RL : allSteps graph18_31.1 kids18_31_8 (List.take 16 (List.drop 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8))) (List.take 16 (List.drop 31 maps18_31_8)) = true := divide 8 pass18_31_8RLL pass18_31_8RLR
  private theorem pass18_31_8RRL : allSteps graph18_31.1 kids18_31_8 (List.take 8 (List.drop 16 (List.drop 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8)))) (List.take 8 (List.drop 16 (List.drop 31 maps18_31_8))) = true := by decide +kernel
  private theorem pass18_31_8RRR : allSteps graph18_31.1 kids18_31_8 (List.drop 8 (List.drop 16 (List.drop 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8)))) (List.drop 8 (List.drop 16 (List.drop 31 maps18_31_8))) = true := by decide +kernel
  private theorem pass18_31_8RR : allSteps graph18_31.1 kids18_31_8 (List.drop 16 (List.drop 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8))) (List.drop 16 (List.drop 31 maps18_31_8)) = true := divide 8 pass18_31_8RRL pass18_31_8RRR
  private theorem pass18_31_8R : allSteps graph18_31.1 kids18_31_8 (List.drop 31 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8)) (List.drop 31 maps18_31_8) = true := divide 16 pass18_31_8RL pass18_31_8RR
  private theorem pass18_31_8 : allSteps graph18_31.1 kids18_31_8 (starPaths graph18_31.1 s18_31_135 0xba9876543102 8) maps18_31_8 = true := divide 31 pass18_31_8L pass18_31_8R
  theorem branch18_31_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_31_8, Remainder graph18_31.1 B m keys) :
      Remainder graph18_31.1 s18_31_135 m keys :=
    reduce 0xba9876543102 8 maps18_31_8 pass18_31_8 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_31 : List Nat := [0x9ab78a68957945b36b35834726724817b14613a12505604a023019,0x9ab78a68957945b37b35834626724816b14713a12505604a023019,0x9ab78a68957947b36735b34825824616b14513a12705604a023019,0x9ab78a67958945b36b35734826824717b14613a12505604a023019,0x9ab78a68957946b45835b34726723817b15613a12404a036025019,0x9ab78a68967b57945835b34724623815614b13a12704a036025019,0x9ab78a68957956b46735834b24823717b14513a12604a036025019,0x9ab78a68967b57945635834b24823715b14713a12604a036025019,0x9ab78967b56945838a35734b26824717a15b14612304a036025019,0x9ab78957b56946745838a34b26823717a16b13512404a036025019,0x9ab78a58956747b36b34826824523717915b14613a06904a035012,0x9ab78a67b58945736834b25624823717915b14613a06904a035012,0x79b78a58946745b3ab36825624823719a16b15713406904a035012,0x79b78a58946845b3ab36725624723819a16b15713406904a035012,0x79b78a58946b4573ab36825624823719a16715b13406904a035012,0x79b78a58956746b3ab34826824523719a15b14713606904a035012,0x79b78a58956b4673ab34826824523719a15714b13606904a035012,0x79b78a58956b4683ab34726724523819a15714b13606904a035012,0x9ab78956746845b38a37b25824723617a16b15913406904a035012,0x9ab78956846745b38a37b25724823617a16b15913406904a035012,0x9ab78956b46745838a37b26825723417a15914b13606904a035012,0x9ab78956b46845738a37b26725823417a15914b13606904a035012,0x89a79b56746845b3ab37825824723617a16b15913406904a035012,0x89a79b56846745b3ab37825724823617a16b15913406904a035012,0x89a79b56747845b3ab36825824623717a16b15913406904a035012,0x89a79b57846745b3ab36825624823717a16b15913406904a035012,0x89a79b56847845b3ab36725724623817a16b15913406904a035012,0x89a79b57846845b3ab36725624723817a16b15913406904a035012,0x89a79b56847845b37a36b2572462381ab16715913406904a035012,0x89a79b57846845b37a36b2562472381ab16715913406904a035012,0x89a79b56b4674583ab37826825723417a15914b13606904a035012,0x89a79b56b4684573ab37826725823417a15914b13606904a035012,0x89a79b57856b4673ab34826824523717a15914b13606904a035012,0x89a79b67856b4573ab34825824623717a15914b13606904a035012,0x89a79b57856b4683ab34726724523817a15914b13606904a035012,0x89a79b67856b4583ab34725724623817a15914b13606904a035012,0x89a79b57856b46837a34b2672452381ab15914713606904a035012,0x89a79b67856b45837a34b2572462381ab15914713606904a035012,0x89a67b59b56847837a34b2572462381ab17914513606904a035012,0x89a67b59b57846837a34b2562472381ab17914513606904a035012,0x89a59b57847b46837a36b2672452381ab17915613406904a035012,0x89a67859b47b45837a36b2572462381ab17915613406904a035012,0x79b78a58946b4573ab35634826823719a16715b12406904a025013,0x79b78a58946745b3ab35634826823719a16b15712406904a025013,0x79b78a58946845b3ab35634726723819a16b15712406904a025013,0x7ab78959b46745838a35634b26823719a16b15712406904a025013,0x9ab78956747b45838a35b34626823717a16b15912406904a025013,0x9ab78957b46745838a35634b26823717a16b15912406904a025013,0x79b78a58956746b3ab36834524823719a15b14712606904a025013,0x79b78a58956b4673ab36834524823719a15714b12606904a025013,0x79b78a58956b4683ab36734524723819a15714b12606904a025013,0x7ab78959b56846738a36b34524823719a15714b12606904a025013,0x9ab78957b56846738a36b34524823717a15914b12606904a025013,0x9ab78967b56845738a35b34624823717a15914b12606904a025013,0x7ab78959b56846738a35734b24823619a16b14512706904a025013,0x7ab78959b46745838a36b35726823419a15614b12706904a025013,0x79b5895674ab47838a36b34526823717a16915b12409a046025013,0x79b67858947a45b38a36b2562482371ab16915713409a046035012,0x79b67858948a45b37a36b2562472381ab16915713409a046035012,0x79b67858948a45b37a36b2572462381ab16914713509a056034012,0x79b78a58946845b36b35734a2672381ab16914712509a056024013,0x79b67858956b47a38a35734b2482361ab16914512709a046025013,0x7ab69b58956747838a34b26824523717915b14a13609a046035012,0x7ab69b67858945738a34b25624823717915b14a13609a046035012,0x7ab69b67858945738a35634b24823717915b14a12609a046025013,0x78a69b58956747b3ab34826824523717915b14a13609a046035012,0x78a69b58956747b3ab36834524823717915b14a12609a046025013,0x78a69b58956747b36835b34a2482371ab17914512609a046025013,0x69b67858957b48a37a35634b2472381ab17914512609a046025013,0x69b67858957b47a38a34b2562482371ab17914513609a046035012,0x69b67858957b47a38a35634b2482371ab17914512609a046025013,0x69b67858947a45b38a37b2572482361ab17914613509a056034012,0x69b67858947a45b38a37b2572482361ab17915613409a046035012,0x7ab67958947845b38a36b35726823419b15614a12709a046025013,0x78a67958956b47b3ab36834524823719b15714a12609a046025013,0x67958957b4ab47838a36b34526823719b17a14612509a056024013,0x67958957b4ab47838a36b34526823719b17a15612409a046025013,0x79b78a68946745b3ab35825724823616b15914a13709a056034012,0x79b78a68956745b3ab34825824723616b15914a13709a046035012,0x79b78a68946745b3ab35734825823616b15914a12709a056024013,0x79b78a68956745b3ab35834724823616b15914a12709a046025013,0x79b68956748a45b3ab37825824723617a16b15913409a046035012,0x79b68957848a45b3ab36725624723817a16b15913409a046035012,0x79b68957848a45b3ab35634726723817a16b15912409a046025013,0x79b78a68956745b36b35834a2482371ab15914712609a046025013,0x79b68957856b48a3ab36734524723817a15914b12609a046025013,0x79b68957856b48a37a34b2672452381ab15914713609a046035012,0x78a68959b47b4583ab36725724623817916b14a13509a056034012,0x78a68959b47b4583ab35734626723817916b14a12509a056024013,0x78a68959b47b45836b35734a2672381ab17914612509a056024013,0x78a68959b47b45836b35734a2672381ab17915612409a046025013,0x78a68959b56747b36b35834a2482371ab17914512609a046025013,0x68967b59b57848a37a35634b2472381ab17914512609a046025013,0x68959b57848a47b37a36b3452672381ab17914612509a056024013,0x68959b57848a47b37a36b3452672381ab17915612409a046025013,0x68967b59b57847a38a34b2562482371ab17914513609a046035012,0x68967b59b57847a38a35634b2482371ab17914512609a046025013,0x78a68967b57945b3ab35834724823619b15614a12709a046025013,0x78969b57b47a45838a35634b2682371ab16715912409a046025013,0x78967b59b47a45838a35634b2682371ab16915712409a046025013,0x78967b59b47a46838a35734b2582361ab16914512709a056024013,0x78967b59b56847a38a35734b2482361ab16914512709a046025013,0x78969b57b56848a3ab36734524723817a15914b12609a046025013,0x78969b57b56848a37a34b2672452381ab15914713609a046035012,0x78967b59b48a4573ab35834626823717a16914b12509a056024013,0x78959b56748a47b37a36b3582682341ab16914512709a046025013,0x78959b56848a47b37a36b2672452381ab16915713409a046035012,0x78959b56848a47b37a36b3452672381ab16915712409a046025013]
theorem sub18_31 : reps18_31 ⊆ reps18_31 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_0 : Remainder graph18_31.1 s18_31_0 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x14,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_1 : Remainder graph18_31.1 s18_31_1 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x14,x33,x39,x46,x51,x60] [941232134512373261283457834549328] sub18_31 (by decide +kernel)
  theorem end18_31_2 : Remainder graph18_31.1 s18_31_2 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x14] [] sub18_31 (by decide +kernel)
  theorem end18_31_3 : Remainder graph18_31.1 s18_31_3 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x14] [] sub18_31 (by decide +kernel)
  theorem end18_31_4 : Remainder graph18_31.1 s18_31_4 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x14] [] sub18_31 (by decide +kernel)
  theorem end18_31_5 : Remainder graph18_31.1 s18_31_5 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x14,x15,x33,x39,x40,x41,x45,x56] [946151799180792224697517284261989] sub18_31 (by decide +kernel)
  theorem end18_31_6 : Remainder graph18_31.1 s18_31_6 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x14,x15,x32,x33,x39,x40,x41,x46,x52,x60] [946151799180792224697517284261949, 941232134512373261283457834549309] sub18_31 (by decide +kernel)
  theorem end18_31_7 : Remainder graph18_31.1 s18_31_7 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x13,x14,x31,x32,x39,x41,x46,x47,x51,x52,x56,x57] [941232134512373261283457834549302, 941398018477157887483716099637348] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_8 : Remainder graph18_31.1 s18_31_8 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x13,x14,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_9 : Remainder graph18_31.1 s18_31_9 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x14,x15,x31,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_10 : Remainder graph18_31.1 s18_31_10 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x14,x15,x30,x31,x33,x39,x40,x45,x47,x51,x56,x60] [946151799180792224697517284261985, 945985915216007598497259019173967] sub18_31 (by decide +kernel)
  theorem end18_31_11 : Remainder graph18_31.1 s18_31_11 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x14,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_12 : Remainder graph18_31.1 s18_31_12 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x14,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_13 : Remainder graph18_31.1 s18_31_13 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x14,x15] [] sub18_31 (by decide +kernel)
  theorem end18_31_14 : Remainder graph18_31.1 s18_31_14 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x14] [] sub18_31 (by decide +kernel)
  theorem end18_31_15 : Remainder graph18_31.1 s18_31_15 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x14] [] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_16 : Remainder graph18_31.1 s18_31_16 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13] [] sub18_31 (by decide +kernel)
  theorem end18_31_17 : Remainder graph18_31.1 s18_31_17 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x18] [] sub18_31 (by decide +kernel)
  theorem end18_31_18 : Remainder graph18_31.1 s18_31_18 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x18,x30] [] sub18_31 (by decide +kernel)
  theorem end18_31_19 : Remainder graph18_31.1 s18_31_19 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x18,x30] [] sub18_31 (by decide +kernel)
  theorem end18_31_20 : Remainder graph18_31.1 s18_31_20 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x13,x18,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_21 : Remainder graph18_31.1 s18_31_21 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x18] [] sub18_31 (by decide +kernel)
  theorem end18_31_22 : Remainder graph18_31.1 s18_31_22 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x18,x30,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_23 : Remainder graph18_31.1 s18_31_23 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x18,x30,x33,x39,x40,x41,x45,x47,x51,x56] [941397945941608710605964610633730, 946151799464134213669697003716613] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_24 : Remainder graph18_31.1 s18_31_24 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x18] [] sub18_31 (by decide +kernel)
  theorem end18_31_25 : Remainder graph18_31.1 s18_31_25 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x13,x14,x18] [] sub18_31 (by decide +kernel)
  theorem end18_31_26 : Remainder graph18_31.1 s18_31_26 18 reps18_31 :=
    close reps18_31 [x2,x0,x4,x56,x61,x34,x14,x19,x50,x51,x55,x32,x58] [946151799464134213669697003716681, 946151799180792224697517284261961] sub18_31 (by decide +kernel)
  theorem end18_31_27 : Remainder graph18_31.1 s18_31_27 18 reps18_31 :=
    close reps18_31 [x2,x0,x4,x52,x61,x14] [] sub18_31 (by decide +kernel)
  theorem end18_31_28 : Remainder graph18_31.1 s18_31_28 18 reps18_31 :=
    close reps18_31 [x2,x0,x4,x52,x61,x14] [] sub18_31 (by decide +kernel)
  theorem end18_31_29 : Remainder graph18_31.1 s18_31_29 18 reps18_31 :=
    close reps18_31 [x0,x4,x52,x61,x15,x19,x45,x50,x58,x59] [946151799464134213669697003716713, 946151799180792224697517284261993] sub18_31 (by decide +kernel)
  theorem end18_31_30 : Remainder graph18_31.1 s18_31_30 18 reps18_31 :=
    close reps18_31 [x0,x4,x56,x61,x34,x15,x19,x45,x46,x50,x51,x55,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_31 : Remainder graph18_31.1 s18_31_31 18 reps18_31 :=
    close reps18_31 [x2,x0,x9,x56,x61,x14,x15,x19] [] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_32 : Remainder graph18_31.1 s18_31_32 18 reps18_31 :=
    close reps18_31 [x0,x9,x52,x61,x14,x15,x20,x46,x50,x31,x51,x58] [946151799464134213669697003716663, 946151799180792224697517284261943] sub18_31 (by decide +kernel)
  theorem end18_31_33 : Remainder graph18_31.1 s18_31_33 18 reps18_31 :=
    close reps18_31 [x2,x0,x9,x52,x61,x14,x19] [] sub18_31 (by decide +kernel)
  theorem end18_31_34 : Remainder graph18_31.1 s18_31_34 18 reps18_31 :=
    close reps18_31 [x4,x9,x52,x61,x14,x15,x19] [] sub18_31 (by decide +kernel)
  theorem end18_31_35 : Remainder graph18_31.1 s18_31_35 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x16,x30,x31,x32,x38,x41,x45,x46,x52,x56,x57] [946151799180792224697517284261955, 941232134512373261283457834549296] sub18_31 (by decide +kernel)
  theorem end18_31_36 : Remainder graph18_31.1 s18_31_36 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x16,x30,x32,x39,x45,x47,x56] [946151799180792224697517284261979] sub18_31 (by decide +kernel)
  theorem end18_31_37 : Remainder graph18_31.1 s18_31_37 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x16,x30,x33,x39,x45,x46,x47,x56,x60] [946151799180792224697517284261972, 941232134512373261283457834549332] sub18_31 (by decide +kernel)
  theorem end18_31_38 : Remainder graph18_31.1 s18_31_38 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x16,x30,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_39 : Remainder graph18_31.1 s18_31_39 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x16,x31,x32,x33,x38,x39,x41,x46,x52,x57] [946151799180792224697517284261958, 946151799464134213669697003716676, 941232134512373261283457834549297] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_40 : Remainder graph18_31.1 s18_31_40 18 reps18_31 :=
    close reps18_31 [x13,x0,x2,x3,x4,x8,x12,x15,x16,x31,x32,x33,x38,x39,x41,x47,x51,x57,x60] [946151799180792224697517284261984, 946151799464134213669697003716700, 941232061976824084405706345545813, 941232061976824084405706345545778] sub18_31 (by decide +kernel)
  theorem end18_31_41 : Remainder graph18_31.1 s18_31_41 18 reps18_31 :=
    close reps18_31 [x13,x0,x2,x3,x4,x8,x12,x15,x16,x31,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_42 : Remainder graph18_31.1 s18_31_42 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x13,x15,x16,x30] [] sub18_31 (by decide +kernel)
  theorem end18_31_43 : Remainder graph18_31.1 s18_31_43 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x16,x30,x31,x41,x46,x52,x57] [941232134512373261283457834549299] sub18_31 (by decide +kernel)
  theorem end18_31_44 : Remainder graph18_31.1 s18_31_44 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x13,x15,x16,x30,x38,x39,x46,x51,x52,x56,x60] [941232134512373261283457834549312, 946151799180792224697517284261962] sub18_31 (by decide +kernel)
  theorem end18_31_45 : Remainder graph18_31.1 s18_31_45 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x13,x15,x16,x30,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_46 : Remainder graph18_31.1 s18_31_46 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x16,x30,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_47 : Remainder graph18_31.1 s18_31_47 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x16,x30,x32] [] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_48 : Remainder graph18_31.1 s18_31_48 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x16,x30] [] sub18_31 (by decide +kernel)
  theorem end18_31_49 : Remainder graph18_31.1 s18_31_49 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x13,x15,x16,x31,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_50 : Remainder graph18_31.1 s18_31_50 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x18,x30] [] sub18_31 (by decide +kernel)
  theorem end18_31_51 : Remainder graph18_31.1 s18_31_51 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x18,x30] [] sub18_31 (by decide +kernel)
  theorem end18_31_52 : Remainder graph18_31.1 s18_31_52 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x18,x30] [] sub18_31 (by decide +kernel)
  theorem end18_31_53 : Remainder graph18_31.1 s18_31_53 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x18,x30] [] sub18_31 (by decide +kernel)
  theorem end18_31_54 : Remainder graph18_31.1 s18_31_54 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x15,x18,x30] [] sub18_31 (by decide +kernel)
  theorem end18_31_55 : Remainder graph18_31.1 s18_31_55 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x13,x18,x31,x32,x38,x39,x46,x47,x51,x52,x56] [941232134512373261283457834549254, 946151799180792224697517284261894] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_56 : Remainder graph18_31.1 s18_31_56 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x16,x30,x31,x38,x39,x45,x46,x51,x52,x56,x60] [946151799180792224697517284261954, 941232134512373261283457834549314] sub18_31 (by decide +kernel)
  theorem end18_31_57 : Remainder graph18_31.1 s18_31_57 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x13,x16,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_58 : Remainder graph18_31.1 s18_31_58 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x13,x18,x31,x39,x47,x51,x56] [946151799180792224697517284261895] sub18_31 (by decide +kernel)
  theorem end18_31_59 : Remainder graph18_31.1 s18_31_59 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x15,x16,x30,x31,x41,x45,x56] [946151799464134213669697003716710] sub18_31 (by decide +kernel)
  theorem end18_31_60 : Remainder graph18_31.1 s18_31_60 18 reps18_31 :=
    close reps18_31 [x15,x0,x2,x3,x4,x8,x12,x16,x18,x30,x31,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_61 : Remainder graph18_31.1 s18_31_61 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x4,x12,x15,x16,x18,x30,x31,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_62 : Remainder graph18_31.1 s18_31_62 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x12,x15,x16,x30,x32,x33,x38,x39,x41,x46,x52] [941232134512373261283457834549301] sub18_31 (by decide +kernel)
  theorem end18_31_63 : Remainder graph18_31.1 s18_31_63 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x13,x15,x16,x30,x33] [] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_64 : Remainder graph18_31.1 s18_31_64 18 reps18_31 :=
    close reps18_31 [x4,x0,x2,x3,x8,x13,x15,x16,x30,x31,x32,x33,x41,x45,x46,x52,x56] [946151799180792224697517284261940, 941232134512373261283457834549300] sub18_31 (by decide +kernel)
  theorem end18_31_65 : Remainder graph18_31.1 s18_31_65 18 reps18_31 :=
    close reps18_31 [x34,x12,x13,x19,x15,x16,x31,x32,x33,x41,x43,x39,x40,x47,x48,x45,x46,x60,x63,x53] [941232134512373261283457834549262, 941232134512373261283457834549259, 941232134512373261283457834549260, 945985988034898764347446919036948, 941232061976824084405706345545741, 945985915499349587469438738628629] sub18_31 (by decide +kernel)
  theorem end18_31_66 : Remainder graph18_31.1 s18_31_66 18 reps18_31 :=
    close reps18_31 [x34,x12,x18,x19,x15,x16,x31,x32,x33,x38,x41,x43,x39,x40,x47,x45,x46,x60,x53,x57] [941232061693482095433269934686290, 941232134512373261283457834549311, 941232134512373261283457834549305, 941232134512373261283457834549317, 941232061976824084405706345545786, 941232134229031272311021423689823] sub18_31 (by decide +kernel)
  theorem end18_31_67 : Remainder graph18_31.1 s18_31_67 18 reps18_31 :=
    close reps18_31 [x34,x12,x18,x19,x15,x16,x36,x32,x33,x38,x41,x43,x39,x40,x47,x48,x45,x46,x60,x53,x57] [941232134229031272311021423689753, 941232061693482095433269934686235, 945985915216007598497259019173919, 945985987751556775375267199582238, 941232061693482095433269934686237, 941232061693482095433269934686247] sub18_31 (by decide +kernel)
  theorem end18_31_68 : Remainder graph18_31.1 s18_31_68 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x4,x12,x14,x15,x16,x30,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_69 : Remainder graph18_31.1 s18_31_69 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x16,x30,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_70 : Remainder graph18_31.1 s18_31_70 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x4,x12,x14,x15,x16,x30,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_71 : Remainder graph18_31.1 s18_31_71 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x16,x30,x31] [] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_72 : Remainder graph18_31.1 s18_31_72 18 reps18_31 :=
    close reps18_31 [x0,x2,x3,x4,x8,x12,x14,x15,x16,x30,x32,x33,x38,x39,x41,x45,x47,x51,x56,x57,x60] [946151799464134213669697003716702, 946151799464134213669697003716698, 946151799464134213669697003716715, 941232061976824084405706345545811, 941398018193815898511279688777803, 941232061976824084405706345545772] sub18_31 (by decide +kernel)
  theorem end18_31_73 : Remainder graph18_31.1 s18_31_73 18 reps18_31 :=
    close reps18_31 [x16,x0,x2,x3,x4,x8,x12,x14,x15,x30,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_74 : Remainder graph18_31.1 s18_31_74 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x16,x31,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_75 : Remainder graph18_31.1 s18_31_75 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x31,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_76 : Remainder graph18_31.1 s18_31_76 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x14,x15,x16,x31,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_77 : Remainder graph18_31.1 s18_31_77 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x16,x30,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_78 : Remainder graph18_31.1 s18_31_78 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x16,x31,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_79 : Remainder graph18_31.1 s18_31_79 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x16,x31,x33] [] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_80 : Remainder graph18_31.1 s18_31_80 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x16,x30,x32,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_81 : Remainder graph18_31.1 s18_31_81 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x12,x14,x15,x16,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_82 : Remainder graph18_31.1 s18_31_82 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x14] [] sub18_31 (by decide +kernel)
  theorem end18_31_83 : Remainder graph18_31.1 s18_31_83 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x4,x12,x14,x18] [] sub18_31 (by decide +kernel)
  theorem end18_31_84 : Remainder graph18_31.1 s18_31_84 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x18,x30,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_85 : Remainder graph18_31.1 s18_31_85 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x18,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_86 : Remainder graph18_31.1 s18_31_86 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15,x18,x30,x33,x39,x40,x41,x45,x47,x51,x56] [941397945658266721633528199774211, 946151799464134213669697003716612] sub18_31 (by decide +kernel)
  theorem end18_31_87 : Remainder graph18_31.1 s18_31_87 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x4,x12,x14,x18] [] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_88 : Remainder graph18_31.1 s18_31_88 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x15] [] sub18_31 (by decide +kernel)
  theorem end18_31_89 : Remainder graph18_31.1 s18_31_89 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x4,x12,x14,x18] [] sub18_31 (by decide +kernel)
  theorem end18_31_90 : Remainder graph18_31.1 s18_31_90 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x16,x30,x31,x38,x39,x40,x45,x51,x52,x56,x60] [941398018193815898511279688777832, 945985987751556775375267199582312] sub18_31 (by decide +kernel)
  theorem end18_31_91 : Remainder graph18_31.1 s18_31_91 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x14,x16,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_92 : Remainder graph18_31.1 s18_31_92 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x4,x12,x14] [] sub18_31 (by decide +kernel)
  theorem end18_31_93 : Remainder graph18_31.1 s18_31_93 18 reps18_31 :=
    close reps18_31 [x15,x0,x2,x3,x4,x8,x12,x16,x18,x30,x31,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_94 : Remainder graph18_31.1 s18_31_94 18 reps18_31 :=
    close reps18_31 [x8,x0,x2,x3,x4,x12,x15,x16,x18,x30,x31,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_95 : Remainder graph18_31.1 s18_31_95 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x12,x15,x16,x31,x33] [] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_96 : Remainder graph18_31.1 s18_31_96 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x14,x15,x16,x30,x31,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_97 : Remainder graph18_31.1 s18_31_97 18 reps18_31 :=
    close reps18_31 [x3,x0,x2,x4,x8,x14,x16,x30,x31,x32,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_98 : Remainder graph18_31.1 s18_31_98 18 reps18_31 :=
    close reps18_31 [x0,x4,x2,x56,x61,x34,x14,x15,x16,x19,x45,x50,x31,x51,x32,x65] [946151799464134213669697003716684, 941398018193815898511279688777821] sub18_31 (by decide +kernel)
  theorem end18_31_99 : Remainder graph18_31.1 s18_31_99 18 reps18_31 :=
    close reps18_31 [x0,x4,x2,x52,x61,x14,x15,x16,x19,x46,x50,x31,x51,x55,x58,x65] [941398018193815898511279688777788, 941398018193815898511279688777817] sub18_31 (by decide +kernel)
  theorem end18_31_100 : Remainder graph18_31.1 s18_31_100 18 reps18_31 :=
    close reps18_31 [x0,x4,x2,x56,x61,x34,x14,x15,x19,x45,x46,x31] [] sub18_31 (by decide +kernel)
  theorem end18_31_101 : Remainder graph18_31.1 s18_31_101 18 reps18_31 :=
    close reps18_31 [x0,x4,x2,x52,x61,x14,x16,x19,x20,x45,x46,x31,x51,x58,x65,x37] [946151799464134213669697003716706, 941398018193815898511279688777816] sub18_31 (by decide +kernel)
  theorem end18_31_102 : Remainder graph18_31.1 s18_31_102 18 reps18_31 :=
    close reps18_31 [x0,x4,x52,x61,x15,x19,x45,x46,x58,x37] [946151799464134213669697003716707] sub18_31 (by decide +kernel)
  theorem end18_31_103 : Remainder graph18_31.1 s18_31_103 18 reps18_31 :=
    close reps18_31 [x0,x4,x56,x61,x34,x15,x16,x19,x45,x46,x50,x32,x65] [946151799464134213669697003716664] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_104 : Remainder graph18_31.1 s18_31_104 18 reps18_31 :=
    close reps18_31 [x56,x0,x9,x2,x61,x14,x15,x16,x45,x46,x50,x31,x51,x55,x65] [945985987751556775375267199582250, 945985987751556775375267199582251] sub18_31 (by decide +kernel)
  theorem end18_31_105 : Remainder graph18_31.1 s18_31_105 18 reps18_31 :=
    close reps18_31 [x0,x9,x52,x61,x14,x15,x16,x45,x46,x50,x51,x58,x37] [946151799464134213669697003716653] sub18_31 (by decide +kernel)
  theorem end18_31_106 : Remainder graph18_31.1 s18_31_106 18 reps18_31 :=
    close reps18_31 [x0,x9,x2,x56,x61,x34,x14,x15,x19,x20,x45,x46,x50,x31,x51,x32] [] sub18_31 (by decide +kernel)
  theorem end18_31_107 : Remainder graph18_31.1 s18_31_107 18 reps18_31 :=
    close reps18_31 [x0,x9,x2,x52,x61,x14,x16,x19,x20,x45,x46,x50,x31,x51,x55,x58,x59,x37] [946151799464134213669697003716655, 946151799464134213669697003716654, 941397945658266721633528199774208, 941397945658266721633528199774209] sub18_31 (by decide +kernel)
  theorem end18_31_108 : Remainder graph18_31.1 s18_31_108 18 reps18_31 :=
    close reps18_31 [x4,x9,x52,x61,x14,x15,x16,x19,x46,x51,x37] [946151799464134213669697003716617, 946151799180792224697517284261896] sub18_31 (by decide +kernel)
end
private def u18_31_109x0 := Classify.Keys.row 5 0x026124235278013
private def u18_31_109x0x0 := Classify.Keys.row 6 0x026124235278013045
private def u18_31_109x0x1 := Classify.Keys.row 6 0x02612423527801304a
private def u18_31_109x1 := Classify.Keys.row 5 0x026124235278034
private def u18_31_109x1x0 := Classify.Keys.row 6 0x026124235278034015
private def u18_31_109x1x1 := Classify.Keys.row 6 0x026124235278034059
private def u18_31_109x2 := Classify.Keys.row 5 0x02612423527803a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_31_109x0x0 : Remainder graph18_31.1 u18_31_109x0x0 18 reps18_31 :=
    close reps18_31 [x8,x14,x15,x16,x18,x19,x30,x34,x32,x33,x36,x41,x39,x40,x43,x47,x45,x46,x51,x53,x57] [941232061976824084405706345545762, 941232061693482095433269934686243, 945985915499349587469438738628630, 945985915216007598497259019173912, 941232061976824084405706345545764, 941232061693482095433269934686245, 941232061976824084405706345545768, 941232061693482095433269934686249] sub18_31 (by decide +kernel)
  private theorem end18_31_109x0x1 : Remainder graph18_31.1 u18_31_109x0x1 18 reps18_31 :=
    close reps18_31 [x4,x19,x14,x15,x16,x18,x30,x34,x36,x32,x33,x41,x38,x39,x40,x61,x47,x45,x46,x51,x53,x57] [945985915499349587469438738628689, 941232134229031272311021423689800, 941232134229031272311021423689799, 945985987751556775375267199582270, 941232061693482095433269934686267, 941232061976824084405706345545814] sub18_31 (by decide +kernel)
  private theorem end18_31_109x0 : Remainder graph18_31.1 u18_31_109x0 18 reps18_31 := by
    apply split_at [x3]
    have h : ends graph18_31.1 u18_31_109x0 [x3] = [u18_31_109x0x0,u18_31_109x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_31_109x0x0,List.forall_mem_cons.mpr ⟨end18_31_109x0x1,(by simp)⟩⟩
  private theorem end18_31_109x1x0 : Remainder graph18_31.1 u18_31_109x1x0 18 reps18_31 :=
    close reps18_31 [x8,x12,x15,x16,x18,x19,x34,x32,x33,x36,x38,x41,x39,x40,x43,x47,x45,x46,x48,x52,x51,x53,x57] [941232134229031272311021423689751, 941232061693482095433269934686234, 945985915216007598497259019173921, 945985987751556775375267199582240, 941232061693482095433269934686236, 941232061693482095433269934686246] sub18_31 (by decide +kernel)
  private theorem end18_31_109x1x1 : Remainder graph18_31.1 u18_31_109x1x1 18 reps18_31 :=
    close reps18_31 [x0,x34,x12,x32,x33,x36,x38,x41,x39,x40,x43,x47,x14,x45,x46,x60,x18,x53,x57,x63] [945985915499349587469438738628686, 941232061976824084405706345545834, 945985987751556775375267199582273, 941232061976824084405706345545831, 945985987751556775375267199582224, 941232134229031272311021423689747, 945985987751556775375267199582223, 945985987751556775375267199582218] sub18_31 (by decide +kernel)
  private theorem end18_31_109x1 : Remainder graph18_31.1 u18_31_109x1 18 reps18_31 := by
    apply split_at [x4]
    have h : ends graph18_31.1 u18_31_109x1 [x4] = [u18_31_109x1x0,u18_31_109x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_31_109x1x0,List.forall_mem_cons.mpr ⟨end18_31_109x1x1,(by simp)⟩⟩
  private theorem end18_31_109x2 : Remainder graph18_31.1 u18_31_109x2 18 reps18_31 :=
    close reps18_31 [x3,x0,x34,x12,x30,x32,x33,x61,x41,x47,x19,x43,x58,x63,x14,x39,x46,x48,x51,x53] [941232061693482095433269934686295, 941232134229031272311021423689805, 941232061976824084405706345545745, 945985915499349587469438738628626] sub18_31 (by decide +kernel)
  theorem end18_31_109 : Remainder graph18_31.1 s18_31_109 18 reps18_31 := by
    apply split_at [x2]
    have h : ends graph18_31.1 s18_31_109 [x2] = [u18_31_109x0,u18_31_109x1,u18_31_109x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_31_109x0,List.forall_mem_cons.mpr ⟨end18_31_109x1,List.forall_mem_cons.mpr ⟨end18_31_109x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_110 : Remainder graph18_31.1 s18_31_110 18 reps18_31 :=
    close reps18_31 [x3,x2,x4,x5,x8,x12,x13,x14,x15,x16,x34,x40,x41] [] sub18_31 (by decide +kernel)
  theorem end18_31_111 : Remainder graph18_31.1 s18_31_111 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13] [] sub18_31 (by decide +kernel)
  theorem end18_31_112 : Remainder graph18_31.1 s18_31_112 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14] [] sub18_31 (by decide +kernel)
  theorem end18_31_113 : Remainder graph18_31.1 s18_31_113 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14,x15,x33,x34,x40] [] sub18_31 (by decide +kernel)
  theorem end18_31_114 : Remainder graph18_31.1 s18_31_114 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14,x15,x18,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_115 : Remainder graph18_31.1 s18_31_115 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8] [] sub18_31 (by decide +kernel)
  theorem end18_31_116 : Remainder graph18_31.1 s18_31_116 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14,x15,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_117 : Remainder graph18_31.1 s18_31_117 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14,x16,x18,x33] [] sub18_31 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_31_118 : Remainder graph18_31.1 s18_31_118 18 reps18_31 :=
    close reps18_31 [x3,x2,x4,x8,x12,x13,x14,x18] [] sub18_31 (by decide +kernel)
  theorem end18_31_119 : Remainder graph18_31.1 s18_31_119 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14,x18] [] sub18_31 (by decide +kernel)
  theorem end18_31_120 : Remainder graph18_31.1 s18_31_120 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14,x16,x18,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_121 : Remainder graph18_31.1 s18_31_121 18 reps18_31 :=
    close reps18_31 [x3,x2,x4,x5,x8,x12,x13,x14,x15,x16,x34,x40,x41] [] sub18_31 (by decide +kernel)
  theorem end18_31_122 : Remainder graph18_31.1 s18_31_122 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14,x15,x33,x34,x40] [] sub18_31 (by decide +kernel)
  theorem end18_31_123 : Remainder graph18_31.1 s18_31_123 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x15,x18,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_124 : Remainder graph18_31.1 s18_31_124 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14,x15,x33] [] sub18_31 (by decide +kernel)
  theorem end18_31_125 : Remainder graph18_31.1 s18_31_125 18 reps18_31 :=
    close reps18_31 [x2,x3,x4,x5,x8,x12,x13,x14,x16,x18,x32,x33,x39] [] sub18_31 (by decide +kernel)
  theorem end18_31_126 : Remainder graph18_31.1 s18_31_126 18 reps18_31 :=
    close reps18_31 [x3,x2,x4,x5,x8,x12,x13,x14,x16,x18,x32,x39,x40] [] sub18_31 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_31_0 : Remainder graph18_31.1 s18_31_127 18 reps18_31 := by
    apply branch18_31_0
    unfold kids18_31_0
    exact List.forall_mem_cons.mpr ⟨end18_31_0,List.forall_mem_cons.mpr ⟨end18_31_1,List.forall_mem_cons.mpr ⟨end18_31_2,List.forall_mem_cons.mpr ⟨end18_31_3,List.forall_mem_cons.mpr ⟨end18_31_4,List.forall_mem_cons.mpr ⟨end18_31_5,List.forall_mem_cons.mpr ⟨end18_31_6,List.forall_mem_cons.mpr ⟨end18_31_7,List.forall_mem_cons.mpr ⟨end18_31_8,List.forall_mem_cons.mpr ⟨end18_31_9,List.forall_mem_cons.mpr ⟨end18_31_10,List.forall_mem_cons.mpr ⟨end18_31_11,List.forall_mem_cons.mpr ⟨end18_31_12,List.forall_mem_cons.mpr ⟨end18_31_13,List.forall_mem_cons.mpr ⟨end18_31_14,List.forall_mem_cons.mpr ⟨end18_31_15,List.forall_mem_cons.mpr ⟨end18_31_16,List.forall_mem_cons.mpr ⟨end18_31_17,List.forall_mem_cons.mpr ⟨end18_31_18,List.forall_mem_cons.mpr ⟨end18_31_19,List.forall_mem_cons.mpr ⟨end18_31_20,List.forall_mem_cons.mpr ⟨end18_31_21,List.forall_mem_cons.mpr ⟨end18_31_22,List.forall_mem_cons.mpr ⟨end18_31_23,List.forall_mem_cons.mpr ⟨end18_31_24,List.forall_mem_cons.mpr ⟨end18_31_25,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_31_1 : Remainder graph18_31.1 s18_31_128 18 reps18_31 := by
    apply branch18_31_1
    unfold kids18_31_1
    exact List.forall_mem_cons.mpr ⟨end18_31_26,List.forall_mem_cons.mpr ⟨end18_31_27,List.forall_mem_cons.mpr ⟨end18_31_28,List.forall_mem_cons.mpr ⟨end18_31_29,List.forall_mem_cons.mpr ⟨end18_31_30,List.forall_mem_cons.mpr ⟨end18_31_31,List.forall_mem_cons.mpr ⟨end18_31_32,List.forall_mem_cons.mpr ⟨end18_31_33,List.forall_mem_cons.mpr ⟨end18_31_34,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_31_2 : Remainder graph18_31.1 s18_31_129 18 reps18_31 := by
    apply branch18_31_2
    unfold kids18_31_2
    exact List.forall_mem_cons.mpr ⟨end18_31_35,List.forall_mem_cons.mpr ⟨end18_31_36,List.forall_mem_cons.mpr ⟨end18_31_37,List.forall_mem_cons.mpr ⟨end18_31_38,List.forall_mem_cons.mpr ⟨end18_31_39,List.forall_mem_cons.mpr ⟨end18_31_40,List.forall_mem_cons.mpr ⟨end18_31_41,List.forall_mem_cons.mpr ⟨end18_31_42,List.forall_mem_cons.mpr ⟨end18_31_43,List.forall_mem_cons.mpr ⟨end18_31_44,List.forall_mem_cons.mpr ⟨end18_31_45,List.forall_mem_cons.mpr ⟨end18_31_46,List.forall_mem_cons.mpr ⟨end18_31_47,List.forall_mem_cons.mpr ⟨end18_31_48,List.forall_mem_cons.mpr ⟨end18_31_49,List.forall_mem_cons.mpr ⟨end18_31_50,List.forall_mem_cons.mpr ⟨end18_31_51,List.forall_mem_cons.mpr ⟨end18_31_52,List.forall_mem_cons.mpr ⟨end18_31_53,List.forall_mem_cons.mpr ⟨end18_31_54,List.forall_mem_cons.mpr ⟨end18_31_55,List.forall_mem_cons.mpr ⟨end18_31_56,List.forall_mem_cons.mpr ⟨end18_31_57,List.forall_mem_cons.mpr ⟨end18_31_58,List.forall_mem_cons.mpr ⟨end18_31_59,List.forall_mem_cons.mpr ⟨end18_31_60,List.forall_mem_cons.mpr ⟨end18_31_61,List.forall_mem_cons.mpr ⟨end18_31_62,List.forall_mem_cons.mpr ⟨end18_31_63,List.forall_mem_cons.mpr ⟨end18_31_64,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_31_3 : Remainder graph18_31.1 s18_31_130 18 reps18_31 := by
    apply branch18_31_3
    unfold kids18_31_3
    exact List.forall_mem_cons.mpr ⟨end18_31_65,List.forall_mem_cons.mpr ⟨end18_31_66,List.forall_mem_cons.mpr ⟨end18_31_67,(by simp)⟩⟩⟩
  private theorem joined18_31_4 : Remainder graph18_31.1 s18_31_131 18 reps18_31 := by
    apply branch18_31_4
    unfold kids18_31_4
    exact List.forall_mem_cons.mpr ⟨end18_31_68,List.forall_mem_cons.mpr ⟨end18_31_69,List.forall_mem_cons.mpr ⟨end18_31_70,List.forall_mem_cons.mpr ⟨end18_31_71,List.forall_mem_cons.mpr ⟨end18_31_72,List.forall_mem_cons.mpr ⟨end18_31_73,List.forall_mem_cons.mpr ⟨end18_31_74,List.forall_mem_cons.mpr ⟨end18_31_75,List.forall_mem_cons.mpr ⟨end18_31_76,List.forall_mem_cons.mpr ⟨end18_31_77,List.forall_mem_cons.mpr ⟨end18_31_78,List.forall_mem_cons.mpr ⟨end18_31_79,List.forall_mem_cons.mpr ⟨end18_31_80,List.forall_mem_cons.mpr ⟨end18_31_81,List.forall_mem_cons.mpr ⟨end18_31_82,List.forall_mem_cons.mpr ⟨end18_31_83,List.forall_mem_cons.mpr ⟨end18_31_84,List.forall_mem_cons.mpr ⟨end18_31_85,List.forall_mem_cons.mpr ⟨end18_31_86,List.forall_mem_cons.mpr ⟨end18_31_87,List.forall_mem_cons.mpr ⟨end18_31_88,List.forall_mem_cons.mpr ⟨end18_31_89,List.forall_mem_cons.mpr ⟨end18_31_90,List.forall_mem_cons.mpr ⟨end18_31_91,List.forall_mem_cons.mpr ⟨end18_31_92,List.forall_mem_cons.mpr ⟨end18_31_93,List.forall_mem_cons.mpr ⟨end18_31_94,List.forall_mem_cons.mpr ⟨end18_31_95,List.forall_mem_cons.mpr ⟨end18_31_96,List.forall_mem_cons.mpr ⟨end18_31_97,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_31_5 : Remainder graph18_31.1 s18_31_132 18 reps18_31 := by
    apply branch18_31_5
    unfold kids18_31_5
    exact List.forall_mem_cons.mpr ⟨end18_31_98,List.forall_mem_cons.mpr ⟨end18_31_99,List.forall_mem_cons.mpr ⟨end18_31_100,List.forall_mem_cons.mpr ⟨end18_31_101,List.forall_mem_cons.mpr ⟨end18_31_102,List.forall_mem_cons.mpr ⟨end18_31_103,List.forall_mem_cons.mpr ⟨end18_31_104,List.forall_mem_cons.mpr ⟨end18_31_105,List.forall_mem_cons.mpr ⟨end18_31_106,List.forall_mem_cons.mpr ⟨end18_31_107,List.forall_mem_cons.mpr ⟨end18_31_108,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_31_6 : Remainder graph18_31.1 s18_31_133 18 reps18_31 := by
    apply branch18_31_6
    unfold kids18_31_6
    exact List.forall_mem_cons.mpr ⟨end18_31_110,List.forall_mem_cons.mpr ⟨end18_31_111,List.forall_mem_cons.mpr ⟨end18_31_112,List.forall_mem_cons.mpr ⟨end18_31_113,List.forall_mem_cons.mpr ⟨end18_31_114,List.forall_mem_cons.mpr ⟨end18_31_115,List.forall_mem_cons.mpr ⟨end18_31_116,List.forall_mem_cons.mpr ⟨end18_31_117,List.forall_mem_cons.mpr ⟨end18_31_118,List.forall_mem_cons.mpr ⟨end18_31_119,List.forall_mem_cons.mpr ⟨end18_31_120,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_31_7 : Remainder graph18_31.1 s18_31_134 18 reps18_31 := by
    apply branch18_31_7
    unfold kids18_31_7
    exact List.forall_mem_cons.mpr ⟨end18_31_121,List.forall_mem_cons.mpr ⟨end18_31_122,List.forall_mem_cons.mpr ⟨end18_31_123,List.forall_mem_cons.mpr ⟨end18_31_124,List.forall_mem_cons.mpr ⟨end18_31_125,List.forall_mem_cons.mpr ⟨end18_31_126,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_31_8 : Remainder graph18_31.1 s18_31_135 18 reps18_31 := by
    apply branch18_31_8
    unfold kids18_31_8
    exact List.forall_mem_cons.mpr ⟨joined18_31_0,List.forall_mem_cons.mpr ⟨joined18_31_1,List.forall_mem_cons.mpr ⟨joined18_31_2,List.forall_mem_cons.mpr ⟨joined18_31_3,List.forall_mem_cons.mpr ⟨joined18_31_4,List.forall_mem_cons.mpr ⟨joined18_31_5,List.forall_mem_cons.mpr ⟨end18_31_109,List.forall_mem_cons.mpr ⟨joined18_31_6,List.forall_mem_cons.mpr ⟨joined18_31_7,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_31 : Pack.Checked graph18_31.1 18 reps18_31 :=
  Orchard.Stage.finish joined18_31_8
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_31LL : passes 18 ((reps18_31.take 54).take 27) = true := by decide +kernel
  private theorem good18_31LR : passes 18 ((reps18_31.take 54).drop 27) = true := by decide +kernel
  private theorem good18_31L : passes 18 (reps18_31.take 54) = true := divide 27 good18_31LL good18_31LR
  private theorem good18_31RL : passes 18 ((reps18_31.drop 54).take 27) = true := by decide +kernel
  private theorem good18_31RR : passes 18 ((reps18_31.drop 54).drop 27) = true := by decide +kernel
  private theorem good18_31R : passes 18 (reps18_31.drop 54) = true := divide 27 good18_31RL good18_31RR
  private theorem good18_31 : passes 18 reps18_31 = true := divide 54 good18_31L good18_31R
end
theorem valid18_31 : ∀ k ∈ reps18_31, Packing (Keys.row 18 k) := sound good18_31
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_31 : List Nat := [0x9ab78a67958945b36b35734826824717b14613a12505604a023019,0x9ab78a68957946b45835b34726723817b15613a12404a036025019]
def set18_31_0 : List Pair := (Classify.Pack.Term.reps18_31.drop 0).zip [.a 0xa04139015782435023563476bb1745f72601254625461 0xa0020000 1 [0xc430250404420003689,0x250407c0000278a,0xd08014100029ab],.s 0x10011500000048400000051115018c030002010202040a1030001602840031055400c0,.s 0x28200800400801004111050009100c0200000142060a070000000d0211503002030c1e,.k,.k,.s 0x1010001000000010102000001030100010200140000002101470030001202180c0c,.s 0x1000120018084000550821180600060a0004d109040c89010002040002000b000000d4,.s 0x2c200100610040000000030002414001030103000401114012021240320099030109ca]
def set18_31_8 : List Pair := (Classify.Pack.Term.reps18_31.drop 8).zip [.a 0xa04179015682645025365b173b3467f72401234623461 0xa0020000 7 [0x160c0fc203a040440000438a,0x3c10001789,0x908080100029ab],.a 0xa04179015682645025366b174b3457f72301243524351 0x40020000 1 [0x2080a08080000338a,0x800001789,0x8000019ab],.s 0x10000001000000306010700080a0001860380000e015601a000400886004001b6020a,.s 0x100030002010b00220100000100a60506005a042601420132015001b6004201a00204,.s 0x48200100080100000102030504110a00022000000a142000500026104200a2030e,.a 0xb163aa041990658823466257371524f41300123512350 0x100020000 1 [0x2a0a020440026180f4080848201500000645b,0x540802b8201580000379b],.a 0xb153aa041990658824366712572345f41300123512350 0x20040126 1 [0x82000178a,0xc0000179b],.s 0x110140211100300001010101000000010200022048108201940002000400f00182000a]
def set18_31_16 : List Pair := (Classify.Pack.Term.reps18_31.drop 16).zip [.s 0x4100ca001000000004200512010906010640542002010402120330080612c2003e0709,.s 0x10301402101020300040005010201a201800200204610320356032c01960270003e040e,.s 0x400005000a0008000301214203040004c4008443200100000000c20084017001100c0b,.s 0x90009000000220041010100000000100001020028000a04d801c00406402200200005,.s 0x2030a000a0003030105000488005c000600000012011a00000100008c0403,.s 0x1000901000008003a0101000005020000010e002a04540042008c008600620124040d,.s 0x110000000310010101000300060442010201120090101000d60002019001a00804,.s 0x80400f0202022b03184121224301a2011401180010049a0118001a04b2002001380109]
def set18_31_24 : List Pair := (Classify.Pack.Term.reps18_31.drop 24).zip [.s 0x110000000a10010101000204060002000200100090101000820002008001b0000f,.s 0x10000030100030000000002010002010a0116002000000020001c002000200018010f,.a 0xb163aa04179061512034f035157268736842384638462 0x40020124 4 [0x100000189a],.a 0xb163aa04179061512034f035156278673842384738472 0x60020124 2 [0x301000145b,0x240000179b],.s 0x80009010203210012000103000406008601140000009a001001500020202200180007,.s 0x100011004b020810090800050100260104000c0000008a3118048a0122003008a2030a,.s 0x90003000a000300030500000000da00060000050600160000010001000500,.s 0x100000000010200120000050300020500091c0020002000000012002000200000020d]
def set18_31_32 : List Pair := (Classify.Pack.Term.reps18_31.drop 32).zip [.s 0x10000030100000006000002010106000202160020002000000310002000200018040f,.a 0xb143aa04179061512036f035158274834672374637462 0xa0000124 14 [0x18040200000256b,0x900000189a],.a 0xb143aa04179061512036f035167284734852384538452 0x40060000 2 [0xa10081000256b,0xc0000179b],.s 0x300090006000502410000050a030a020200000606001e0000001002000100,.s 0x1000000001300010806000100010904050c0206000a00600004020c00240042019c050c,.s 0x3000800060005048000000508030a020000000300011a0000008000840005,.s 0x3000000020006000502810000008e020602000000010201880000008001160100,.s 0x80000000100010121000100010002000001000006000600ba01300422202201b80006]
def set18_31_40 : List Pair := (Classify.Pack.Term.reps18_31.drop 40).zip [.s 0x21000309100300011005810620080a000c0222090000b0050c0100009200020809,.s 0x60101000100030110018000040008090a022200800082019a008000920080000f,.a 0xb153aa041990658826346713572345f41200132513250 0x20060000 1 [0xc0000146b,0xc1000178a],.s 0x8000048200d0125004d00040522140c02000001200004011028008e06b51240012802c5,.s 0x8060005000d000900410004042421e802a31401000801010050009e03910000013401c6,.s 0x10000090000002c0111000004040100000102000018008100700190040000900016010d,.s 0x900090000004d0010010005040100000002000029000100d001cc000440200002139b,.s 0x10100050204010c0006042400040402064801010008023801420231021001360286]
def set18_31_48 : List Pair := (Classify.Pack.Term.reps18_31.drop 48).zip [.s 0x4100c3000000010004200400060002030040512000000400d50104000402c0010c008a,.s 0x4820010005000100040106008612030002200010240004011600251240012804c6,.s 0x1050005001101050906001401e6048c00011203000c02540055039a0a900200000a060f,.s 0x30000010000040006000601020116000202c3000c004500510380008102000136058b,.s 0x800090005000400260106010000941002064101200015420502a00480427001141516,.s 0x4040100100108090401420940010604011241012002100004011600b5007002321193,.s 0x44008420000005000320082064001201000483000001000215020200810020012a014c,.s 0x4400842000000a04022008010824e200020015000006040008030000810020033006c0]
def set18_31_56 : List Pair := (Classify.Pack.Term.reps18_31.drop 56).zip [.s 0x909510001002000650c0001001012090102010010087800180018080400a1051e040d,.s 0x101030302010002030001002401440040000a0128004a001e0044013a00920508,.a 0xb1a36a093791658823677152460425f41300123512350 0x80040000 1 [0x12200408020203c0000445b,0x441000179b],.s 0x80500420009120800c2104203100006108801480414004220a0013002a2000000de0001,.s 0x3024520010001000003001008001202a114510014014502f1013420600229011c050a,.s 0x900110151000005410808084211000000040000050825002401e80c40002000080146,.s 0x900000101001209050104110009000902000600280014123000100042000000200503,.s 0x30003000200000001000100a4000c000800020100000201b80002000200b0020e]
def set18_31_64 : List Pair := (Classify.Pack.Term.reps18_31.drop 64).zip [.s 0xa0000000100000007000600061102020300c3000000041200011a0000021903020080,.s 0x18000000101000710040000000001800202000e014402424028108400aa008a030a,.s 0x10100950400002500001114002201940302040108050a0502f001a210640220011e420b,.s 0x404000501010004000c0048008003000201020000040038000a0080028800084048,.s 0x20100000000206020610000000024106400000100000010008006000190114000a,.s 0x201000000002060206000010000244034000001000010000080060001a0016010b,.s 0x200020104011050004080418000104020002000020004002800000084400b8000200c8,.s 0x430040104100011801000101020100101a000604000918110a0c22001a01ba020d]
def set18_31_72 : List Pair := (Classify.Pack.Term.reps18_31.drop 72).zip [.s 0x611042104300001a01000000240144100000001500101200540c66081810340901,.s 0x302000003000201000102000000220090000800a000200a0a0040008012121490,.s 0x101010404000005000000040022019403020800000800250230000e00640220001200cb,.s 0x202410301000500010804010600120120008900210044029119b0084000b9011c0544,.s 0x38408810005000600064080000306c104210941000001fc0484020009020003,.s 0xa04402008102b06110009004101a60000010600060104004211062060052803060000,.s 0x10000422101100b010001010200090004560100000600ae01c001242084043a00880301,.s 0xc000c000800280014000c00e01814020002040000020012000002000005310102030e]
def set18_31_80 : List Pair := (Classify.Pack.Term.reps18_31.drop 80).zip [.s 0x505000000050505000c0044004403000402000c0000002100440000010101000004,.s 0x5041001010102010000200323080001501004032000180810001a0046002a01ba0907,.s 0x1100000008000910810501000200020002010000100090101041d20002000201ba000f,.a 0xb163aa091791568823577263460435f41200132513250 0xa0060000 4 [0x2200247014180945030100bc301c080241000848a,0x20c01420040402c0000479b],.s 0x4100822101100d0005000009060182020004512200002504e5002600040438000a4309,.s 0x11001000140014000400040000008c03000600000018100010000600040230010000c2,.s 0x101004300020804090503010000118e0206000600220344002200440122089c0001,.s 0x50905000a030a00220011006005a21082180003300312001201080000000201040e0b]
def set18_31_88 : List Pair := (Classify.Pack.Term.reps18_31.drop 88).zip [.s 0x1040101008405000005090000e60100000012000234001400e00102086000210104490b,.s 0x2010102008100000001000400000082002200580a010161021000e20860002101164184,.s 0x4048403050004034c0004010000810a0008290040028009c4088402310006078e,.s 0x11001100850a05000608000000000106830000000508a8013600000200011e0003,.a 0xb1a34a09379176882357f724046051612350132513250 0x40040137 2 [0xc0000148a,0x100000167b],.s 0x20081000100000000005000800002022100090a010301000101f80a000039010048a7,.a 0xb1a36a09379176882357f726060415412530132513250 0x20040137 2 [0xc0000147b],.s 0x43108300010045000401012080030002080800140400f801800c86008800bc010c]
def set18_31_96 : List Pair := (Classify.Pack.Term.reps18_31.drop 96).zip [.s 0x10004000000010001000000020108010108010004000100190032000402b80118018f,.s 0x10104010040100c0045000401240406030210031404081502210144006401a9001e03c7,.s 0x9000000840a400015000601000084010304480a00011900500812040400180106420a,.s 0x8080001000c02480065040201260404000300400010024004090814046002a9010c06c5,.s 0x5008a008514050004000c01720906000100841800004502e409360800018901160202,.s 0x93001100051401000c08440082030000801214080402b0080a00040821000a4102,.s 0x10000010400040004000000060000060100000001020100b6000402b0001001c1,.s 0x5000100010100000100400101000200001100000c0046003401b4020600b0008c000c]
def set18_31_104 : List Pair := (Classify.Pack.Term.reps18_31.drop 104).zip [.a 0xb143aa091791678826357234560534f51200132413240 0x1e0060000 44 [0x852070198f460201f0501357c40045483000548a,0x58c44010588300ec74200641010017cc0000559b,0x2c607008854600ab50500672c40017183000567b],.s 0x30003000200020100000200d0000400000010030200000001001002ce,.s 0x3001100030000008005110881022200060014060a0900007209440000018804000405,.s 0x4000500050004000400040000060100010000000101d800000001011400cf]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_0 : good 18 openCases18_31 set18_31_0 = true := by decide +kernel
  private theorem pass18_31_8 : good 18 openCases18_31 set18_31_8 = true := by decide +kernel
  private theorem pass18_31_16 : good 18 openCases18_31 set18_31_16 = true := by decide +kernel
  private theorem pass18_31_24 : good 18 openCases18_31 set18_31_24 = true := by decide +kernel
  private theorem pass18_31_32 : good 18 openCases18_31 set18_31_32 = true := by decide +kernel
  private theorem pass18_31_40 : good 18 openCases18_31 set18_31_40 = true := by decide +kernel
  private theorem pass18_31_48 : good 18 openCases18_31 set18_31_48 = true := by decide +kernel
  private theorem pass18_31_56 : good 18 openCases18_31 set18_31_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_31_64 : good 18 openCases18_31 set18_31_64 = true := by decide +kernel
  private theorem pass18_31_72 : good 18 openCases18_31 set18_31_72 = true := by decide +kernel
  private theorem pass18_31_80 : good 18 openCases18_31 set18_31_80 = true := by decide +kernel
  private theorem pass18_31_88 : good 18 openCases18_31 set18_31_88 = true := by decide +kernel
  private theorem pass18_31_96 : good 18 openCases18_31 set18_31_96 = true := by decide +kernel
  private theorem pass18_31_104 : good 18 openCases18_31 set18_31_104 = true := by decide +kernel
end
def table18_31 := set18_31_0 ++ set18_31_8 ++ set18_31_16 ++ set18_31_24 ++ set18_31_32 ++ set18_31_40 ++ set18_31_48 ++ set18_31_56 ++ set18_31_64 ++ set18_31_72 ++ set18_31_80 ++ set18_31_88 ++ set18_31_96 ++ set18_31_104
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_31 : Eliminate 18 Classify.Pack.Term.reps18_31 openCases18_31 := by
  exact Audit.Short.finish table18_31 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_31_0 pass18_31_8) pass18_31_16) pass18_31_24) pass18_31_32) pass18_31_40) pass18_31_48) pass18_31_56) pass18_31_64) pass18_31_72) pass18_31_80) pass18_31_88) pass18_31_96) pass18_31_104) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_31 : List Nat := []
theorem final18_31 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_31 retained18_31 :=
  finish18 _ _ _ screened18_31 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_50 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(2,9),(2,10),(2,11),(3,9),(4,10),(5,11),(6,11),(9,11)],[0,2,3,4,7,9,10,11,1,8,5,6],2267940,4)
end Orchard.Orbit
namespace Orchard.Stage
def s18_50_0 : List Triple := Classify.Keys.row 6 0x1ab38b47b37a59a68a
def s18_50_1 : List Triple := Classify.Keys.row 6 0x1ab38b47b37a56a89a
def s18_50_2 : List Triple := Classify.Keys.row 6 0x1ab38b47b36a59a78a
def s18_50_3 : List Triple := Classify.Keys.row 6 0x1ab38b47b36a58a79a
def s18_50_4 : List Triple := Classify.Keys.row 6 0x1ab38b47b36a57a89a
def s18_50_5 : List Triple := Classify.Keys.row 6 0x1ab37b48b38a59a67a
def s18_50_6 : List Triple := Classify.Keys.row 6 0x1ab37b48b38a56a79a
def s18_50_7 : List Triple := Classify.Keys.row 6 0x1ab37b48b36a59a78a
def s18_50_8 : List Triple := Classify.Keys.row 6 0x1ab37b48b36a58a79a
def s18_50_9 : List Triple := Classify.Keys.row 6 0x1ab37b48b36a57a89a
def s18_50_10 : List Triple := Classify.Keys.row 6 0x1ab34b78b38a59a67a
def s18_50_11 : List Triple := Classify.Keys.row 6 0x1ab34b78b38a56a79a
def s18_50_12 : List Triple := Classify.Keys.row 6 0x1ab34b78b37a59a68a
def s18_50_13 : List Triple := Classify.Keys.row 6 0x1ab34b78b37a56a89a
def s18_50_14 : List Triple := Classify.Keys.row 6 0x1ab34b78b36a58a79a
def s18_50_15 : List Triple := Classify.Keys.row 6 0x1ab34b78b36a57a89a
def s18_50_16 : List Triple := Classify.Keys.row 6 0x17b3ab48b19a58a67a
def s18_50_17 : List Triple := Classify.Keys.row 6 0x17b3ab48b19a56a78a
def s18_50_18 : List Triple := Classify.Keys.row 6 0x17b3ab48b16a59a78a
def s18_50_19 : List Triple := Classify.Keys.row 6 0x17b3ab48b16a58a79a
def s18_50_20 : List Triple := Classify.Keys.row 6 0x17b3ab48b16a57a89a
def s18_50_21 : List Triple := Classify.Keys.row 6 0x14b38b7ab19a36a58a
def s18_50_22 : List Triple := Classify.Keys.row 6 0x14b38b7ab16a35a89a
def s18_50_23 : List Triple := Classify.Keys.row 6 0x14b38b7ab13a59a68a
def s18_50_24 : List Triple := Classify.Keys.row 6 0x14b38b7ab13a56a89a
def s18_50_25 : List Triple := Classify.Keys.row 3 0x1ab38b47b
def s18_50_26 : List Triple := Classify.Keys.row 3 0x1ab37b48b
def s18_50_27 : List Triple := Classify.Keys.row 3 0x1ab34b78b
def s18_50_28 : List Triple := Classify.Keys.row 3 0x17b3ab48b
def s18_50_29 : List Triple := Classify.Keys.row 3 0x14b38b7ab
def s18_50_30 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_50_0 : List (List Triple) := [s18_50_0,s18_50_1,s18_50_2,s18_50_3,s18_50_4]
private def maps18_50_0 : List Nat := [946151799464134213669697003716612,946151799464134213669697003716611,946151799464134213669697003716610,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_50_1 : List (List Triple) := [s18_50_5,s18_50_6,s18_50_7,s18_50_8,s18_50_9]
private def maps18_50_1 : List Nat := [946151799464134213669697003716612,946151799464134213669697003716611,946151799464134213669697003716610,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_50_2 : List (List Triple) := [s18_50_10,s18_50_11,s18_50_12,s18_50_13,s18_50_14,s18_50_15]
private def maps18_50_2 : List Nat := [946151799464134213669697003716613,946151799464134213669697003716612,946151871999683390547705184124933,946151871999683390547705184124932,946151799464134213669697003716611,946151799464134213669697003716610,946151871999683390547705184124930,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_50_3 : List (List Triple) := [s18_50_16,s18_50_17,s18_50_18,s18_50_19,s18_50_20]
private def maps18_50_3 : List Nat := [946151799464134213669697003716612,946151799464134213669697003716611,946151799464134213669697003716610,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_50_4 : List (List Triple) := [s18_50_21,s18_50_22,s18_50_23,s18_50_24]
private def maps18_50_4 : List Nat := [946151799464134213669697003716611,946151799464134213669697003716610,946151871999683390547705184124930,946151799464134213669697003716609,946151871999683390547705184124929,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_50_5 : List (List Triple) := [s18_50_25,s18_50_26,s18_50_27,s18_50_28,s18_50_29]
private def maps18_50_5 : List Nat := [946013222715799936298399142248448,946013222715799936298399142248452,946013222715799936298399142248449,946151799464134213669697003716612,946013222715799936298399142248451,946013222715799936298399142248450,946151799464134213669697003716611,946151799464134213669697003716610,946151799464134213669697003716609,946151799464134213669697003716608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_0 : allSteps graph18_50.1 kids18_50_0 (starPaths graph18_50.1 s18_50_25 0xb9876543210a 8) maps18_50_0 = true := by decide +kernel
  theorem branch18_50_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_50_0, Remainder graph18_50.1 B m keys) :
      Remainder graph18_50.1 s18_50_25 m keys :=
    reduce 0xb9876543210a 8 maps18_50_0 pass18_50_0 h
  private theorem pass18_50_1 : allSteps graph18_50.1 kids18_50_1 (starPaths graph18_50.1 s18_50_26 0xb9876543210a 8) maps18_50_1 = true := by decide +kernel
  theorem branch18_50_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_50_1, Remainder graph18_50.1 B m keys) :
      Remainder graph18_50.1 s18_50_26 m keys :=
    reduce 0xb9876543210a 8 maps18_50_1 pass18_50_1 h
  private theorem pass18_50_2 : allSteps graph18_50.1 kids18_50_2 (starPaths graph18_50.1 s18_50_27 0xb9876543210a 8) maps18_50_2 = true := by decide +kernel
  theorem branch18_50_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_50_2, Remainder graph18_50.1 B m keys) :
      Remainder graph18_50.1 s18_50_27 m keys :=
    reduce 0xb9876543210a 8 maps18_50_2 pass18_50_2 h
  private theorem pass18_50_3 : allSteps graph18_50.1 kids18_50_3 (starPaths graph18_50.1 s18_50_28 0xb9876543210a 8) maps18_50_3 = true := by decide +kernel
  theorem branch18_50_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_50_3, Remainder graph18_50.1 B m keys) :
      Remainder graph18_50.1 s18_50_28 m keys :=
    reduce 0xb9876543210a 8 maps18_50_3 pass18_50_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_4 : allSteps graph18_50.1 kids18_50_4 (starPaths graph18_50.1 s18_50_29 0xb9876543210a 8) maps18_50_4 = true := by decide +kernel
  theorem branch18_50_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_50_4, Remainder graph18_50.1 B m keys) :
      Remainder graph18_50.1 s18_50_29 m keys :=
    reduce 0xb9876543210a 8 maps18_50_4 pass18_50_4 h
  private theorem pass18_50_5 : allSteps graph18_50.1 kids18_50_5 (starPaths graph18_50.1 s18_50_30 0xa9876543210b 6) maps18_50_5 = true := by decide +kernel
  theorem branch18_50_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_50_5, Remainder graph18_50.1 B m keys) :
      Remainder graph18_50.1 s18_50_30 m keys :=
    reduce 0xa9876543210b 6 maps18_50_5 pass18_50_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_50 : List Nat := [0x8ab79a57847b46936735a34826824516a15913b127089056023014,0x8ab79a57856947b36735a34826824516a14913b127089046023015,0x8ab79a57856947b46836735a24523816a14913b127089034026015,0x8ab79a56748947b37835a34626824516a15913b127069058023014,0x8ab79a56747b46945837835a26823416a15913b127089036025014,0x8ab79a58947b46836735a27825623416a15714913b069045038012,0x8ab79a67858947b35a34625624823716a15714913b069045038012,0x8ab69a57956847b36735a34827824517a14913b126089046023015,0x8ab69a67857947b45635a34825823717a14913b126089036024015,0x8ab67a57948947b37835a34626824519a15613b127069058023014,0x8ab67a57947b46945837835a26823419a15613b127089036025014,0x8ab78967a47b45936835a25624823719a15714613b069058034012,0x8ab79a56947b45837836a26825723416715a14913b089046035012,0x8ab79a57856947b36a34826824523716715a14913b089046035012,0x8ab79a58947b45637836a26825723416715a14913b069048035012,0x8ab79a58947b46836a35727825623416715a14913b069045038012,0x8ab67959a47b45837836a26825723417a15614913b089046035012,0x8ab67959a57847b36a34826824523717a15614913b089046035012,0x8ab67959a56847b36a35734827824517a14913b126089046023015,0x8ab67959a56847b37836a34525724817a14913b126089046023015,0x8ab78959a56747b36a34825824623717a16914513b068049035012,0x8ab78959a47b45636a35734826725817a16913b124068049023015,0x8ab78959a47b46836a35726724523817a15614913b069058034012,0x8ab78959a47b46836a35726725823417a15614913b069045038012,0x8ab78959a47b46836a35726725823417a16914513b056049038012,0x8ab67957a56847b45937836a24823519a14613b127089034026015,0x8ab78957a56947b36a34825824623719a16714513b068049035012,0x8ab69a57947b45837a36827825623416715a14913b089046035012,0x8ab69a57956847b37a34827824523616715a14913b089046035012,0x8ab69a58956747b37a34827824523617915a14613b068049035012,0x8ab69a56747b46845937a35827823417915a13b126089036025014,0x8ab67959a57847b37a35634826824516a14913b127089046023015,0x8ab67959a57847b37a36834525624816a14913b127089046023015,0x8ab67959a57847b45637a34826823516a14913b127089036024015,0x8ab67959a57847b46837a34525623816a14913b127089036024015,0x8ab67959a57847b45637a36824823516a14913b127089034026015,0x8ab67959a57847b46837a35624523816a14913b127089034026015,0x8ab78959a47b45637a36826724823516a15714913b069058034012,0x8ab78959a47b46837a35626724523816a15714913b069058034012,0x8ab78959a47b45637a36826725823416a15714913b069048035012,0x8ab78959a56847b37a34626724523816a15714913b069048035012,0x8ab78959a47b46837a35626725823416a15714913b069045038012,0x8ab78959a56847b37a34626724823516a15714913b069045038012,0x8ab67959a47b45837a36827824623516a15714913b089056034012,0x8ab67959a47b46837a35827824523616a15714913b089056034012,0x8ab67959a47b45837a36827825623416a15714913b089046035012,0x8ab67959a56847b37a34827824523616a15714913b089046035012,0x8ab59a57847b46937a36826724823517916a14513b089056034012,0x8ab67859a47b46937a35825724823617916a14513b089056034012,0x8ab68959a57847b37a34626724823517916a14513b056049038012,0x8ab59a56748947b37a36827824623517916a14513b069058034012,0x8ab67859a48947b37a35625724623817916a14513b069058034012,0x8ab59a56748947b37a36834527824617916a13b125069058023014,0x8ab59a57847b46937a36834526724817916a13b125089056023014,0x8ab59a56747b46945837a36827823517916a13b124089034026015,0x8ab67859a47b46945837a35625723817916a13b124089034026015,0x8ab67957856a47b45937a34826823519a14613b127089036024015,0x8ab67957856a47b45937a36824823519a14613b127089034026015,0x8ab78956a47b45937a36826724823519a15714613b069058034012,0x8ab78956a47b45937a36826725823419a15714613b069048035012,0x8ab67958956a47b37a34827824523619a15714613b068049035012,0x8ab67956a47b46845937a35827823419a15713b126089036025014,0x8ab57956a48947b37a36827824623519a16714513b069058034012,0x8ab57956a48947b37a36834527824619a16713b125069058023014,0x8ab57956a47b46945837a36827823519a16713b124089034026015,0x89a7ab56748b45937836a26824723517915a14613b069058034012,0x89a7ab67848b45936a35725624723817915a14613b069058034012,0x89a7ab57948b45637836a26824723516715a14913b069058034012,0x89a7ab56948b45737836a26725823417915a14613b068049035012,0x89a7ab57856948b36a34726724523817915a14613b068049035012,0x89a7ab57948b45637836a26725823416915a14713b068049035012,0x89a7ab57956848b36a34727824623516715a14913b069045038012,0x7ab69a57956848b38a34727824523616715a14913b089046035012,0x7ab69a58948b45738a36727825623417915a14613b068049035012,0x7ab69a58956748b38a34727824523617915a14613b068049035012,0x7ab69a56848b46745938a35727823417915a13b126089036025014,0x89a7ab67957848b35a34626824523716a15914713b056049038012,0x89a7ab56748b45936835a34727824617916a13b125069058023014,0x89a7ab56748b45937835a34626824717916a13b125069058023014,0x89a7ab56748b47937835a34626824516a15913b127069058023014,0x89a7ab56948b45737835a34626725817916a13b124068049023015,0x7ab78959a48b45638a36726824723516a15714913b069058034012,0x7ab78959a48b46738a35626824523716a15714913b069058034012,0x7ab67959a56848b38a34727824523616a15714913b089046035012,0x7ab67959a57848b38a35634726824516a14913b127089046023015,0x7ab67959a57848b45638a34726823516a14913b127089036024015,0x7ab59a57848b46938a36726824723517916a14513b089056034012,0x7ab67859a48b46938a35725824723617916a14513b089056034012,0x7ab59a57848b46938a36734526824717916a13b125089056023014,0x7ab59a56848b46945738a36727823517916a13b124089034026015,0x7ab67859a48b46945738a35625823717916a13b124089034026015,0x7ab68a58948b47936735a27825623419a15714613b069045038012,0x7ab78968a48b45936735a25624723819a15714613b069058034012,0x7ab78968a48b45936735a25724623819a15614713b069058034012,0x7ab68a57856948b47936735a24523819a14613b127089034026015,0x7ab68a67957848b45935a34724623819a15613b127089036025014,0x7ab68a67957848b45935a34725623819a14613b127089036024015,0x7ab68a57948b46937835a25824723619a16714513b089056034012,0x7ab68958a57948b36a34727824623519a16714513b056049038012,0x7ab67858a56948b47936a35724523819a14613b127089034026015,0x7ab78958a56948b36a34725724623819a16714513b068049035012,0x7ab78958a56948b36a34726724523819a15714613b068049035012,0x7ab58a57948b46937836a34526824719a16713b125089056023014,0x7ab58a56948b47937836a34526825719a16713b124089046023015,0x7ab58a57948b46937836a26824723519a16714513b089056034012,0x7ab58a56948b47937836a26825723419a16714513b089046035012,0x7ab67958a48b45937836a26825723419a15614713b089046035012,0x7ab78956a48b45938a36726824723519a15714613b069058034012,0x7ab67958956a48b38a34727824523619a15714613b068049035012,0x7ab78956a48b45938a35734626824719a16713b125069058023014,0x7ab67958956a48b38a35734627824519a14713b126068049023015,0x7ab67857956a48b46938a34525823719a14713b126089036024015,0x7ab67957856a48b45938a34726823519a14613b127089036024015,0x8ab79a57856a46745937b34826823516914b13a127089036024015,0x8ab79a57856a46745937b36824823516914b13a127089034026015,0x8ab79a56a47845937b36826725823416915714b13a089046035012,0x8ab79a67856a45937b34825824723616915714b13a089046035012,0x8ab79a58956a46737b34827824523616915714b13a068049035012,0x8ab79a58956a47837b34626724523816915714b13a068049035012,0x8ab79a57856a48937b34626824723516715914b13a069045038012,0x8ab79a56a48945737b36827824623516715914b13a069058034012,0x8ab78969a57a45637b34825824723616715914b13a068049035012,0x8ab78969a57a45837b34625624723816715914b13a068049035012,0x8ab69a57a47945837b36827825623416715914b13a089046035012,0x8ab69a57a56847937b34827824523616715914b13a089046035012,0x8ab69a57a47845937b36826725823417915614b13a089046035012,0x8ab69a67857a45937b34825824723617915614b13a089046035012,0x8ab69a58957a46737b34827824523617915614b13a068049035012,0x8ab69a58957a47837b34626724523817915614b13a068049035012,0x8ab69a58957a46737b35634827824517914b13a126068049023015,0x8ab69a67857a45937b35634825824717914b13a126089046023015,0x8ab69a57a56846745937b34827823517914b13a126089036024015,0x8ab67a59a57847937b35634826824516914b13a127089046023015,0x8ab67a59a57847937b36834525624816914b13a127089046023015,0x8ab67a59a57847945637b34826823516914b13a127089036024015,0x8ab67a59a57847946837b34525623816914b13a127089036024015,0x8ab67a59a57847945637b36824823516914b13a127089034026015,0x8ab67a59a57847946837b35624523816914b13a127089034026015,0x8ab78967a59a45637b34825824723616915714b13a068049035012,0x8ab78967a59a45837b34625624723816915714b13a068049035012,0x8ab78967a59a45837b34626824723516915714b13a056049038012,0x8ab78967a59a46837b34525824723616915714b13a056049038012,0x8ab67a59a47945837b36827824623516915714b13a089056034012,0x8ab67a59a47946837b35827824523616915714b13a089056034012,0x8ab67a59a47945837b36827825623416915714b13a089046035012,0x8ab67a59a56847937b34827824523616915714b13a089046035012,0x8ab67a59a57848937b34626824723517915614b13a069045038012,0x8ab67a59a48945737b36827824623517915614b13a069058034012,0x8ab67a59a56846945737b34827823517914b13a126089036024015,0x8ab67a59a56847846937b34525723817914b13a126089036024015,0x8ab67a56947945837b36835a27823419a15714b126089046025013,0x8ab67a58947945637b36835a27823419a15714b126069048025013,0x8ab78967a56845937b35a34624723819a15714b126069048025013,0x8ab78967a56945837b35a34624723819a15714b126068049025013,0x8ab78969a56745837b35a34624723817a15914b126068049025013,0x8ab69a56747945837b36835a27823417a15914b126089046025013,0x8ab79a67848945737b35a34625623816a15914b127069058024013,0x8ab79a67846945737b35a34825823616a15914b127089056024013,0x8ab78967a46845937b35a25624723819a15714b136069058034012,0x8ab67a58947946837b35a27825623419a15714b136069045038012,0x8ab67a57856947937b35a34826824519a14b136127089046023015,0x8ab67a57856947946837b35a24523819a14b136127089034026015,0x8ab67a57956847846937b35a24523819a14b136127089034026015,0x8ab59a57847946837b36a34526723817a16914b125089056024013,0x8ab67957a47845937b36a35826823419a15614b127089046025013,0x8ab78957a46745937b36a35826823419a15614b127069048025013,0x8ab78957a46745937b36a34826823519a15614b127069058024013,0x8ab67858957a47937b36a34524623819a15614b127069048025013,0x8ab67958957a47837b36a34524623819a15614b127068049025013,0x8ab79a58956747837b36a34524623816915a14b127068049025013,0x8ab79a56747845937b36a35826823416915a14b127089046025013,0x8ab57a56947946837b36a35827824519a16714b123089034026015,0x8ab59a56747946837b36a35827824517a16914b123089034026015,0x8ab67859a47945637b36a35825724817a16914b123089034026015,0x8ab59a57847946837b36a26724523817a16914b135089056034012,0x8ab67859a47945837b36a25724623817a16914b135089056034012,0x8ab78959a46745837b36a26825723417a16914b135056049038012,0x8ab78959a46845737b36a26725823417a16914b135056049038012,0x8ab78957a46845937b36a25624723819a16714b135069058034012,0x8ab58957a47946837b36a27825623419a16714b135069045038012,0x89a7ab56a47946838b35727824523616715914b13a069058034012,0x89a7ab57856a47938b34626824523716715914b13a069048035012,0x7ab78969a58a45638b34725724823616715914b13a068049035012,0x7ab78969a58a45738b34625624823716715914b13a068049035012,0x7ab69a58a47845938b36726825723417915614b13a089046035012,0x7ab69a67858a45938b34725724823617915614b13a089046035012,0x7ab69a67858a45938b35634725724817914b13a126089046023015,0x7ab69a58a56746845938b34727823517914b13a126089036024015,0x7ab68a59a47945838b36727824623516915714b13a089056034012,0x7ab68a59a47945838b36727825623416915714b13a089046035012,0x7ab68a59a57847938b36734525624816914b13a127089046023015,0x7ab68a59a57847945638b36724823516914b13a127089034026015,0x7ab68a59a48945738b36727824623517915614b13a069058034012,0x7ab68a59a48946738b35727824523617915614b13a069058034012,0x7ab68a59a56746945838b34727823517914b13a126089036024015,0x7ab68a59a56747846938b34525823717914b13a126089036024015,0x89a7ab56746845938b35a34727823617916a14b125069058024013,0x89a7ab56747845938b35a34626823717916a14b125069058024013,0x89a7ab67957845638b35a34724823616a15914b127068049025013,0x89a7ab57847945638b36735a26823416a15914b127069048025013,0x89a7ab56747946838b35a27824523616a15914b137069058034012,0x89a7ab67847945638b35a25724823616a15914b137069058034012,0x7ab78968a46745938b35a25624823719a15714b136069058034012,0x7ab68a57948946738b35a27824523619a15614b137069058034012,0x7ab78968a46745938b35a25724823619a15614b137069058034012,0x7ab68a57946945838b35a34727823619a16714b125089056024013,0x7ab68a57948945638b35a34727823619a16714b125069058024013,0x7ab68a56947945838b36735a27823419a15714b126089046025013,0x7ab68a58947945638b36735a27823419a15714b126069048025013,0x7ab68a67957845938b35a34724823619a15614b127089046025013,0x7ab68a67957845938b35a34725624819a14b136127089046023015,0x7ab68a57946945838b35a34727825619a16714b123089036024015,0x89a7ab56746845938b36a34727823517915a14b126069058024013,0x89a7ab56846745938b36a35727823417915a14b126069048025013,0x89a7ab56946745838b36a35727823417915a14b126068049025013,0x89a7ab57856946738b36a34524823717915a14b126068049025013,0x89a7ab57946745838b36a27825623416915a14b137068049035012,0x89a7ab57947845638b36a26725823416915a14b137068049035012,0x7ab58a57947846938b36a26824523719a16714b135089056034012,0x7ab67958a47845938b36a26825723419a15614b137089046035012,0x7ab78958a46745938b36a26825723419a15614b137069048035012,0x7ab58a57947846938b36a34526823719a16714b125089056024013,0x7ab67858a56947938b36a34524823719a15714b126089046025013,0x7ab78958a56946738b36a34524823719a15714b126068049025013,0x7ab67958a47845938b36a35726823419a15614b127089046025013,0x7ab78958a46745938b36a35726823419a15614b127069048025013,0x7ab67858a56947938b36a34525724819a14b137126089046023015,0x7ab58a56947946838b36a35727824519a16714b123089034026015,0x79a78b58a4894673ab35626825723416a15914b137069045038012,0x79a78b58a5674893ab34626824723516a15914b137069045038012,0x79a78b58a4694573ab36826724823516a15914b137089056034012,0x79a78b68958a4573ab34626724823516a15914b137056049038012,0x79a78b68958a4673ab34525724823616a15914b137056049038012,0x79a78b58a4694573ab36734826823516a15914b127089056024013,0x78b69a58a5674793ab34826824523717a15914b136089046035012,0x78b69a58a5674793ab36834524823717a15914b126089046025013,0x78b67a58a5694793ab36834524823719a15714b126089046025013,0x78b67a58a5694793ab36834525724819a14b137126089046023015,0x78b67a58a5694794683ab34525723819a14b137126089036024015,0x78b67a58a5694793ab34826824523719a15714b136089046035012,0x78b67a58a5694793ab35734826824519a14b136127089046023015,0x78b67a58a5694794683ab35724523819a14b136127089034026015,0x78b67a58a5794893ab34626824723519a15614b137069045038012,0x79a78b68a5674593ab34825824723616915a14b137089046035012,0x79a78b68a5674593ab35834724823616915a14b127089046025013,0x78b68a59a4794583ab36725724623817a16914b135089056034012,0x78b68a59a4794583ab35734626723817a16914b125089056024013,0x78b68a59a4794563ab35734826725817a16914b123089036024015,0x78b68a59a4794563ab36735825724817a16914b123089034026015,0x78b68a58957a4793ab34626724523819a15614b137069048035012,0x78b68a58957a4793ab34625624823719a16714b135069045038012,0x78b68a58957a4793ab34626724823519a15614b137069045038012,0x78b68a58957a4793ab36734524623819a15614b127069048025013,0x78b68a67957a4593ab35834724823619a15614b127089046025013,0x78b68a67957a4593ab35834725624819a14b136127089046023015,0x78b68a67957a4593ab34825824723619a15614b137089046035012,0x78b68a67957a4593ab35634825824719a14b137126089046023015,0x89a78b67a5794563ab35834724823616915a14b127068049025013,0x89a78b67a5794583ab35634724623816915a14b127068049025013,0x89a78b67a5794563ab34825824723616915a14b137068049035012,0x89a78b67a5794583ab34625624723816915a14b137068049035012,0x89a78b67a4684593ab35725624723817915a14b136069058034012,0x89a78b67a5684593ab34725724623817915a14b136069048035012,0x89a78b67a5694573ab34825824623717915a14b136068049035012,0x89a78b67a5694583ab34725724623817915a14b136068049035012,0x89a78b67a4684593ab35634725723817915a14b126069058024013,0x89a78b67a5684593ab35734624723817915a14b126069048025013,0x89a78b67a5694573ab35834624823717915a14b126068049025013,0x89a78b67a5694583ab35734624723817915a14b126068049025013,0x89a78b67957a4563ab35834724823616a15914b127068049025013,0x89a78b67957a4583ab35634724623816a15914b127068049025013,0x89a78b57a4794563ab36734826823516a15914b127069058024013,0x89a78b57a4794683ab36734525623816a15914b127069058024013,0x89a78b57a4794563ab36735826823416a15914b127069048025013,0x89a78b57a5684793ab36734524623816a15914b127069048025013,0x89a78b67957a4563ab34825824723616a15914b137068049035012,0x89a78b67957a4583ab34625624723816a15914b137068049035012,0x89a78b67957a4583ab34626824723516a15914b137056049038012,0x89a78b67957a4683ab34525824723616a15914b137056049038012,0x89a78b57a4794563ab36826724823516a15914b137069058034012,0x89a78b57a4794683ab35626724523816a15914b137069058034012,0x89a78b57a4794563ab36826725823416a15914b137069048035012,0x89a78b57a5684793ab34626724523816a15914b137069048035012,0x89a78b57a4794683ab35626725823416a15914b137069045038012,0x89a78b57a5684793ab34626724823516a15914b137069045038012,0x89a78b57a4674593ab36825624823717916a14b135069058034012,0x89a78b57a4684593ab36725624723817916a14b135069058034012,0x89a78b57a4674593ab35634826823717916a14b125069058024013,0x89a78b57a4684593ab35634726723817916a14b125069058024013,0x89a78b67956a4573ab34825824623717a15914b136068049035012,0x89a78b67956a4583ab34725724623817a15914b136068049035012,0x89a78b67956a4573ab35834624823717a15914b126068049025013,0x89a78b67956a4583ab35734624723817a15914b126068049025013,0x89a78b56a4794683ab35726724523817a15914b136069058034012,0x89a78b56a4794683ab35726725823417a15914b136069045038012,0x89a78b56a4794683ab36734525723817a15914b126069058024013,0x8ab79a56a47845936835734b26725817b16913a124089046023015,0x8ab79a56a48946736835734b27824517b15913a126069058023014,0x8ab79a56a47845936735834b26825717b16913a124089046023015,0x8ab79a58956a46737834b25724823617b16914513a068049035012,0x8ab79a58956a47836734b25724623817b16914513a068049035012,0x8ab79a67856a46945735834b24823717b15913a126089036025014,0x8ab79a67856a46945835734b24723817b15913a126089036025014,0x8ab79a57856a48936734b26824723517b15914613a069045038012,0x8ab79a67856a48935734b25824723617b15914613a069045038012,0x8ab69a67857a47945635834b24823717b15913a126089036025014,0x8ab78969a57a45836734b25624723817b15914613a068049035012,0x8ab67a59a56847937834b25724823617b16914513a089046035012,0x8ab67a59a57847936834b25624823717b16914513a089046035012,0x8ab67a59a47945836835734b27824617b16913a125089056023014,0x8ab67a59a47945836835734b27825617b16913a124089046023015,0x8ab67a59a47945837835634b26825717b16913a124089046023015,0x8ab78967a59a45736834b25824623717b15614913a069048035012,0x8ab78967a59a46835734b25824723617b15614913a069045038012,0x8ab78967a59a46835734b25824723617b16914513a056049038012,0x8ab79a56747845936a35834b26823717b16915a124089046025013,0x8ab79a56847845936a35734b26723817b16915a124089046025013,0x8ab79a58947845636a35734b26723817b16915a124068049025013,0x8ab79a67856945736a35834b24823717b15a149126089046025013,0x8ab79a67856945836a35734b24723817b15a149126089046025013,0x8ab79a67858945636a35734b24723817b15a149126069048025013,0x8ab69a57956847837a34b26724523817b15a149136089046035012,0x8ab69a67857945837a34b25624723817b15a149136089046035012,0x8ab69a67857945837a35634b24723817b15a149126089046025013,0x8ab79a56746945837835a34b26824717b16a159123089036025014,0x8ab79a56846945737835a34b26724817b16a159123089036025014,0x8ab79a56946745837835a34b26825717b16a149123089036024015,0x8ab79a56946845737835a34b26725817b16a149123089036024015,0x8ab78959a56746837a34b25824723617b16a149135069045038012,0x8ab78959a56846737a34b25724823617b16a149135069045038012,0x8ab78959a46845737a35634b26723817b16a149125069058024013,0x8ab67959a46845737a35834b27823617b16a149125089056024013,0x8ab67959a46845737a35834b27825617b16a149123089036024015,0x8ab67959a47845637a35834b26825717b16a149123089036024015,0x8ab67a57856947936835a34b24823719a17b145126089046025013,0x8ab67a57946945837835a34b26824719a17b136125089056023014,0x8ab67a57948945637835a34b26824719a17b136125069058023014,0x8ab67a57946945837835a34b26824719a17b156123089036025014,0x8ab67a56947945837835a34b26825719a17b136124089046023015,0x8ab67a56947945837835a34b26825719a17b146123089036024015,0x8ab67957a47845936a35834b26823719a17b156124089046025013,0x8ab78957a46745936a35834b26823719a17b156124069048025013,0x8ab67957a47845936a35834b26823719a17b146125089056024013,0x8ab67857a56947936a35834b24823719a17b145126089046025013,0x8ab78957a56946736a35834b24823719a17b145126068049025013,0x8ab67858957a47936a34b25624823719a17b146135069045038012,0x8ab67958957a47836a34b26824523719a17b146135056049038012,0x8ab67958956a47837a34b25724623819a17b145136068049035012,0x8ab57956a48946737a36834b27823519a17b145126069058024013,0x8ab57956a48946737a36834b27824519a17b135126069058023014,0x8ab78956a46745937a36834b25724819a17b135126069058023014,0x8ab67858956a47937a34b25724623819a17b145136069048035012,0x8ab67857956a48937a34b25824723619a17b146135069045038012,0x8ab67858956a47937a34b25724823619a17b146135069045038012,0x8ab67957856a46845937a34b24723819a17b135126089036025014,0x8ab67956a47845937a35834b26825719a17b136124089046023015,0x8ab67956a47845937a35834b26825719a17b146123089036024015,0x8ab67857956a46945837a34b24723819a17b135126089036025014,0x89a67a57948b4563ab37826824723517b15a149136069058034012,0x79a68a56948b4573ab37826725823417b15a149136089046035012,0x78a69a57956848b3ab34726724523817b15a149136089046035012,0x79a68a57856948b3ab34726724523817b15a149136089046035012,0x79a68a58948b4673ab35727825623417b15a149136069045038012,0x79a68a58956748b3ab34727824623517b15a149136069045038012,0x89a67a57956848b3ab34727824623517b15a149136069045038012,0x89a67a57948b4563ab36834727823517b15a149126069058024013,0x79a68a56948b4573ab36735827823417b15a149126089046025013,0x78a69a57956848b3ab36734524723817b15a149126089046025013,0x79a68a57856948b3ab36734524723817b15a149126089046025013,0x89a67a57948b4563ab37825824723617b16915a134068049035012,0x89a67a57948b4563ab35834727823617b16915a124068049025013,0x79a68a56748b4593ab37825824723617b16915a134089046035012,0x79a68a57848b4593ab36725624723817b16915a134089046035012,0x79a68a56748b4593ab35834727823617b16915a124089046025013,0x79a68a57848b4593ab35634726723817b16915a124089046025013,0x79a68a56748b4593ab35834727824617b16915a123089036025014,0x78a67959a48b4573ab36825824623717b16a149135089056034012,0x78a67959a48b4573ab35834626823717b16a149125089056024013,0x79a58a56948b4673ab37834526825717b16a149123089036024015,0x78a67959a48b4563ab35834726825717b16a149123089036024015,0x79a58a56948b4673ab36835727824517b16a149123089034026015,0x78a67959a48b4563ab36835725824717b16a149123089034026015,0x89a67957a48b4563ab37825824723617b16a159134068049035012,0x89a67957a48b4563ab35834727823617b16a159124068049025013,0x89a57a56848b4793ab36727824623517b16a159134069045038012,0x89a67857a48b4793ab35625824623717b16a159134069045038012,0x79a68958a48b4573ab36727824623517b16a159134056049038012,0x79a68958a48b4673ab35727824523617b16a159134056049038012,0x79a58a56748b4693ab37834526824717b16a159123089036025014,0x78a58956a48b4793ab36726825723419a17b146135069045038012,0x78a67958956a48b3ab35734624723819a17b145126068049025013,0x78a67958956a48b3ab34725724623819a17b145136068049035012,0x78a67956a48b4593ab36835725824719a17b134126089046023015,0x78a67956a48b4593ab36835725824719a17b146123089034026015,0x78a67956a48b4593ab35834726825719a17b136124089046023015,0x78a67956a48b4593ab35834726825719a17b146123089036024015,0x68a67958957a48b3ab34727824523619a17b146135056049038012,0x68a67957a48b4593ab35834727823619a17b146125089056024013,0x68a67957a48b4593ab35834727823619a17b156124089046025013,0x68a67957a48b4593ab35834727824619a17b136125089056023014,0x68a67957a48b4593ab35834727825619a17b136124089046023015,0x68a67957a48b4593ab35834727824619a17b156123089036025014,0x68a67957a48b4593ab35834727825619a17b146123089036024015,0x68a58957a48b4793ab36727824623519a17b156134069045038012,0x68a58957a48b4793ab36727825623419a17b146135069045038012,0x68a57a56948b4793ab36735827823419a17b145126089046025013,0x68a57a56948b4793ab36735827824519a17b134126089046023015,0x68a57a56948b4793ab36735827824519a17b146123089034026015,0x68a67957a48b4593ab37825824723619a17b146135089056034012,0x68a67957a48b4593ab37825824723619a17b156134089046035012,0x68a67957a48b4593ab37835625824719a17b134126089046023015,0x68a67957a48b4593ab37835625824719a17b146123089034026015,0x68a57a56948b4793ab37826725823419a17b145136089046035012,0x68a57a56948b4793ab37834526725819a17b136124089046023015,0x68a57a56948b4793ab37834526725819a17b146123089036024015,0x78968a57a48b4593ab36725624723819a17b146135069058034012,0x78968a57a48b4593ab35634726723819a17b146125069058024013,0x68967a58a57948b3ab34727824523619a17b146135056049038012,0x67a58a56948b4793ab36835727823419a17b145126089046025013,0x67a58a56948b4793ab36835727824519a17b134126089046023015,0x67a58a56948b4793ab36835727824519a17b146123089034026015,0x67a58a57948b4693ab37834526824719a17b136125089056023014,0x67a58a57948b4693ab37834526824719a17b156123089036025014,0x67a58a56948b4793ab37826825723419a17b145136089046035012,0x67a58a56948b4793ab37834526825719a17b136124089046023015,0x67a58a56948b4793ab37834526825719a17b146123089036024015,0x78967a58a56948b3ab34725724623819a17b145136068049035012,0x78967a58a56948b3ab35734624723819a17b145126068049025013,0x89a78b67a57946835a34b2582472361ab156149137069045038012,0x89a78b67a57946835a34b2582472361ab169145137056049038012,0x89a78b67a47945636835a34b2572481ab159137126069058023014,0x89a78b67a56847935a34b2572482361ab159146137069045038012,0x79a78b68a58946735a34b2562482371ab157149136069045038012,0x79a78b68a58946735a34b2572482361ab156149137069045038012,0x79a78b68a58946735a34b2572482361ab169145137056049038012,0x79a78b68a56748935a34b2582462371ab159147136069045038012,0x79a78b68a56748935a34b2582472361ab159146137069045038012,0x79a78b68a48945636735a34b2572381ab159147126069058024013,0x79a78b68a48945736735a34b2562381ab159146127069058024013,0x79a78b68a56945836735a34b2472381ab157149126089046025013,0x79a78b68a58945636735a34b2472381ab157149126069048025013,0x79a78b68a58945736735a34b2462381ab156149127069048025013,0x79a78b68a56946745835a34b2572381ab149137126089036024015,0x79a78b68a56746945835a34b2472381ab159137126089036025014,0x89a78b67957a45836a34b2562472381ab159146137068049035012,0x89a78b57a56847936a34b2672452381ab159146137069048035012,0x89a78b57a56847936a34b2672482351ab159146137069045038012,0x89a78b57a46745936a35834b2682371ab179156124069048025013,0x89a78b57a47945636a35834b2682371ab167159124069048025013,0x89a78b57a56946736a35834b2482371ab179145126068049025013,0x89a78b67957a45636a35834b2482371ab159147126068049025013,0x79a78b58a56748936a34b2682472351ab159146137069045038012,0x79a78b58a46845936a35734b2672381ab169147125089056024013,0x89a78b67956a45737a35834b2482361ab159146127068049025013,0x89a78b67956a45837a34b2572462381ab159147136068049035012,0x89a78b57956a46737a35834b2482361ab169145127068049025013,0x89a78b57956a46837a34b2582472361ab167149135069045038012,0x89a78b56a46745937a36834b2572481ab179135126069058023014,0x78b69a58a56746845937a34b2472381ab179135126089036025014,0x78b68a59a47945837a35634b2672381ab169157124089046025013,0x78b68a67959a45837a35634b2472381ab157149126089046025013,0x78b68a67959a45837a34b2562472381ab157149136089046035012,0x78b68a59a56746945837a34b2472381ab179135126089036025014,0x78b68a59a56747945837a34b2462381ab169135127089036025014,0x78b68a59a56747937a35834b2482361ab169145127089046025013,0x78b68a67959a45737a35834b2482361ab156149127089046025013,0x78b68a59a46945737a35834b2672481ab179136125089056023014,0x78b68a67959a45737a35834b2562481ab149136127089046023015,0x78b68a59a46945737a35834b2672481ab179156123089036025014,0x78b68a59a47945637a35834b2672481ab169157123089036025014,0x78b68a59a48945737a35634b2672381ab179146125069058024013,0x78b68a59a48946737a35634b2572381ab179145126069058024013,0x78b68a59a56748937a34b2582472361ab179146135069045038012,0x79a78b56a48945738a36734b2682351ab159146127069058024013,0x79a78b58956a46738a35734b2482361ab169145127068049025013,0x79a78b56a48946738a35734b2682451ab159136127069058023014,0x79a78b58956a46738a34b2682452371ab157149136069048035012,0x79a78b58956a46738a34b2572482361ab169145137068049035012,0x79a78b56a46845938a35734b2672581ab169147123089036024015,0x79a78b56a46945838a35734b2682471ab167159123089036025014,0x78b69a58957a46738a35634b2482371ab179145126068049025013,0x78b69a58957a46738a34b2562482371ab179145136068049035012,0x78b69a57a56846745938a34b2482371ab179135126089036025014,0x78b69a57a47945838a35634b2682371ab167159124089046025013,0x78b67a59a48945738a35634b2682371ab179146125069058024013,0x78b67a59a56846945738a34b2482371ab179135126089036025014,0x78b67a59a46945838a35734b2682471ab179136125089056023014,0x78b67a59a48945638a35734b2682471ab179136125069058023014,0x78b67a59a46945838a35734b2682471ab179156123089036025014,0x78b67a59a47945838a35634b2682371ab169157124089046025013,0x78b67a59a47945838a35634b2682571ab169137124089046023015,0x78b67a59a56847938a34b2572482361ab169145137089046035012,0x78b67a59a47946838a35734b2582361ab169145127089056024013,0x78b67a59a56847938a35734b2482361ab169145127089046025013,0x79a68a58948b46737b35a2782452361ab169157134056049038012,0x79a68a58948b46737b35a2782562341ab157149136069045038012,0x79a68a57848b45937b35a3462672381ab169147125089056024013,0x78a69a58948b45737b35a3462672381ab179156124068049025013,0x78a69a58956748b37b35a3462472381ab179145126068049025013,0x89a67a57856948b37b35a3462472381ab179145126068049025013,0x78a69a56848b46745937b35a2572381ab179136124089034026015,0x78a69a57956848b46737b35a2452381ab149136127089034026015,0x79a68a57856948b46737b35a2452381ab149136127089034026015,0x78a69a56848b46745937b35a2572381ab179134126089036024015,0x79a68a57848b46745937b35a2562381ab169134127089036024015,0x78a69a56748b45937b36835a2582471ab179134126089046023015,0x78a69a56748b45937b36835a2582471ab179146123089034026015,0x78a69a57948b45637b36835a2582471ab167149123089034026015,0x89a57a56848b47937b36a2782462351ab167159134069045038012,0x78a68959a48b45737b36a2672582341ab179146135056049038012,0x89a67857a48b47937b36a3452562381ab159146127069058024013,0x78a59a56848b47937b36a3452672381ab169157124089046025013,0x78a67959a56848b37b36a3452472381ab157149126089046025013,0x79a67858a56948b37b36a3452472381ab157149126089046025013,0x79a67858a48b45937b36a2572462381ab169147135089056034012,0x89a67857a48b45937b36a2562472381ab179146135069058034012,0x78a59a56848b47937b36a2672452381ab169157134089046035012,0x79a67858a48b45937b36a2562472381ab169157134089046035012,0x89a57a56948b46737b36a3582782341ab179145126068049025013,0x89a67957a48b45637b36a3582782341ab159147126068049025013,0x89a57a56948b46737b36a3582782451ab179134126068049023015,0x78a59a56748b47937b36a3582682341ab169145127089046025013,0x78a67959a48b45737b36a3582682341ab156149127089046025013,0x78a59a56748b47937b36a3582682451ab169134127089046023015,0x79a58956a48b46738a37b2782452361ab169157134068049035012,0x79a58956a48b46738a37b3452782361ab169157124068049025013,0x79a57856a48b46745938a37b2682341ab169135127089036025014,0x79a57856a48b46745938a37b2682351ab169134127089036024015,0x79a57856a48b46938a37b3452682471ab167159123089036025014,0x79a67856a48b45938a37b2582472361ab169157134089046035012,0x69a57a56848b47938a37b2782452361ab167159134089046035012,0x69a57a56848b47938a37b3452782361ab167159124089046025013,0x69a57a56848b47938a37b3452782461ab167159123089036025014,0x69a58957a48b46738a37b2782452361ab179156134068049035012,0x69a58957a48b46738a37b2782562341ab179145136068049035012,0x69a58957a48b46738a37b3452782361ab179156124068049025013,0x69a58957a48b46738a37b3562782341ab179145126068049025013,0x69a58957a48b46738a37b3452782561ab179136124068049023015,0x69a58957a48b46738a37b3562782451ab179134126068049023015,0x69a57a56848b46745938a37b2782341ab179135126089036025014,0x69a57a56848b46745938a37b2782351ab179134126089036024015,0x69a57a56848b46745938a37b2782351ab179136124089034026015,0x69a67857a48b45938a37b2582472361ab179146135089056034012,0x69a67857a48b45938a37b2582472361ab179156134089046035012,0x69a67857a48b45938a37b3562582471ab179134126089046023015,0x69a67857a48b45938a37b3562582471ab179146123089034026015,0x78969a57a48b45638a37b2582472361ab167159134068049035012,0x78969a57a48b45638a37b2672582341ab159147136068049035012,0x67a59a56848b47938a37b2782452361ab169157134089046035012,0x67a59a56848b47938a37b3452782361ab169157124089046025013,0x67a59a56848b47938a37b3452782461ab169157123089036025014,0x67a59a56848b46945738a37b2782341ab179135126089036025014,0x67a59a56848b46945738a37b2782351ab179134126089036024015,0x67a59a56848b46945738a37b2782351ab179136124089034026015,0x67a59a57848b47938a37b3462682351ab169145127089056024013,0x67a59a57848b47938a37b3562682341ab169145127089046025013,0x67a59a57848b47938a37b3462682451ab169135127089056023014,0x67a59a57848b47945638a37b2682341ab169135127089036025014,0x67a59a57848b47938a37b3562682451ab169134127089046023015,0x67a59a57848b47945638a37b2682351ab169134127089036024015,0x67a59a57848b46938a37b3452682471ab179136125089056023014,0x67a59a57848b46938a37b3452682471ab179156123089036025014,0x78967a59a48b45638a37b2682472351ab157149136069058034012,0x78967a59a48b45738a37b3462682351ab156149127069058024013,0x78967a59a48b45638a37b2582472361ab169157134068049035012,0x89a67a57947b45838b35a3462782561ab169137124068049023015,0x79a68a57847b45938b35a3462672481ab169137125089056023014,0x79a68a56748947b38b35a3462782451ab159137126069058023014,0x79a68a56748947b38b35a2782452361ab159146137069058034012,0x89a67a57947b46838b35a2782452361ab156149137069058034012,0x79a68a56747b46945838b35a2782341ab159137126089036025014,0x89a67a57847b45938b35a3462682371ab179156124069048025013,0x78a69a57947b45838b35a3462682371ab167149125089056024013,0x78a69a58956747b38b35a3462482371ab179145126068049025013,0x89a67a57856947b38b35a3462482371ab179145126068049025013,0x78a69a56747b46845938b35a2582371ab179136124089034026015,0x78a69a56747b46845938b35a2582371ab179134126089036024015,0x79a68a57847b45938b36735a2562481ab169134127089046023015,0x79a68a56947b45838b36735a2782341ab157149126089046025013,0x79a68a58947b45638b36735a2782341ab157149126069048025013,0x78a69a57947b45838b36735a2682341ab156149127089046025013,0x78a69a56847b45938b36735a2572481ab179134126089046023015,0x78a69a56847b45938b36735a2572481ab179146123089034026015,0x78a67959a56847b38b36a3452572481ab149137126089046023015,0x79a67858a56947b38b36a3452572481ab149137126089046023015,0x79a58a56747b46845938b36a2782351ab169137124089034026015,0x78a67959a47b45838b36a2682572341ab156149137089046035012,0x89a67957a47b45838b36a2782562341ab159146137068049035012,0x78a59a56748947b38b36a3452682371ab179146125069058024013,0x78a67959a56847b38b36a3452482371ab157149126089046025013,0x79a67858a56947b38b36a3452482371ab157149126089046025013,0x78a59a56748947b38b36a2682452371ab179146135069058034012,0x89a67857a47b45938b36a2562482371ab179146135069058034012,0x79a67858a47b45938b36a2562482371ab169157134089046035012,0x89a67857a47b45938b36a2582462371ab179156134069048035012,0x79a67858a47b45938b36a3572562481ab169134127089046023015,0x79a58a56947b46838b36a3572782451ab167149123089034026015,0x78a67959a47b45838b36a3572682341ab156149127089046025013,0x89a57956a47b46838b37a2782452361ab167149135069058034012,0x89a57956a47b46838b37a3452782361ab167149125069058024013,0x89a67957856a47b38b37a3452482361ab159146127068049025013,0x89a67856a47b45938b37a2572482361ab179146135069058034012,0x89a67856a47b45938b37a3462572481ab179135126069058023014,0x69a58a57947b46838b37a2782452361ab167149135089056034012,0x69a58a57947b46838b37a3452782361ab167149125089056024013,0x69a58a57947b46838b37a3452782561ab167149123089036024015,0x69a58a57947b46838b37a3562782451ab167149123089034026015,0x69a58a56747b46845938b37a2782341ab179135126089036025014,0x69a58a56747b46845938b37a2782351ab179134126089036024015,0x69a58a56747b46845938b37a2782351ab179136124089034026015,0x69a67858a57947b38b37a3452482361ab156149127089046025013,0x69a67858a57947b38b37a3452562481ab149136127089046023015,0x69a67858a57947b45638b37a2482351ab149136127089034026015,0x69a67858a47b45938b37a2572482361ab179146135089056034012,0x69a67858a47b45938b37a2572482361ab179156134089046035012,0x69a67858a47b45938b37a3562572481ab179134126089046023015,0x69a67858a47b45938b37a3562572481ab179146123089034026015,0x78969a58a47b45638b37a2572482361ab167159134068049035012,0x78969a58a56747b38b37a3452482361ab159146127068049025013,0x68a67959a47b45838b37a2782562341ab157149136089046035012,0x68a67959a47b45838b37a3562782341ab157149126089046025013,0x68a59a56748947b38b37a2782452361ab179146135069058034012,0x68a59a56748947b38b37a2782462351ab179145136069058034012,0x68a59a56748947b38b37a3452782361ab179146125069058024013,0x68a59a56748947b38b37a3462782351ab179145126069058024013,0x68a59a56748947b38b37a3452782461ab179136125069058023014,0x68a59a56748947b38b37a3462782451ab179135126069058023014,0x68a59a56747b46945838b37a2782341ab179135126089036025014,0x68a59a56747b46945838b37a2782351ab179134126089036024015,0x68a59a56747b46945838b37a2782351ab179136124089034026015,0x68a67959a57847b38b37a3452482361ab156149127089046025013,0x68a67959a57847b38b37a3452562481ab149136127089046023015,0x68a67959a57847b45638b37a2482351ab149136127089034026015,0x68a59a57847b46938b37a3452672481ab179136125089056023014,0x68a59a57847b46938b37a3452672481ab179156123089036025014,0x78968a59a47b45638b37a2672582341ab157149136069048035012,0x78968a59a47b45638b37a2572482361ab167149135069058034012,0x78968a59a47b45638b37a2672482351ab157149136069058034012]
theorem sub18_50 : reps18_50 ⊆ reps18_50 := fun _ h => h
private def u18_50_0x0 := Classify.Keys.row 7 0x1ab38b47b37a59a68a278
private def u18_50_0x0x0 := Classify.Keys.row 8 0x1ab38b47b37a59a68a278179
private def u18_50_0x0x1 := Classify.Keys.row 8 0x1ab38b47b37a59a68a278679
private def u18_50_0x1 := Classify.Keys.row 7 0x1ab38b47b37a59a68a578
private def u18_50_0x1x0 := Classify.Keys.row 8 0x1ab38b47b37a59a68a578179
private def u18_50_0x1x1 := Classify.Keys.row 8 0x1ab38b47b37a59a68a578679
private def u18_50_0x2 := Classify.Keys.row 7 0x1ab38b47b37a59a68a789
private def u18_50_0x2x0 := Classify.Keys.row 8 0x1ab38b47b37a59a68a789127
private def u18_50_0x2x1 := Classify.Keys.row 8 0x1ab38b47b37a59a68a789157
private def u18_50_0x2x2 := Classify.Keys.row 8 0x1ab38b47b37a59a68a789167
private def u18_50_1x0 := Classify.Keys.row 7 0x1ab38b47b37a56a89a278
private def u18_50_1x1 := Classify.Keys.row 7 0x1ab38b47b37a56a89a578
private def u18_50_1x2 := Classify.Keys.row 7 0x1ab38b47b37a56a89a678
private def u18_50_2x0 := Classify.Keys.row 7 0x1ab38b47b36a59a78a179
private def u18_50_2x1 := Classify.Keys.row 7 0x1ab38b47b36a59a78a679
private def u18_50_3x0 := Classify.Keys.row 7 0x1ab38b47b36a58a79a278
private def u18_50_3x1 := Classify.Keys.row 7 0x1ab38b47b36a58a79a678
private def u18_50_5x0 := Classify.Keys.row 7 0x1ab37b48b38a59a67a278
private def u18_50_5x0x0 := Classify.Keys.row 8 0x1ab37b48b38a59a67a278179
private def u18_50_5x0x1 := Classify.Keys.row 8 0x1ab37b48b38a59a67a278479
private def u18_50_5x1 := Classify.Keys.row 7 0x1ab37b48b38a59a67a578
private def u18_50_5x1x0 := Classify.Keys.row 8 0x1ab37b48b38a59a67a578179
private def u18_50_5x1x1 := Classify.Keys.row 8 0x1ab37b48b38a59a67a578479
private def u18_50_5x2 := Classify.Keys.row 7 0x1ab37b48b38a59a67a789
private def u18_50_5x2x0 := Classify.Keys.row 8 0x1ab37b48b38a59a67a789127
private def u18_50_5x2x1 := Classify.Keys.row 8 0x1ab37b48b38a59a67a789147
private def u18_50_5x2x2 := Classify.Keys.row 8 0x1ab37b48b38a59a67a789157
private def u18_50_6x0 := Classify.Keys.row 7 0x1ab37b48b38a56a79a278
private def u18_50_6x1 := Classify.Keys.row 7 0x1ab37b48b38a56a79a578
private def u18_50_6x2 := Classify.Keys.row 7 0x1ab37b48b38a56a79a678
private def u18_50_7x0 := Classify.Keys.row 7 0x1ab37b48b36a59a78a089
private def u18_50_7x1 := Classify.Keys.row 7 0x1ab37b48b36a59a78a689
private def u18_50_9x0 := Classify.Keys.row 7 0x1ab37b48b36a57a89a278
private def u18_50_9x1 := Classify.Keys.row 7 0x1ab37b48b36a57a89a678
private def u18_50_10x0 := Classify.Keys.row 7 0x1ab34b78b38a59a67a179
private def u18_50_10x1 := Classify.Keys.row 7 0x1ab34b78b38a59a67a479
private def u18_50_11x0 := Classify.Keys.row 7 0x1ab34b78b38a56a79a137
private def u18_50_11x1 := Classify.Keys.row 7 0x1ab34b78b38a56a79a237
private def u18_50_11x2 := Classify.Keys.row 7 0x1ab34b78b38a56a79a357
private def u18_50_11x2x0 := Classify.Keys.row 8 0x1ab34b78b38a56a79a357013
private def u18_50_11x2x1 := Classify.Keys.row 8 0x1ab34b78b38a56a79a357023
private def u18_50_11x2x2 := Classify.Keys.row 8 0x1ab34b78b38a56a79a357036
private def u18_50_11x3 := Classify.Keys.row 7 0x1ab34b78b38a56a79a367
private def u18_50_11x3x0 := Classify.Keys.row 8 0x1ab34b78b38a56a79a367013
private def u18_50_11x3x1 := Classify.Keys.row 8 0x1ab34b78b38a56a79a367023
private def u18_50_11x3x2 := Classify.Keys.row 8 0x1ab34b78b38a56a79a367035
private def u18_50_12x0 := Classify.Keys.row 7 0x1ab34b78b37a59a68a089
private def u18_50_12x1 := Classify.Keys.row 7 0x1ab34b78b37a59a68a489
private def u18_50_13x0 := Classify.Keys.row 7 0x1ab34b78b37a56a89a038
private def u18_50_13x1 := Classify.Keys.row 7 0x1ab34b78b37a56a89a238
private def u18_50_13x2 := Classify.Keys.row 7 0x1ab34b78b37a56a89a358
private def u18_50_13x3 := Classify.Keys.row 7 0x1ab34b78b37a56a89a368
private def u18_50_14x0 := Classify.Keys.row 7 0x1ab34b78b36a58a79a038
private def u18_50_14x1 := Classify.Keys.row 7 0x1ab34b78b36a58a79a238
private def u18_50_15x0 := Classify.Keys.row 7 0x1ab34b78b36a57a89a137
private def u18_50_15x1 := Classify.Keys.row 7 0x1ab34b78b36a57a89a237
private def u18_50_16x0 := Classify.Keys.row 7 0x17b3ab48b19a58a67a278
private def u18_50_16x0x0 := Classify.Keys.row 8 0x17b3ab48b19a58a67a278479
private def u18_50_16x0x1 := Classify.Keys.row 8 0x17b3ab48b19a58a67a278579
private def u18_50_16x1 := Classify.Keys.row 7 0x17b3ab48b19a58a67a378
private def u18_50_16x1x0 := Classify.Keys.row 8 0x17b3ab48b19a58a67a378479
private def u18_50_16x1x1 := Classify.Keys.row 8 0x17b3ab48b19a58a67a378579
private def u18_50_16x2 := Classify.Keys.row 7 0x17b3ab48b19a58a67a789
private def u18_50_16x2x0 := Classify.Keys.row 8 0x17b3ab48b19a58a67a789237
private def u18_50_16x2x1 := Classify.Keys.row 8 0x17b3ab48b19a58a67a789247
private def u18_50_16x2x2 := Classify.Keys.row 8 0x17b3ab48b19a58a67a789257
private def u18_50_17x0 := Classify.Keys.row 7 0x17b3ab48b19a56a78a479
private def u18_50_17x1 := Classify.Keys.row 7 0x17b3ab48b19a56a78a579
private def u18_50_17x2 := Classify.Keys.row 7 0x17b3ab48b19a56a78a679
private def u18_50_19x0 := Classify.Keys.row 7 0x17b3ab48b16a58a79a089
private def u18_50_19x1 := Classify.Keys.row 7 0x17b3ab48b16a58a79a689
private def u18_50_20x0 := Classify.Keys.row 7 0x17b3ab48b16a57a89a479
private def u18_50_20x1 := Classify.Keys.row 7 0x17b3ab48b16a57a89a679
private def u18_50_21x0 := Classify.Keys.row 7 0x14b38b7ab19a36a58a013
private def u18_50_21x1 := Classify.Keys.row 7 0x14b38b7ab19a36a58a123
private def u18_50_21x2 := Classify.Keys.row 7 0x14b38b7ab19a36a58a135
private def u18_50_21x3 := Classify.Keys.row 7 0x14b38b7ab19a36a58a137
private def u18_50_22x0 := Classify.Keys.row 7 0x14b38b7ab16a35a89a013
private def u18_50_22x1 := Classify.Keys.row 7 0x14b38b7ab16a35a89a123
private def u18_50_22x2 := Classify.Keys.row 7 0x14b38b7ab16a35a89a137
private def u18_50_23x0 := Classify.Keys.row 7 0x14b38b7ab13a59a68a019
private def u18_50_23x1 := Classify.Keys.row 7 0x14b38b7ab13a59a68a169
private def u18_50_23x2 := Classify.Keys.row 7 0x14b38b7ab13a59a68a179
private def u18_50_24x0 := Classify.Keys.row 7 0x14b38b7ab13a56a89a019
private def u18_50_24x1 := Classify.Keys.row 7 0x14b38b7ab13a56a89a159
private def u18_50_24x2 := Classify.Keys.row 7 0x14b38b7ab13a56a89a169
private def u18_50_24x3 := Classify.Keys.row 7 0x14b38b7ab13a56a89a179
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_0x0x0 : Remainder graph18_50.1 u18_50_0x0x0 18 reps18_50 :=
    close reps18_50 [x46,x60,x7,x41,x8,x42,x11,x12,x0,x13,x14,x21,x1,x22,x23,x2,x30] [946151799464134213669697003717217, 946151871999683390547705184125557, 946151799464134213669697003717216, 946151799464134213669697003717215, 946151871999683390547705184125556, 946151871999683390547705184125555, 946151871999683390547705184125549, 946151871999683390547705184125550, 946151871999683390547705184125551, 946151871999683390547705184125553, 946151871999683390547705184125552, 946151871999683390547705184125554] sub18_50 (by decide +kernel)
  private theorem end18_50_0x0x1 : Remainder graph18_50.1 u18_50_0x0x1 18 reps18_50 :=
    close reps18_50 [x16,x60,x7,x41,x8,x18,x21,x24,x1,x11,x22,x32,x2,x12,x30,x5,x15,x39] [946151799464134213669697003717214, 946151799464134213669697003717213, 946151871999683390547705184125548, 946151871999683390547705184125547, 946151799464134213669697003717212, 946151799464134213669697003717211, 946013222715799936298399142248479, 946013222715799936298399142248480, 946013222715799936298399142248484, 946013222715799936298399142248482, 946013222715799936298399142248483, 946013222715799936298399142248481] sub18_50 (by decide +kernel)
  private theorem end18_50_0x0 : Remainder graph18_50.1 u18_50_0x0 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 u18_50_0x0 [x57] = [u18_50_0x0x0,u18_50_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_0x0x0,List.forall_mem_cons.mpr ⟨end18_50_0x0x1,(by simp)⟩⟩
  private theorem end18_50_0x1x0 : Remainder graph18_50.1 u18_50_0x1x0 18 reps18_50 :=
    close reps18_50 [x25,x60,x7,x26,x8,x42,x12,x14,x0,x11,x13,x31,x2,x21,x30,x4,x23,x38] [946151799464134213669697003717224, 946151871999683390547705184125562, 946151799464134213669697003717223, 946151799464134213669697003717222, 946151871999683390547705184125561, 946151799464134213669697003717221, 946013222715799936298399142248489, 946013222715799936298399142248490, 946013222715799936298399142248486, 946013222715799936298399142248488, 946013222715799936298399142248485, 946013222715799936298399142248487] sub18_50 (by decide +kernel)
  private theorem end18_50_0x1x1 : Remainder graph18_50.1 u18_50_0x1x1 18 reps18_50 :=
    close reps18_50 [x16,x60,x7,x26,x8,x18,x31,x32,x2,x12,x21,x45,x4,x14,x23,x5,x15,x24] [946151799464134213669697003717220, 946151799464134213669697003717219, 946151871999683390547705184125560, 946151799464134213669697003717218, 946151871999683390547705184125559, 946151871999683390547705184125558, 946013222715799936298399142248493, 946013222715799936298399142248494, 946013150180250759420390961840155, 946013222715799936298399142248492, 946013150180250759420390961840156, 946013222715799936298399142248491] sub18_50 (by decide +kernel)
  private theorem end18_50_0x1 : Remainder graph18_50.1 u18_50_0x1 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 u18_50_0x1 [x57] = [u18_50_0x1x0,u18_50_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_0x1x0,List.forall_mem_cons.mpr ⟨end18_50_0x1x1,(by simp)⟩⟩
  private theorem end18_50_0x2x0 : Remainder graph18_50.1 u18_50_0x2x0 18 reps18_50 :=
    close reps18_50 [x46,x26,x7,x41,x18,x8,x42,x12,x0,x13,x14,x21,x1,x22,x23,x2,x30] [946013222715799936298399142248498, 946013150180250759420390961840157, 946013222715799936298399142248502, 946151799464134213669697003717226, 946013150180250759420390961840158, 946013222715799936298399142248500] sub18_50 (by decide +kernel)
  private theorem end18_50_0x2x1 : Remainder graph18_50.1 u18_50_0x2x1 18 reps18_50 :=
    close reps18_50 [x25,x47,x7,x26,x18,x8,x42,x12,x0,x11,x13,x31,x2,x21,x30,x4,x38] [946151871999683390547705184125565, 946151799464134213669697003717225, 946013222715799936298399142248501, 946151871999683390547705184125563, 946013222715799936298399142248495, 946013222715799936298399142248497] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_0x2x2 : Remainder graph18_50.1 u18_50_0x2x2 18 reps18_50 :=
    close reps18_50 [x25,x7,x26,x41,x18,x53,x12,x0,x11,x13,x32,x2,x21,x30,x5,x24,x39] [946013222715799936298399142248496, 946013222715799936298399142248499, 946013222715799936298399142248503, 946151871999683390547705184125564] sub18_50 (by decide +kernel)
  private theorem end18_50_0x2 : Remainder graph18_50.1 u18_50_0x2 18 reps18_50 := by
    apply split_at [x16]
    have h : ends graph18_50.1 u18_50_0x2 [x16] = [u18_50_0x2x0,u18_50_0x2x1,u18_50_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_0x2x0,List.forall_mem_cons.mpr ⟨end18_50_0x2x1,List.forall_mem_cons.mpr ⟨end18_50_0x2x2,(by simp)⟩⟩⟩
  theorem end18_50_0 : Remainder graph18_50.1 s18_50_0 18 reps18_50 := by
    apply split_at [x56]
    have h : ends graph18_50.1 s18_50_0 [x56] = [u18_50_0x0,u18_50_0x1,u18_50_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_0x0,List.forall_mem_cons.mpr ⟨end18_50_0x1,List.forall_mem_cons.mpr ⟨end18_50_0x2,(by simp)⟩⟩⟩
  private theorem end18_50_1x0 : Remainder graph18_50.1 u18_50_1x0 18 reps18_50 :=
    close reps18_50 [x46,x57,x16,x7,x41,x47,x21,x1,x11,x22,x23,x2,x12,x30,x31,x8,x18,x42] [946013222715799936298399142248504, 946013222715799936298399142248505, 946151799464134213669697003717206, 946151799464134213669697003717207, 946151871999683390547705184125526, 946151871999683390547705184125527, 946013150180250759420390961840184, 946013150180250759420390961840185] sub18_50 (by decide +kernel)
  private theorem end18_50_1x1 : Remainder graph18_50.1 u18_50_1x1 18 reps18_50 :=
    close reps18_50 [x57,x16,x25,x7,x26,x41,x31,x2,x12,x21,x30,x48,x4,x14,x23,x8,x18,x42,x0,x11,x13] [946013222715799936298399142248507, 946013222715799936298399142248506, 946151799464134213669697003717209, 946151799464134213669697003717210, 946013222715799936298399142248508, 946013150180250759420390961840190, 946013150180250759420390961840191, 946013222715799936298399142248509, 946013150180250759420390961840192, 946151871999683390547705184125528] sub18_50 (by decide +kernel)
  private theorem end18_50_1x2 : Remainder graph18_50.1 u18_50_1x2 18 reps18_50 :=
    close reps18_50 [x57,x16,x25,x7,x26,x41,x32,x2,x12,x21,x30,x53,x5,x15,x24,x8,x18,x42,x0,x11,x13] [946013150180250759420390961840187, 946013150180250759420390961840186, 946151871999683390547705184125529, 946151871999683390547705184125530, 946013150180250759420390961840188, 946013222715799936298399142248510, 946013222715799936298399142248511, 946013150180250759420390961840189, 946013222715799936298399142248512, 946151799464134213669697003717208] sub18_50 (by decide +kernel)
  theorem end18_50_1 : Remainder graph18_50.1 s18_50_1 18 reps18_50 := by
    apply split_at [x56]
    have h : ends graph18_50.1 s18_50_1 [x56] = [u18_50_1x0,u18_50_1x1,u18_50_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_1x0,List.forall_mem_cons.mpr ⟨end18_50_1x1,List.forall_mem_cons.mpr ⟨end18_50_1x2,(by simp)⟩⟩⟩
  private theorem end18_50_2x0 : Remainder graph18_50.1 u18_50_2x0 18 reps18_50 :=
    close reps18_50 [x33,x25,x46,x60,x8,x42,x12,x0,x11,x13,x14,x2,x21,x30,x7,x26,x41,x47,x1,x3,x4,x22,x38] [946151799464134213669697003717184, 946151799464134213669697003717183, 946151871999683390547705184125516, 946151871999683390547705184125519, 946151799464134213669697003717181, 946013222715799936298399142248468, 946151799464134213669697003717190, 946151799464134213669697003717189, 946013222715799936298399142248471, 946013222715799936298399142248470, 946013222715799936298399142248472, 946013222715799936298399142248469] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_2x1 : Remainder graph18_50.1 u18_50_2x1 18 reps18_50 :=
    close reps18_50 [x60,x33,x16,x25,x8,x18,x2,x12,x21,x30,x52,x5,x15,x24,x39,x7,x26,x41,x0,x1,x3,x11,x13,x22] [946151871999683390547705184125511, 946151871999683390547705184125514, 946151799464134213669697003717180, 946151871999683390547705184125517, 946151871999683390547705184125525, 946151799464134213669697003717188, 946013222715799936298399142248467, 946013222715799936298399142248464, 946013150180250759420390961840136, 946013222715799936298399142248465, 946013150180250759420390961840135, 946013222715799936298399142248466] sub18_50 (by decide +kernel)
  theorem end18_50_2 : Remainder graph18_50.1 s18_50_2 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 s18_50_2 [x57] = [u18_50_2x0,u18_50_2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_2x0,List.forall_mem_cons.mpr ⟨end18_50_2x1,(by simp)⟩⟩
  private theorem end18_50_3x0 : Remainder graph18_50.1 u18_50_3x0 18 reps18_50 :=
    close reps18_50 [x33,x16,x46,x60,x7,x41,x21,x1,x11,x22,x23,x2,x12,x30,x8,x18,x42,x48,x0,x3,x4,x13,x38] [946151799464134213669697003717178, 946151871999683390547705184125513, 946151799464134213669697003717175, 946151799464134213669697003717176, 946013150180250759420390961840131, 946013150180250759420390961840132, 946151871999683390547705184125524, 946151799464134213669697003717186, 946013150180250759420390961840129, 946013150180250759420390961840130, 946013150180250759420390961840128, 946151799464134213669697003717187] sub18_50 (by decide +kernel)
  private theorem end18_50_3x1 : Remainder graph18_50.1 u18_50_3x1 18 reps18_50 :=
    close reps18_50 [x60,x33,x16,x25,x7,x26,x2,x12,x21,x30,x53,x5,x15,x24,x39,x8,x18,x42,x0,x1,x3,x11,x13,x22] [946151799464134213669697003717174, 946151871999683390547705184125512, 946151871999683390547705184125518, 946151871999683390547705184125521, 946151871999683390547705184125523, 946151799464134213669697003717185, 946013222715799936298399142248462, 946013222715799936298399142248460, 946013150180250759420390961840134, 946013222715799936298399142248461, 946013222715799936298399142248463, 946013150180250759420390961840133] sub18_50 (by decide +kernel)
  theorem end18_50_3 : Remainder graph18_50.1 s18_50_3 18 reps18_50 := by
    apply split_at [x56]
    have h : ends graph18_50.1 s18_50_3 [x56] = [u18_50_3x0,u18_50_3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_3x0,List.forall_mem_cons.mpr ⟨end18_50_3x1,(by simp)⟩⟩
  theorem end18_50_4 : Remainder graph18_50.1 s18_50_4 18 reps18_50 :=
    close reps18_50 [x33,x2,x12,x21,x30,x56,x57,x7,x26,x41,x47,x8,x18,x42,x48,x0,x1,x11,x13,x14,x22,x23] [946013150180250759420390961840137, 946151799464134213669697003717173, 946013222715799936298399142248473, 946151799464134213669697003717177, 946013150180250759420390961840138, 946151871999683390547705184125515, 946151799464134213669697003717179, 946151799464134213669697003717182, 946013150180250759420390961840139, 946151871999683390547705184125520, 946013222715799936298399142248474, 946151871999683390547705184125522] sub18_50 (by decide +kernel)
  private theorem end18_50_5x0x0 : Remainder graph18_50.1 u18_50_5x0x0 18 reps18_50 :=
    close reps18_50 [x40,x60,x7,x47,x8,x42,x11,x12,x0,x13,x14,x21,x1,x22,x23,x2,x30,x31] [946151799464134213669697003717149, 946151871999683390547705184125481, 946151799464134213669697003717148, 946151799464134213669697003717147, 946151871999683390547705184125480, 946151871999683390547705184125479, 946151799464134213669697003717141, 946151799464134213669697003717142, 946151799464134213669697003717143, 946151799464134213669697003717145, 946151799464134213669697003717144, 946151799464134213669697003717146] sub18_50 (by decide +kernel)
  private theorem end18_50_5x0x1 : Remainder graph18_50.1 u18_50_5x0x1 18 reps18_50 :=
    close reps18_50 [x16,x60,x7,x47,x8,x18,x21,x22,x1,x11,x23,x30,x2,x12,x31,x3,x13,x38] [946151799464134213669697003717140, 946151871999683390547705184125478, 946151799464134213669697003717139, 946151799464134213669697003717138, 946151871999683390547705184125477, 946151871999683390547705184125476, 946013222715799936298399142248581, 946013222715799936298399142248580, 946013222715799936298399142248583, 946013222715799936298399142248585, 946013222715799936298399142248582, 946013222715799936298399142248584] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_5x0 : Remainder graph18_50.1 u18_50_5x0 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 u18_50_5x0 [x57] = [u18_50_5x0x0,u18_50_5x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_5x0x0,List.forall_mem_cons.mpr ⟨end18_50_5x0x1,(by simp)⟩⟩
  private theorem end18_50_5x1x0 : Remainder graph18_50.1 u18_50_5x1x0 18 reps18_50 :=
    close reps18_50 [x25,x60,x7,x26,x8,x42,x12,x14,x0,x11,x13,x31,x2,x21,x30,x4,x23,x38] [946151799464134213669697003717153, 946151871999683390547705184125489, 946151799464134213669697003717152, 946151799464134213669697003717151, 946151871999683390547705184125488, 946151799464134213669697003717150, 946013222715799936298399142248589, 946013222715799936298399142248588, 946013150180250759420390961840250, 946013222715799936298399142248587, 946013150180250759420390961840249, 946013222715799936298399142248586] sub18_50 (by decide +kernel)
  private theorem end18_50_5x1x1 : Remainder graph18_50.1 u18_50_5x1x1 18 reps18_50 :=
    close reps18_50 [x16,x60,x7,x26,x8,x18,x30,x31,x2,x12,x21,x38,x3,x13,x22,x4,x14,x23] [946151871999683390547705184125487, 946151871999683390547705184125486, 946151871999683390547705184125485, 946151871999683390547705184125483, 946151871999683390547705184125484, 946151871999683390547705184125482, 946013222715799936298399142248591, 946013222715799936298399142248590, 946013222715799936298399142248593, 946013150180250759420390961840252, 946013222715799936298399142248592, 946013150180250759420390961840251] sub18_50 (by decide +kernel)
  private theorem end18_50_5x1 : Remainder graph18_50.1 u18_50_5x1 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 u18_50_5x1 [x57] = [u18_50_5x1x0,u18_50_5x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_5x1x0,List.forall_mem_cons.mpr ⟨end18_50_5x1x1,(by simp)⟩⟩
  private theorem end18_50_5x2x0 : Remainder graph18_50.1 u18_50_5x2x0 18 reps18_50 :=
    close reps18_50 [x40,x26,x7,x47,x18,x8,x42,x12,x0,x13,x14,x21,x1,x22,x23,x2,x30,x31] [946013222715799936298399142248595, 946013150180250759420390961840255, 946013150180250759420390961840259, 946013150180250759420390961840257, 946013222715799936298399142248596, 946151871999683390547705184125491] sub18_50 (by decide +kernel)
  private theorem end18_50_5x2x1 : Remainder graph18_50.1 u18_50_5x2x1 18 reps18_50 :=
    close reps18_50 [x25,x7,x26,x47,x18,x42,x12,x0,x11,x14,x30,x2,x21,x31,x3,x22,x38] [946013150180250759420390961840253, 946013150180250759420390961840256, 946013222715799936298399142248597, 946151799464134213669697003717155] sub18_50 (by decide +kernel)
  private theorem end18_50_5x2x2 : Remainder graph18_50.1 u18_50_5x2x2 18 reps18_50 :=
    close reps18_50 [x25,x47,x7,x26,x18,x8,x42,x12,x0,x11,x13,x31,x2,x21,x30,x4,x38] [946151871999683390547705184125490, 946151799464134213669697003717154, 946013150180250759420390961840258, 946151871999683390547705184125492, 946013150180250759420390961840254, 946013222715799936298399142248594] sub18_50 (by decide +kernel)
  private theorem end18_50_5x2 : Remainder graph18_50.1 u18_50_5x2 18 reps18_50 := by
    apply split_at [x16]
    have h : ends graph18_50.1 u18_50_5x2 [x16] = [u18_50_5x2x0,u18_50_5x2x1,u18_50_5x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_5x2x0,List.forall_mem_cons.mpr ⟨end18_50_5x2x1,List.forall_mem_cons.mpr ⟨end18_50_5x2x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_50_5 : Remainder graph18_50.1 s18_50_5 18 reps18_50 := by
    apply split_at [x56]
    have h : ends graph18_50.1 s18_50_5 [x56] = [u18_50_5x0,u18_50_5x1,u18_50_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_5x0,List.forall_mem_cons.mpr ⟨end18_50_5x1,List.forall_mem_cons.mpr ⟨end18_50_5x2,(by simp)⟩⟩⟩
  private theorem end18_50_6x0 : Remainder graph18_50.1 u18_50_6x0 18 reps18_50 :=
    close reps18_50 [x46,x16,x40,x60,x7,x47,x21,x1,x11,x22,x23,x2,x12,x30,x31,x8,x18,x42] [946151871999683390547705184125452, 946151871999683390547705184125453, 946013222715799936298399142248561, 946013222715799936298399142248562, 946013150180250759420390961840241, 946013150180250759420390961840242, 946151799464134213669697003717132, 946151799464134213669697003717133] sub18_50 (by decide +kernel)
  private theorem end18_50_6x1 : Remainder graph18_50.1 u18_50_6x1 18 reps18_50 :=
    close reps18_50 [x60,x16,x25,x40,x7,x26,x31,x2,x12,x21,x30,x48,x4,x14,x23,x8,x18,x42,x0,x1,x3] [946151871999683390547705184125454, 946151871999683390547705184125455, 946151799464134213669697003717137, 946151871999683390547705184125456, 946013222715799936298399142248565, 946013150180250759420390961840248, 946013222715799936298399142248566, 946013222715799936298399142248563, 946013222715799936298399142248564, 946013150180250759420390961840247] sub18_50 (by decide +kernel)
  private theorem end18_50_6x2 : Remainder graph18_50.1 u18_50_6x2 18 reps18_50 :=
    close reps18_50 [x60,x16,x25,x40,x7,x26,x32,x2,x12,x21,x30,x53,x5,x15,x24,x8,x18,x42,x0,x1,x3] [946151799464134213669697003717134, 946151799464134213669697003717135, 946151871999683390547705184125457, 946151799464134213669697003717136, 946013150180250759420390961840245, 946013222715799936298399142248568, 946013150180250759420390961840246, 946013150180250759420390961840243, 946013150180250759420390961840244, 946013222715799936298399142248567] sub18_50 (by decide +kernel)
  theorem end18_50_6 : Remainder graph18_50.1 s18_50_6 18 reps18_50 := by
    apply split_at [x56]
    have h : ends graph18_50.1 s18_50_6 [x56] = [u18_50_6x0,u18_50_6x1,u18_50_6x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_6x0,List.forall_mem_cons.mpr ⟨end18_50_6x1,List.forall_mem_cons.mpr ⟨end18_50_6x2,(by simp)⟩⟩⟩
  private theorem end18_50_7x0 : Remainder graph18_50.1 u18_50_7x0 18 reps18_50 :=
    close reps18_50 [x34,x26,x47,x57,x18,x42,x2,x0,x1,x3,x4,x12,x21,x30,x16,x25,x40,x46,x11,x13,x14,x22,x38] [946151799464134213669697003717108, 946151799464134213669697003717111, 946151871999683390547705184125439, 946151871999683390547705184125444, 946151871999683390547705184125440, 946151799464134213669697003717109, 946151799464134213669697003717113, 946151799464134213669697003717114, 946151871999683390547705184125449, 946151871999683390547705184125451, 946151871999683390547705184125450, 946151799464134213669697003717115] sub18_50 (by decide +kernel)
  private theorem end18_50_7x1 : Remainder graph18_50.1 u18_50_7x1 18 reps18_50 :=
    close reps18_50 [x57,x34,x7,x26,x8,x2,x12,x21,x30,x51,x5,x15,x24,x39,x16,x25,x40,x0,x1,x3,x11,x13,x22] [946013150180250759420390961840282, 946151871999683390547705184125437, 946151799464134213669697003717105, 946151799464134213669697003717106, 946013222715799936298399142248625, 946013222715799936298399142248624, 946013222715799936298399142248611, 946013150180250759420390961840283, 946013222715799936298399142248621, 946013222715799936298399142248620, 946013222715799936298399142248623, 946013222715799936298399142248622] sub18_50 (by decide +kernel)
  theorem end18_50_7 : Remainder graph18_50.1 s18_50_7 18 reps18_50 := by
    apply split_at [x60]
    have h : ends graph18_50.1 s18_50_7 [x60] = [u18_50_7x0,u18_50_7x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_7x0,List.forall_mem_cons.mpr ⟨end18_50_7x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_50_8 : Remainder graph18_50.1 s18_50_8 18 reps18_50 :=
    close reps18_50 [x34,x2,x12,x21,x30,x56,x16,x25,x40,x46,x60,x8,x18,x42,x48,x0,x1,x3,x4,x11,x22,x23] [946013222715799936298399142248617, 946013150180250759420390961840284, 946013150180250759420390961840285, 946151799464134213669697003717102, 946013222715799936298399142248618, 946151799464134213669697003717103, 946151799464134213669697003717104, 946151871999683390547705184125441, 946151799464134213669697003717110, 946151871999683390547705184125442, 946151799464134213669697003717112, 946151871999683390547705184125445] sub18_50 (by decide +kernel)
  private theorem end18_50_9x0 : Remainder graph18_50.1 u18_50_9x0 18 reps18_50 :=
    close reps18_50 [x34,x57,x16,x40,x7,x47,x21,x1,x11,x22,x23,x2,x12,x30,x8,x18,x42,x48,x0,x3,x13,x14,x38] [946013222715799936298399142248613, 946013222715799936298399142248614, 946013222715799936298399142248615, 946151871999683390547705184125436, 946013222715799936298399142248616, 946013222715799936298399142248612, 946151871999683390547705184125448, 946151871999683390547705184125446, 946013150180250759420390961840288, 946013150180250759420390961840289, 946013150180250759420390961840290, 946151871999683390547705184125447] sub18_50 (by decide +kernel)
  private theorem end18_50_9x1 : Remainder graph18_50.1 u18_50_9x1 18 reps18_50 :=
    close reps18_50 [x57,x16,x25,x34,x7,x26,x2,x12,x21,x30,x53,x5,x15,x24,x39,x8,x18,x42,x0,x1,x3,x11,x13,x22] [946013150180250759420390961840280, 946013150180250759420390961840281, 946151799464134213669697003717107, 946151871999683390547705184125443, 946013222715799936298399142248626, 946013150180250759420390961840286, 946013150180250759420390961840279, 946013150180250759420390961840278, 946151871999683390547705184125438, 946013222715799936298399142248619, 946013222715799936298399142248627, 946013150180250759420390961840287] sub18_50 (by decide +kernel)
  theorem end18_50_9 : Remainder graph18_50.1 s18_50_9 18 reps18_50 := by
    apply split_at [x56]
    have h : ends graph18_50.1 s18_50_9 [x56] = [u18_50_9x0,u18_50_9x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_9x0,List.forall_mem_cons.mpr ⟨end18_50_9x1,(by simp)⟩⟩
  private theorem end18_50_10x0 : Remainder graph18_50.1 u18_50_10x0 18 reps18_50 :=
    close reps18_50 [x33,x25,x40,x60,x8,x42,x12,x0,x11,x13,x14,x2,x21,x31,x7,x26,x41,x47,x1,x3,x4,x22,x23,x38] [946151871999683390547705184125413, 946151799464134213669697003717090, 946151871999683390547705184125412, 946013222715799936298399142248760, 946151799464134213669697003717088, 946151799464134213669697003717089, 946151871999683390547705184125416, 946151871999683390547705184125414, 946013222715799936298399142248761, 946151871999683390547705184125415, 946013222715799936298399142248762, 946013150180250759420390961840434] sub18_50 (by decide +kernel)
  private theorem end18_50_10x1 : Remainder graph18_50.1 u18_50_10x1 18 reps18_50 :=
    close reps18_50 [x60,x33,x16,x25,x8,x18,x2,x12,x21,x31,x41,x3,x13,x22,x38,x7,x26,x47,x0,x1,x4,x11,x14,x23] [946151871999683390547705184125418, 946151871999683390547705184125419, 946151871999683390547705184125417, 946151799464134213669697003717091, 946151871999683390547705184125421, 946151871999683390547705184125420, 946013222715799936298399142248759, 946013222715799936298399142248755, 946013150180250759420390961840433, 946013222715799936298399142248756, 946013222715799936298399142248757, 946013222715799936298399142248758] sub18_50 (by decide +kernel)
  theorem end18_50_10 : Remainder graph18_50.1 s18_50_10 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 s18_50_10 [x57] = [u18_50_10x0,u18_50_10x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_10x0,List.forall_mem_cons.mpr ⟨end18_50_10x1,(by simp)⟩⟩
  private theorem end18_50_11x0 : Remainder graph18_50.1 u18_50_11x0 18 reps18_50 :=
    close reps18_50 [x31,x2,x21,x25,x40,x46,x18,x0,x11,x13,x14,x60,x7,x26,x41,x47,x8] [946013222715799936298399142248747, 946151871999683390547705184125405, 946151799464134213669697003717085, 946013150180250759420390961840427] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_11x1 : Remainder graph18_50.1 u18_50_11x1 18 reps18_50 :=
    close reps18_50 [x31,x2,x12,x16,x40,x46,x26,x1,x11,x22,x23,x60,x7,x41,x8,x18,x42] [946013150180250759420390961840429, 946151871999683390547705184125404, 946151799464134213669697003717084, 946013222715799936298399142248749] sub18_50 (by decide +kernel)
  private theorem end18_50_11x2x0 : Remainder graph18_50.1 u18_50_11x2x0 18 reps18_50 :=
    close reps18_50 [x21,x16,x25,x40,x4,x7,x8,x1,x3,x14,x18,x11,x13,x47,x60,x26,x41] [946151871999683390547705184125402, 946151799464134213669697003717081, 946013222715799936298399142248752, 946013150180250759420390961840431] sub18_50 (by decide +kernel)
  private theorem end18_50_11x2x1 : Remainder graph18_50.1 u18_50_11x2x1 18 reps18_50 :=
    close reps18_50 [x12,x25,x16,x40,x4,x7,x8,x0,x3,x23,x26,x11,x22,x47,x48,x60,x18,x42] [946013222715799936298399142248745, 946151871999683390547705184125403, 946013150180250759420390961840426, 946013222715799936298399142248744] sub18_50 (by decide +kernel)
  private theorem end18_50_11x2x2 : Remainder graph18_50.1 u18_50_11x2x2 18 reps18_50 :=
    close reps18_50 [x12,x51,x16,x25,x4,x7,x8,x0,x1,x47,x48,x14,x23,x52,x53] [946013222715799936298399142248750, 946151871999683390547705184125407, 946013150180250759420390961840428, 946151871999683390547705184125406] sub18_50 (by decide +kernel)
  private theorem end18_50_11x2 : Remainder graph18_50.1 u18_50_11x2 18 reps18_50 := by
    apply split_at [x2]
    have h : ends graph18_50.1 u18_50_11x2 [x2] = [u18_50_11x2x0,u18_50_11x2x1,u18_50_11x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_11x2x0,List.forall_mem_cons.mpr ⟨end18_50_11x2x1,List.forall_mem_cons.mpr ⟨end18_50_11x2x2,(by simp)⟩⟩⟩
  private theorem end18_50_11x3x0 : Remainder graph18_50.1 u18_50_11x3x0 18 reps18_50 :=
    close reps18_50 [x21,x16,x25,x40,x5,x7,x8,x1,x3,x15,x18,x11,x13,x52,x60,x26,x41] [946151799464134213669697003717082, 946151871999683390547705184125401, 946013150180250759420390961840432, 946013222715799936298399142248751] sub18_50 (by decide +kernel)
  private theorem end18_50_11x3x1 : Remainder graph18_50.1 u18_50_11x3x1 18 reps18_50 :=
    close reps18_50 [x12,x25,x16,x40,x5,x7,x8,x0,x3,x24,x26,x11,x22,x52,x53,x60,x18,x42] [946013150180250759420390961840425, 946151799464134213669697003717083, 946013222715799936298399142248746, 946013150180250759420390961840424] sub18_50 (by decide +kernel)
  private theorem end18_50_11x3x2 : Remainder graph18_50.1 u18_50_11x3x2 18 reps18_50 :=
    close reps18_50 [x12,x46,x16,x25,x5,x7,x8,x0,x1,x47,x48,x14,x23,x52,x53,x15,x24] [946013150180250759420390961840430, 946151799464134213669697003717087, 946013222715799936298399142248748, 946151799464134213669697003717086] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_11x3 : Remainder graph18_50.1 u18_50_11x3 18 reps18_50 := by
    apply split_at [x2]
    have h : ends graph18_50.1 u18_50_11x3 [x2] = [u18_50_11x3x0,u18_50_11x3x1,u18_50_11x3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_11x3x0,List.forall_mem_cons.mpr ⟨end18_50_11x3x1,List.forall_mem_cons.mpr ⟨end18_50_11x3x2,(by simp)⟩⟩⟩
  theorem end18_50_11 : Remainder graph18_50.1 s18_50_11 18 reps18_50 := by
    apply split_at [x33]
    have h : ends graph18_50.1 s18_50_11 [x33] = [u18_50_11x0,u18_50_11x1,u18_50_11x2,u18_50_11x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_11x0,List.forall_mem_cons.mpr ⟨end18_50_11x1,List.forall_mem_cons.mpr ⟨end18_50_11x2,List.forall_mem_cons.mpr ⟨end18_50_11x3,(by simp)⟩⟩⟩⟩
  private theorem end18_50_12x0 : Remainder graph18_50.1 u18_50_12x0 18 reps18_50 :=
    close reps18_50 [x34,x26,x41,x57,x18,x42,x2,x0,x1,x3,x4,x12,x21,x31,x16,x25,x40,x46,x11,x13,x14,x22,x23,x38] [946151799464134213669697003717066, 946151871999683390547705184125390, 946151871999683390547705184125387, 946151871999683390547705184125391, 946151871999683390547705184125388, 946151871999683390547705184125389, 946151871999683390547705184125394, 946151871999683390547705184125396, 946151871999683390547705184125392, 946151871999683390547705184125397, 946151871999683390547705184125393, 946151871999683390547705184125395] sub18_50 (by decide +kernel)
  private theorem end18_50_12x1 : Remainder graph18_50.1 u18_50_12x1 18 reps18_50 :=
    close reps18_50 [x57,x34,x7,x26,x8,x2,x12,x21,x31,x40,x3,x13,x22,x38,x16,x25,x46,x0,x1,x4,x11,x14,x23] [946013222715799936298399142248778, 946151871999683390547705184125400, 946151871999683390547705184125398, 946151871999683390547705184125399, 946013222715799936298399142248776, 946013222715799936298399142248777, 946013150180250759420390961840451, 946013222715799936298399142248779, 946013222715799936298399142248781, 946013222715799936298399142248780, 946013150180250759420390961840449, 946013150180250759420390961840450] sub18_50 (by decide +kernel)
  theorem end18_50_12 : Remainder graph18_50.1 s18_50_12 18 reps18_50 := by
    apply split_at [x60]
    have h : ends graph18_50.1 s18_50_12 [x60] = [u18_50_12x0,u18_50_12x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_12x0,List.forall_mem_cons.mpr ⟨end18_50_12x1,(by simp)⟩⟩
  private theorem end18_50_13x0 : Remainder graph18_50.1 u18_50_13x0 18 reps18_50 :=
    close reps18_50 [x31,x12,x21,x26,x41,x47,x8,x0,x1,x3,x4,x57,x16,x25,x40,x46,x18] [946013150180250759420390961840476, 946151871999683390547705184125384, 946151799464134213669697003717064, 946013222715799936298399142248796] sub18_50 (by decide +kernel)
  private theorem end18_50_13x1 : Remainder graph18_50.1 u18_50_13x1 18 reps18_50 :=
    close reps18_50 [x31,x2,x12,x7,x41,x47,x25,x1,x11,x22,x23,x57,x16,x40,x8,x18,x42] [946151871999683390547705184125382, 946013150180250759420390961840484, 946013222715799936298399142248804, 946151799464134213669697003717062] sub18_50 (by decide +kernel)
  private theorem end18_50_13x2 : Remainder graph18_50.1 u18_50_13x2 18 reps18_50 :=
    close reps18_50 [x2,x12,x21,x7,x26,x41,x46,x48,x4,x14,x23,x57,x16,x25,x40,x8,x18,x42,x0,x11,x13] [946013222715799936298399142248801, 946013222715799936298399142248800, 946151871999683390547705184125381, 946151871999683390547705184125383, 946013222715799936298399142248798, 946013222715799936298399142248797, 946151799464134213669697003717065, 946013150180250759420390961840483, 946013150180250759420390961840479, 946013150180250759420390961840475, 946013222715799936298399142248802, 946013222715799936298399142248805] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_13x3 : Remainder graph18_50.1 u18_50_13x3 18 reps18_50 :=
    close reps18_50 [x2,x12,x21,x7,x26,x41,x51,x53,x5,x15,x24,x57,x16,x25,x40,x8,x18,x42,x0,x11,x13] [946013150180250759420390961840481, 946013150180250759420390961840480, 946151799464134213669697003717061, 946151799464134213669697003717063, 946013150180250759420390961840478, 946013150180250759420390961840477, 946151871999683390547705184125385, 946013222715799936298399142248803, 946013222715799936298399142248799, 946013222715799936298399142248795, 946013150180250759420390961840482, 946013150180250759420390961840485] sub18_50 (by decide +kernel)
  theorem end18_50_13 : Remainder graph18_50.1 s18_50_13 18 reps18_50 := by
    apply split_at [x34]
    have h : ends graph18_50.1 s18_50_13 [x34] = [u18_50_13x0,u18_50_13x1,u18_50_13x2,u18_50_13x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_13x0,List.forall_mem_cons.mpr ⟨end18_50_13x1,List.forall_mem_cons.mpr ⟨end18_50_13x2,List.forall_mem_cons.mpr ⟨end18_50_13x3,(by simp)⟩⟩⟩⟩
  private theorem end18_50_14x0 : Remainder graph18_50.1 u18_50_14x0 18 reps18_50 :=
    close reps18_50 [x60,x33,x12,x21,x26,x8,x0,x1,x3,x4,x16,x25,x40,x46,x18,x42,x48,x11,x13,x14,x22,x23,x38] [946151799464134213669697003717044, 946151871999683390547705184125379, 946013222715799936298399142248766, 946151799464134213669697003717043, 946013222715799936298399142248767, 946013222715799936298399142248768, 946151799464134213669697003717042, 946151799464134213669697003717041, 946013222715799936298399142248763, 946151799464134213669697003717040, 946013222715799936298399142248764, 946013222715799936298399142248765] sub18_50 (by decide +kernel)
  private theorem end18_50_14x1 : Remainder graph18_50.1 u18_50_14x1 18 reps18_50 :=
    close reps18_50 [x33,x2,x60,x7,x41,x25,x1,x11,x22,x23,x16,x40,x46,x8,x18,x42,x48,x0,x3,x4,x13,x14,x38] [946151799464134213669697003717051, 946151799464134213669697003717050, 946013150180250759420390961840455, 946013150180250759420390961840454, 946013150180250759420390961840452, 946013150180250759420390961840453, 946151799464134213669697003717047, 946151871999683390547705184125380, 946151799464134213669697003717046, 946151799464134213669697003717045, 946151799464134213669697003717049, 946151799464134213669697003717048] sub18_50 (by decide +kernel)
  theorem end18_50_14 : Remainder graph18_50.1 s18_50_14 18 reps18_50 := by
    apply split_at [x34]
    have h : ends graph18_50.1 s18_50_14 [x34] = [u18_50_14x0,u18_50_14x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_14x0,List.forall_mem_cons.mpr ⟨end18_50_14x1,(by simp)⟩⟩
  private theorem end18_50_15x0 : Remainder graph18_50.1 u18_50_15x0 18 reps18_50 :=
    close reps18_50 [x57,x34,x2,x21,x25,x18,x0,x11,x13,x14,x7,x26,x41,x47,x8,x42,x48,x1,x3,x4,x22,x23,x38] [946151871999683390547705184125374, 946151799464134213669697003717039, 946013150180250759420390961840467, 946151871999683390547705184125373, 946013150180250759420390961840466, 946151799464134213669697003717038, 946151799464134213669697003717036, 946151799464134213669697003717037, 946013150180250759420390961840465, 946151871999683390547705184125372, 946013150180250759420390961840463, 946013150180250759420390961840464] sub18_50 (by decide +kernel)
  private theorem end18_50_15x1 : Remainder graph18_50.1 u18_50_15x1 18 reps18_50 :=
    close reps18_50 [x34,x2,x12,x57,x16,x40,x26,x1,x11,x22,x23,x7,x41,x47,x8,x18,x42,x48,x0,x3,x4,x13,x14,x38] [946013222715799936298399142248789, 946013222715799936298399142248792, 946013150180250759420390961840462, 946013222715799936298399142248791, 946013222715799936298399142248788, 946013222715799936298399142248790, 946151871999683390547705184125377, 946151871999683390547705184125375, 946013222715799936298399142248793, 946151871999683390547705184125376, 946013222715799936298399142248794, 946151871999683390547705184125378] sub18_50 (by decide +kernel)
  theorem end18_50_15 : Remainder graph18_50.1 s18_50_15 18 reps18_50 := by
    apply split_at [x33]
    have h : ends graph18_50.1 s18_50_15 [x33] = [u18_50_15x0,u18_50_15x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_15x0,List.forall_mem_cons.mpr ⟨end18_50_15x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_16x0x0 : Remainder graph18_50.1 u18_50_16x0x0 18 reps18_50 :=
    close reps18_50 [x33,x60,x7,x34,x8,x48,x11,x13,x0,x12,x14,x22,x1,x21,x23,x3,x30,x38] [946151799464134213669697003717015, 946151871999683390547705184125348, 946151799464134213669697003717014, 946151799464134213669697003717013, 946151871999683390547705184125347, 946151871999683390547705184125346, 946151799464134213669697003717011, 946151799464134213669697003717012, 946013150180250759420390961840402, 946013150180250759420390961840400, 946013150180250759420390961840401, 946013150180250759420390961840399] sub18_50 (by decide +kernel)
  private theorem end18_50_16x0x1 : Remainder graph18_50.1 u18_50_16x0x1 18 reps18_50 :=
    close reps18_50 [x33,x60,x7,x34,x8,x42,x11,x14,x0,x12,x13,x23,x1,x21,x22,x4,x31,x38] [946151799464134213669697003717010, 946151799464134213669697003717009, 946151799464134213669697003717008, 946151799464134213669697003717006, 946151799464134213669697003717007, 946151799464134213669697003717005, 946151871999683390547705184125345, 946151799464134213669697003717004, 946013150180250759420390961840398, 946013222715799936298399142248706, 946013150180250759420390961840397, 946013222715799936298399142248705] sub18_50 (by decide +kernel)
  private theorem end18_50_16x0 : Remainder graph18_50.1 u18_50_16x0 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 u18_50_16x0 [x57] = [u18_50_16x0x0,u18_50_16x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_16x0x0,List.forall_mem_cons.mpr ⟨end18_50_16x0x1,(by simp)⟩⟩
  private theorem end18_50_16x1x0 : Remainder graph18_50.1 u18_50_16x1x0 18 reps18_50 :=
    close reps18_50 [x25,x60,x7,x26,x8,x48,x12,x13,x0,x11,x14,x30,x2,x21,x31,x3,x22,x38] [946151799464134213669697003717022, 946151871999683390547705184125353, 946151799464134213669697003717021, 946151799464134213669697003717020, 946151871999683390547705184125352, 946151871999683390547705184125351, 946013150180250759420390961840412, 946013150180250759420390961840411, 946013150180250759420390961840410, 946013150180250759420390961840408, 946013150180250759420390961840409, 946013150180250759420390961840407] sub18_50 (by decide +kernel)
  private theorem end18_50_16x1x1 : Remainder graph18_50.1 u18_50_16x1x1 18 reps18_50 :=
    close reps18_50 [x25,x60,x7,x26,x8,x42,x12,x14,x0,x11,x13,x31,x2,x21,x30,x4,x23,x38] [946151799464134213669697003717019, 946151871999683390547705184125350, 946151799464134213669697003717018, 946151799464134213669697003717017, 946151871999683390547705184125349, 946151799464134213669697003717016, 946013150180250759420390961840405, 946013150180250759420390961840406, 946013150180250759420390961840404, 946013222715799936298399142248708, 946013150180250759420390961840403, 946013222715799936298399142248707] sub18_50 (by decide +kernel)
  private theorem end18_50_16x1 : Remainder graph18_50.1 u18_50_16x1 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 u18_50_16x1 [x57] = [u18_50_16x1x0,u18_50_16x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_16x1x0,List.forall_mem_cons.mpr ⟨end18_50_16x1x1,(by simp)⟩⟩
  private theorem end18_50_16x2x0 : Remainder graph18_50.1 u18_50_16x2x0 18 reps18_50 :=
    close reps18_50 [x40,x26,x34,x8,x42,x48,x11,x12,x0,x13,x14,x1,x22,x23,x2,x30,x31] [946013222715799936298399142248711, 946013150180250759420390961840413, 946013222715799936298399142248715, 946013150180250759420390961840415] sub18_50 (by decide +kernel)
  private theorem end18_50_16x2x1 : Remainder graph18_50.1 u18_50_16x2x1 18 reps18_50 :=
    close reps18_50 [x33,x26,x7,x34,x42,x8,x48,x11,x13,x0,x12,x14,x1,x21,x23,x3,x30] [946013222715799936298399142248709, 946013150180250759420390961840414, 946151871999683390547705184125355, 946151799464134213669697003717023, 946013222715799936298399142248716, 946013222715799936298399142248714] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_16x2x2 : Remainder graph18_50.1 u18_50_16x2x2 18 reps18_50 :=
    close reps18_50 [x33,x26,x7,x34,x48,x8,x42,x11,x14,x0,x12,x13,x1,x21,x22,x4,x31] [946013222715799936298399142248710, 946013222715799936298399142248712, 946151799464134213669697003717024, 946151871999683390547705184125354, 946013150180250759420390961840416, 946013222715799936298399142248713] sub18_50 (by decide +kernel)
  private theorem end18_50_16x2 : Remainder graph18_50.1 u18_50_16x2 18 reps18_50 := by
    apply split_at [x25]
    have h : ends graph18_50.1 u18_50_16x2 [x25] = [u18_50_16x2x0,u18_50_16x2x1,u18_50_16x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_16x2x0,List.forall_mem_cons.mpr ⟨end18_50_16x2x1,List.forall_mem_cons.mpr ⟨end18_50_16x2x2,(by simp)⟩⟩⟩
  theorem end18_50_16 : Remainder graph18_50.1 s18_50_16 18 reps18_50 := by
    apply split_at [x56]
    have h : ends graph18_50.1 s18_50_16 [x56] = [u18_50_16x0,u18_50_16x1,u18_50_16x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_16x0,List.forall_mem_cons.mpr ⟨end18_50_16x1,List.forall_mem_cons.mpr ⟨end18_50_16x2,(by simp)⟩⟩⟩
  private theorem end18_50_17x0 : Remainder graph18_50.1 u18_50_17x0 18 reps18_50 :=
    close reps18_50 [x46,x25,x33,x60,x8,x48,x13,x0,x11,x12,x14,x3,x22,x30,x38,x7,x26,x34] [946151871999683390547705184125317, 946013222715799936298399142248743, 946013150180250759420390961840422, 946013150180250759420390961840421, 946013222715799936298399142248742, 946013222715799936298399142248741, 946151799464134213669697003716997, 946013150180250759420390961840423] sub18_50 (by decide +kernel)
  private theorem end18_50_17x1 : Remainder graph18_50.1 u18_50_17x1 18 reps18_50 :=
    close reps18_50 [x60,x25,x33,x40,x8,x42,x14,x0,x11,x12,x13,x47,x4,x23,x31,x7,x26,x34,x1,x2] [946151799464134213669697003717000, 946151799464134213669697003717001, 946151799464134213669697003717002, 946151799464134213669697003717003, 946013150180250759420390961840419, 946013150180250759420390961840417, 946013150180250759420390961840420, 946151799464134213669697003716998, 946013150180250759420390961840418, 946151799464134213669697003716999] sub18_50 (by decide +kernel)
  private theorem end18_50_17x2 : Remainder graph18_50.1 u18_50_17x2 18 reps18_50 :=
    close reps18_50 [x60,x25,x33,x40,x8,x42,x15,x0,x11,x12,x13,x52,x5,x24,x32,x7,x26,x34,x1,x2] [946151871999683390547705184125320, 946151871999683390547705184125321, 946151871999683390547705184125322, 946151871999683390547705184125323, 946013222715799936298399142248739, 946013222715799936298399142248737, 946013222715799936298399142248740, 946151871999683390547705184125318, 946013222715799936298399142248738, 946151871999683390547705184125319] sub18_50 (by decide +kernel)
  theorem end18_50_17 : Remainder graph18_50.1 s18_50_17 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 s18_50_17 [x57] = [u18_50_17x0,u18_50_17x1,u18_50_17x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_17x0,List.forall_mem_cons.mpr ⟨end18_50_17x1,List.forall_mem_cons.mpr ⟨end18_50_17x2,(by simp)⟩⟩⟩
  theorem end18_50_18 : Remainder graph18_50.1 s18_50_18 18 reps18_50 :=
    close reps18_50 [x18,x0,x11,x12,x13,x57,x25,x33,x40,x46,x60,x7,x26,x34,x47,x1,x2,x3,x4,x22,x30,x38] [946013222715799936298399142248693, 946013222715799936298399142248694, 946013150180250759420390961840363, 946013222715799936298399142248696, 946013150180250759420390961840362, 946013222715799936298399142248695, 946151871999683390547705184125304, 946151799464134213669697003716968, 946151871999683390547705184125305, 946151799464134213669697003716975, 946151871999683390547705184125309, 946151871999683390547705184125307] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_19x0 : Remainder graph18_50.1 u18_50_19x0 18 reps18_50 :=
    close reps18_50 [x18,x56,x26,x34,x42,x48,x0,x1,x2,x3,x4,x11,x12,x25,x33,x40,x46,x21,x22,x23,x30,x31] [946151799464134213669697003716974, 946151871999683390547705184125308, 946151799464134213669697003716967, 946151871999683390547705184125306, 946151799464134213669697003716969, 946151799464134213669697003716976, 946151799464134213669697003716981, 946151799464134213669697003716983, 946151799464134213669697003716979, 946151871999683390547705184125316, 946151799464134213669697003716980, 946151799464134213669697003716982] sub18_50 (by decide +kernel)
  private theorem end18_50_19x1 : Remainder graph18_50.1 u18_50_19x1 18 reps18_50 :=
    close reps18_50 [x56,x7,x18,x8,x42,x0,x11,x12,x13,x51,x5,x24,x32,x39,x25,x33,x40,x1,x2,x21,x22,x30] [946013222715799936298399142248692, 946013150180250759420390961840361, 946151799464134213669697003716970, 946151799464134213669697003716971, 946151871999683390547705184125314, 946151871999683390547705184125315, 946013150180250759420390961840358, 946013222715799936298399142248691, 946013150180250759420390961840356, 946013150180250759420390961840357, 946013150180250759420390961840360, 946013150180250759420390961840359] sub18_50 (by decide +kernel)
  theorem end18_50_19 : Remainder graph18_50.1 s18_50_19 18 reps18_50 := by
    apply split_at [x60]
    have h : ends graph18_50.1 s18_50_19 [x60] = [u18_50_19x0,u18_50_19x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_19x0,List.forall_mem_cons.mpr ⟨end18_50_19x1,(by simp)⟩⟩
  private theorem end18_50_20x0 : Remainder graph18_50.1 u18_50_20x0 18 reps18_50 :=
    close reps18_50 [x18,x56,x25,x33,x8,x48,x13,x0,x11,x12,x3,x22,x30,x38,x7,x26,x34,x47,x1,x2,x21,x23,x31] [946013150180250759420390961840368, 946013150180250759420390961840369, 946013150180250759420390961840365, 946013150180250759420390961840366, 946013150180250759420390961840364, 946013150180250759420390961840367, 946013222715799936298399142248700, 946151871999683390547705184125312, 946013222715799936298399142248697, 946013222715799936298399142248699, 946013222715799936298399142248698, 946151871999683390547705184125313] sub18_50 (by decide +kernel)
  private theorem end18_50_20x1 : Remainder graph18_50.1 u18_50_20x1 18 reps18_50 :=
    close reps18_50 [x56,x25,x33,x18,x8,x42,x0,x11,x12,x13,x52,x5,x24,x32,x39,x7,x26,x34,x1,x2,x21,x22,x30] [946013222715799936298399142248702, 946013222715799936298399142248701, 946151799464134213669697003716972, 946151799464134213669697003716973, 946151871999683390547705184125311, 946151799464134213669697003716978, 946013222715799936298399142248704, 946013222715799936298399142248703, 946151799464134213669697003716966, 946013150180250759420390961840370, 946151871999683390547705184125310, 946151799464134213669697003716977] sub18_50 (by decide +kernel)
  theorem end18_50_20 : Remainder graph18_50.1 s18_50_20 18 reps18_50 := by
    apply split_at [x57]
    have h : ends graph18_50.1 s18_50_20 [x57] = [u18_50_20x0,u18_50_20x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_20x0,List.forall_mem_cons.mpr ⟨end18_50_20x1,(by simp)⟩⟩
  private theorem end18_50_21x0 : Remainder graph18_50.1 u18_50_21x0 18 reps18_50 :=
    close reps18_50 [x11,x14,x15,x21,x30,x31,x7,x8,x1,x3,x4,x60,x26,x41,x52,x42,x48,x53,x22,x38,x39] [946151799464134213669697003716816, 946151799464134213669697003716815, 946013150180250759420390961840204, 946151871999683390547705184125149, 946151799464134213669697003716814, 946151799464134213669697003716813, 946151871999683390547705184125151, 946151871999683390547705184125150, 946151871999683390547705184125153, 946151871999683390547705184125152, 946013222715799936298399142248519, 946151799464134213669697003716817] sub18_50 (by decide +kernel)
  private theorem end18_50_21x1 : Remainder graph18_50.1 u18_50_21x1 18 reps18_50 :=
    close reps18_50 [x0,x14,x15,x2,x30,x31,x26,x1,x22,x23,x24,x60,x7,x41,x52,x8,x42,x48,x53] [946013222715799936298399142248514, 946151871999683390547705184125155, 946013222715799936298399142248517, 946151799464134213669697003716819] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_21x2 : Remainder graph18_50.1 u18_50_21x2 18 reps18_50 :=
    close reps18_50 [x0,x11,x15,x2,x21,x30,x48,x4,x23,x38,x45,x60,x7,x26,x41,x52,x42] [946151799464134213669697003716810, 946151871999683390547705184125146, 946013150180250759420390961840205, 946151799464134213669697003716818] sub18_50 (by decide +kernel)
  private theorem end18_50_21x3 : Remainder graph18_50.1 u18_50_21x3 18 reps18_50 :=
    close reps18_50 [x0,x11,x14,x2,x21,x30,x56,x57,x25,x40,x46,x60,x7,x26,x41,x8,x42,x48,x3,x22,x38] [946151799464134213669697003716811, 946151799464134213669697003716812, 946151871999683390547705184125147, 946151871999683390547705184125148, 946151871999683390547705184125154, 946013150180250759420390961840208, 946013222715799936298399142248515, 946013222715799936298399142248513, 946013150180250759420390961840207, 946013150180250759420390961840206, 946013222715799936298399142248518, 946013222715799936298399142248516] sub18_50 (by decide +kernel)
  theorem end18_50_21 : Remainder graph18_50.1 s18_50_21 18 reps18_50 := by
    apply split_at [x12]
    have h : ends graph18_50.1 s18_50_21 [x12] = [u18_50_21x0,u18_50_21x1,u18_50_21x2,u18_50_21x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_21x0,List.forall_mem_cons.mpr ⟨end18_50_21x1,List.forall_mem_cons.mpr ⟨end18_50_21x2,List.forall_mem_cons.mpr ⟨end18_50_21x3,(by simp)⟩⟩⟩⟩
  private theorem end18_50_22x0 : Remainder graph18_50.1 u18_50_22x0 18 reps18_50 :=
    close reps18_50 [x18,x11,x21,x30,x32,x7,x8,x1,x3,x4,x26,x41,x47,x52,x42,x48,x53,x22,x23,x38,x45] [946013222715799936298399142248539, 946151871999683390547705184125127, 946013150180250759420390961840226, 946151871999683390547705184125126, 946151799464134213669697003716821, 946151799464134213669697003716822, 946151871999683390547705184125124, 946151799464134213669697003716820, 946151799464134213669697003716823, 946151871999683390547705184125125] sub18_50 (by decide +kernel)
  private theorem end18_50_22x1 : Remainder graph18_50.1 u18_50_22x1 18 reps18_50 :=
    close reps18_50 [x0,x18,x14,x2,x30,x32,x26,x1,x22,x23,x24,x7,x41,x47,x52,x8,x42,x48,x53] [946013222715799936298399142248541, 946013222715799936298399142248540, 946013150180250759420390961840228, 946013150180250759420390961840229, 946013150180250759420390961840227, 946013222715799936298399142248542, 946013222715799936298399142248544, 946013222715799936298399142248543] sub18_50 (by decide +kernel)
  private theorem end18_50_22x2 : Remainder graph18_50.1 u18_50_22x2 18 reps18_50 :=
    close reps18_50 [x18,x0,x11,x2,x21,x30,x56,x57,x25,x40,x46,x7,x26,x41,x47,x8,x42,x48,x3,x4,x22,x23,x38] [946013150180250759420390961840231, 946013150180250759420390961840230, 946013150180250759420390961840232, 946013222715799936298399142248545, 946013150180250759420390961840234, 946013150180250759420390961840233, 946151871999683390547705184125128, 946151871999683390547705184125129, 946151799464134213669697003716824, 946151799464134213669697003716825] sub18_50 (by decide +kernel)
  theorem end18_50_22 : Remainder graph18_50.1 s18_50_22 18 reps18_50 := by
    apply split_at [x12]
    have h : ends graph18_50.1 s18_50_22 [x12] = [u18_50_22x0,u18_50_22x1,u18_50_22x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_22x0,List.forall_mem_cons.mpr ⟨end18_50_22x1,List.forall_mem_cons.mpr ⟨end18_50_22x2,(by simp)⟩⟩⟩
  private theorem end18_50_23x0 : Remainder graph18_50.1 u18_50_23x0 18 reps18_50 :=
    close reps18_50 [x60,x11,x14,x15,x42,x53,x2,x7,x1,x3,x4,x21,x30,x31,x32,x26,x41,x47,x22,x38] [946013222715799936298399142248532, 946013222715799936298399142248533, 946013222715799936298399142248531, 946013150180250759420390961840200, 946013222715799936298399142248535, 946013222715799936298399142248538, 946013222715799936298399142248536, 946013222715799936298399142248534, 946013222715799936298399142248537, 946013150180250759420390961840203] sub18_50 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_50_23x1 : Remainder graph18_50.1 u18_50_23x1 18 reps18_50 :=
    close reps18_50 [x0,x11,x14,x60,x8,x42,x32,x2,x21,x30,x31,x5,x24,x39,x45,x7,x26,x41,x47] [946151871999683390547705184125116, 946151871999683390547705184125117, 946151799464134213669697003716790, 946151799464134213669697003716791, 946151871999683390547705184125118, 946151871999683390547705184125119, 946013150180250759420390961840201, 946013150180250759420390961840202] sub18_50 (by decide +kernel)
  private theorem end18_50_23x2 : Remainder graph18_50.1 u18_50_23x2 18 reps18_50 :=
    close reps18_50 [x60,x0,x11,x14,x8,x42,x33,x2,x21,x30,x31,x56,x25,x40,x46,x7,x26,x41,x1,x3,x22,x38] [946151799464134213669697003716793, 946151799464134213669697003716792, 946151871999683390547705184125123, 946151871999683390547705184125122, 946151799464134213669697003716794, 946151799464134213669697003716795, 946151871999683390547705184125121, 946151871999683390547705184125120, 946013222715799936298399142248530, 946013222715799936298399142248529] sub18_50 (by decide +kernel)
  theorem end18_50_23 : Remainder graph18_50.1 s18_50_23 18 reps18_50 := by
    apply split_at [x18]
    have h : ends graph18_50.1 s18_50_23 [x18] = [u18_50_23x0,u18_50_23x1,u18_50_23x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_23x0,List.forall_mem_cons.mpr ⟨end18_50_23x1,List.forall_mem_cons.mpr ⟨end18_50_23x2,(by simp)⟩⟩⟩
  private theorem end18_50_24x0 : Remainder graph18_50.1 u18_50_24x0 18 reps18_50 :=
    close reps18_50 [x14,x11,x15,x42,x48,x53,x2,x7,x1,x3,x4,x21,x30,x31,x32,x26,x41] [946013150180250759420390961840240, 946013222715799936298399142248559, 946013150180250759420390961840239, 946013222715799936298399142248560] sub18_50 (by decide +kernel)
  private theorem end18_50_24x1 : Remainder graph18_50.1 u18_50_24x1 18 reps18_50 :=
    close reps18_50 [x0,x11,x15,x8,x42,x53,x31,x2,x21,x30,x32,x47,x4,x23,x38,x7,x26,x41] [946151871999683390547705184125109, 946151871999683390547705184125108, 946013222715799936298399142248556, 946013222715799936298399142248558] sub18_50 (by decide +kernel)
  private theorem end18_50_24x2 : Remainder graph18_50.1 u18_50_24x2 18 reps18_50 :=
    close reps18_50 [x0,x11,x14,x8,x42,x48,x32,x2,x21,x30,x31,x52,x5,x24,x39,x7,x26,x41] [946151799464134213669697003716789, 946151799464134213669697003716788, 946013150180250759420390961840236, 946013150180250759420390961840238] sub18_50 (by decide +kernel)
  private theorem end18_50_24x3 : Remainder graph18_50.1 u18_50_24x3 18 reps18_50 :=
    close reps18_50 [x14,x0,x11,x8,x42,x48,x33,x2,x21,x30,x31,x56,x25,x40,x7,x26,x41] [946013222715799936298399142248557, 946013222715799936298399142248555, 946013150180250759420390961840235, 946013150180250759420390961840237] sub18_50 (by decide +kernel)
  theorem end18_50_24 : Remainder graph18_50.1 s18_50_24 18 reps18_50 := by
    apply split_at [x18]
    have h : ends graph18_50.1 s18_50_24 [x18] = [u18_50_24x0,u18_50_24x1,u18_50_24x2,u18_50_24x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_50_24x0,List.forall_mem_cons.mpr ⟨end18_50_24x1,List.forall_mem_cons.mpr ⟨end18_50_24x2,List.forall_mem_cons.mpr ⟨end18_50_24x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_50_0 : Remainder graph18_50.1 s18_50_25 18 reps18_50 := by
    apply branch18_50_0
    unfold kids18_50_0
    exact List.forall_mem_cons.mpr ⟨end18_50_0,List.forall_mem_cons.mpr ⟨end18_50_1,List.forall_mem_cons.mpr ⟨end18_50_2,List.forall_mem_cons.mpr ⟨end18_50_3,List.forall_mem_cons.mpr ⟨end18_50_4,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_50_1 : Remainder graph18_50.1 s18_50_26 18 reps18_50 := by
    apply branch18_50_1
    unfold kids18_50_1
    exact List.forall_mem_cons.mpr ⟨end18_50_5,List.forall_mem_cons.mpr ⟨end18_50_6,List.forall_mem_cons.mpr ⟨end18_50_7,List.forall_mem_cons.mpr ⟨end18_50_8,List.forall_mem_cons.mpr ⟨end18_50_9,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_50_2 : Remainder graph18_50.1 s18_50_27 18 reps18_50 := by
    apply branch18_50_2
    unfold kids18_50_2
    exact List.forall_mem_cons.mpr ⟨end18_50_10,List.forall_mem_cons.mpr ⟨end18_50_11,List.forall_mem_cons.mpr ⟨end18_50_12,List.forall_mem_cons.mpr ⟨end18_50_13,List.forall_mem_cons.mpr ⟨end18_50_14,List.forall_mem_cons.mpr ⟨end18_50_15,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_50_3 : Remainder graph18_50.1 s18_50_28 18 reps18_50 := by
    apply branch18_50_3
    unfold kids18_50_3
    exact List.forall_mem_cons.mpr ⟨end18_50_16,List.forall_mem_cons.mpr ⟨end18_50_17,List.forall_mem_cons.mpr ⟨end18_50_18,List.forall_mem_cons.mpr ⟨end18_50_19,List.forall_mem_cons.mpr ⟨end18_50_20,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_50_4 : Remainder graph18_50.1 s18_50_29 18 reps18_50 := by
    apply branch18_50_4
    unfold kids18_50_4
    exact List.forall_mem_cons.mpr ⟨end18_50_21,List.forall_mem_cons.mpr ⟨end18_50_22,List.forall_mem_cons.mpr ⟨end18_50_23,List.forall_mem_cons.mpr ⟨end18_50_24,(by simp)⟩⟩⟩⟩
  private theorem joined18_50_5 : Remainder graph18_50.1 s18_50_30 18 reps18_50 := by
    apply branch18_50_5
    unfold kids18_50_5
    exact List.forall_mem_cons.mpr ⟨joined18_50_0,List.forall_mem_cons.mpr ⟨joined18_50_1,List.forall_mem_cons.mpr ⟨joined18_50_2,List.forall_mem_cons.mpr ⟨joined18_50_3,List.forall_mem_cons.mpr ⟨joined18_50_4,(by simp)⟩⟩⟩⟩⟩
end
theorem checked18_50 : Pack.Checked graph18_50.1 18 reps18_50 :=
  Orchard.Stage.finish joined18_50_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_50LLLLL : passes 18 (((((reps18_50.take 319).take 159).take 79).take 39).take 19) = true := by decide +kernel
  private theorem good18_50LLLLR : passes 18 (((((reps18_50.take 319).take 159).take 79).take 39).drop 19) = true := by decide +kernel
  private theorem good18_50LLLL : passes 18 ((((reps18_50.take 319).take 159).take 79).take 39) = true := divide 19 good18_50LLLLL good18_50LLLLR
  private theorem good18_50LLLRL : passes 18 (((((reps18_50.take 319).take 159).take 79).drop 39).take 20) = true := by decide +kernel
  private theorem good18_50LLLRR : passes 18 (((((reps18_50.take 319).take 159).take 79).drop 39).drop 20) = true := by decide +kernel
  private theorem good18_50LLLR : passes 18 ((((reps18_50.take 319).take 159).take 79).drop 39) = true := divide 20 good18_50LLLRL good18_50LLLRR
  private theorem good18_50LLL : passes 18 (((reps18_50.take 319).take 159).take 79) = true := divide 39 good18_50LLLL good18_50LLLR
  private theorem good18_50LLRLL : passes 18 (((((reps18_50.take 319).take 159).drop 79).take 40).take 20) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_50LLRLR : passes 18 (((((reps18_50.take 319).take 159).drop 79).take 40).drop 20) = true := by decide +kernel
  private theorem good18_50LLRL : passes 18 ((((reps18_50.take 319).take 159).drop 79).take 40) = true := divide 20 good18_50LLRLL good18_50LLRLR
  private theorem good18_50LLRRL : passes 18 (((((reps18_50.take 319).take 159).drop 79).drop 40).take 20) = true := by decide +kernel
  private theorem good18_50LLRRR : passes 18 (((((reps18_50.take 319).take 159).drop 79).drop 40).drop 20) = true := by decide +kernel
  private theorem good18_50LLRR : passes 18 ((((reps18_50.take 319).take 159).drop 79).drop 40) = true := divide 20 good18_50LLRRL good18_50LLRRR
  private theorem good18_50LLR : passes 18 (((reps18_50.take 319).take 159).drop 79) = true := divide 40 good18_50LLRL good18_50LLRR
  private theorem good18_50LL : passes 18 ((reps18_50.take 319).take 159) = true := divide 79 good18_50LLL good18_50LLR
  private theorem good18_50LRLLL : passes 18 (((((reps18_50.take 319).drop 159).take 80).take 40).take 20) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_50LRLLR : passes 18 (((((reps18_50.take 319).drop 159).take 80).take 40).drop 20) = true := by decide +kernel
  private theorem good18_50LRLL : passes 18 ((((reps18_50.take 319).drop 159).take 80).take 40) = true := divide 20 good18_50LRLLL good18_50LRLLR
  private theorem good18_50LRLRL : passes 18 (((((reps18_50.take 319).drop 159).take 80).drop 40).take 20) = true := by decide +kernel
  private theorem good18_50LRLRR : passes 18 (((((reps18_50.take 319).drop 159).take 80).drop 40).drop 20) = true := by decide +kernel
  private theorem good18_50LRLR : passes 18 ((((reps18_50.take 319).drop 159).take 80).drop 40) = true := divide 20 good18_50LRLRL good18_50LRLRR
  private theorem good18_50LRL : passes 18 (((reps18_50.take 319).drop 159).take 80) = true := divide 40 good18_50LRLL good18_50LRLR
  private theorem good18_50LRRLL : passes 18 (((((reps18_50.take 319).drop 159).drop 80).take 40).take 20) = true := by decide +kernel
  private theorem good18_50LRRLR : passes 18 (((((reps18_50.take 319).drop 159).drop 80).take 40).drop 20) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_50LRRL : passes 18 ((((reps18_50.take 319).drop 159).drop 80).take 40) = true := divide 20 good18_50LRRLL good18_50LRRLR
  private theorem good18_50LRRRL : passes 18 (((((reps18_50.take 319).drop 159).drop 80).drop 40).take 20) = true := by decide +kernel
  private theorem good18_50LRRRR : passes 18 (((((reps18_50.take 319).drop 159).drop 80).drop 40).drop 20) = true := by decide +kernel
  private theorem good18_50LRRR : passes 18 ((((reps18_50.take 319).drop 159).drop 80).drop 40) = true := divide 20 good18_50LRRRL good18_50LRRRR
  private theorem good18_50LRR : passes 18 (((reps18_50.take 319).drop 159).drop 80) = true := divide 40 good18_50LRRL good18_50LRRR
  private theorem good18_50LR : passes 18 ((reps18_50.take 319).drop 159) = true := divide 80 good18_50LRL good18_50LRR
  private theorem good18_50L : passes 18 (reps18_50.take 319) = true := divide 159 good18_50LL good18_50LR
  private theorem good18_50RLLLL : passes 18 (((((reps18_50.drop 319).take 159).take 79).take 39).take 19) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_50RLLLR : passes 18 (((((reps18_50.drop 319).take 159).take 79).take 39).drop 19) = true := by decide +kernel
  private theorem good18_50RLLL : passes 18 ((((reps18_50.drop 319).take 159).take 79).take 39) = true := divide 19 good18_50RLLLL good18_50RLLLR
  private theorem good18_50RLLRL : passes 18 (((((reps18_50.drop 319).take 159).take 79).drop 39).take 20) = true := by decide +kernel
  private theorem good18_50RLLRR : passes 18 (((((reps18_50.drop 319).take 159).take 79).drop 39).drop 20) = true := by decide +kernel
  private theorem good18_50RLLR : passes 18 ((((reps18_50.drop 319).take 159).take 79).drop 39) = true := divide 20 good18_50RLLRL good18_50RLLRR
  private theorem good18_50RLL : passes 18 (((reps18_50.drop 319).take 159).take 79) = true := divide 39 good18_50RLLL good18_50RLLR
  private theorem good18_50RLRLL : passes 18 (((((reps18_50.drop 319).take 159).drop 79).take 40).take 20) = true := by decide +kernel
  private theorem good18_50RLRLR : passes 18 (((((reps18_50.drop 319).take 159).drop 79).take 40).drop 20) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_50RLRL : passes 18 ((((reps18_50.drop 319).take 159).drop 79).take 40) = true := divide 20 good18_50RLRLL good18_50RLRLR
  private theorem good18_50RLRRL : passes 18 (((((reps18_50.drop 319).take 159).drop 79).drop 40).take 20) = true := by decide +kernel
  private theorem good18_50RLRRR : passes 18 (((((reps18_50.drop 319).take 159).drop 79).drop 40).drop 20) = true := by decide +kernel
  private theorem good18_50RLRR : passes 18 ((((reps18_50.drop 319).take 159).drop 79).drop 40) = true := divide 20 good18_50RLRRL good18_50RLRRR
  private theorem good18_50RLR : passes 18 (((reps18_50.drop 319).take 159).drop 79) = true := divide 40 good18_50RLRL good18_50RLRR
  private theorem good18_50RL : passes 18 ((reps18_50.drop 319).take 159) = true := divide 79 good18_50RLL good18_50RLR
  private theorem good18_50RRLLL : passes 18 (((((reps18_50.drop 319).drop 159).take 80).take 40).take 20) = true := by decide +kernel
  private theorem good18_50RRLLR : passes 18 (((((reps18_50.drop 319).drop 159).take 80).take 40).drop 20) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_50RRLL : passes 18 ((((reps18_50.drop 319).drop 159).take 80).take 40) = true := divide 20 good18_50RRLLL good18_50RRLLR
  private theorem good18_50RRLRL : passes 18 (((((reps18_50.drop 319).drop 159).take 80).drop 40).take 20) = true := by decide +kernel
  private theorem good18_50RRLRR : passes 18 (((((reps18_50.drop 319).drop 159).take 80).drop 40).drop 20) = true := by decide +kernel
  private theorem good18_50RRLR : passes 18 ((((reps18_50.drop 319).drop 159).take 80).drop 40) = true := divide 20 good18_50RRLRL good18_50RRLRR
  private theorem good18_50RRL : passes 18 (((reps18_50.drop 319).drop 159).take 80) = true := divide 40 good18_50RRLL good18_50RRLR
  private theorem good18_50RRRLL : passes 18 (((((reps18_50.drop 319).drop 159).drop 80).take 40).take 20) = true := by decide +kernel
  private theorem good18_50RRRLR : passes 18 (((((reps18_50.drop 319).drop 159).drop 80).take 40).drop 20) = true := by decide +kernel
  private theorem good18_50RRRL : passes 18 ((((reps18_50.drop 319).drop 159).drop 80).take 40) = true := divide 20 good18_50RRRLL good18_50RRRLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_50RRRRL : passes 18 (((((reps18_50.drop 319).drop 159).drop 80).drop 40).take 20) = true := by decide +kernel
  private theorem good18_50RRRRR : passes 18 (((((reps18_50.drop 319).drop 159).drop 80).drop 40).drop 20) = true := by decide +kernel
  private theorem good18_50RRRR : passes 18 ((((reps18_50.drop 319).drop 159).drop 80).drop 40) = true := divide 20 good18_50RRRRL good18_50RRRRR
  private theorem good18_50RRR : passes 18 (((reps18_50.drop 319).drop 159).drop 80) = true := divide 40 good18_50RRRL good18_50RRRR
  private theorem good18_50RR : passes 18 ((reps18_50.drop 319).drop 159) = true := divide 80 good18_50RRL good18_50RRR
  private theorem good18_50R : passes 18 (reps18_50.drop 319) = true := divide 159 good18_50RL good18_50RR
  private theorem good18_50 : passes 18 reps18_50 = true := divide 319 good18_50L good18_50R
end
theorem valid18_50 : ∀ k ∈ reps18_50, Packing (Keys.row 18 k) := sound good18_50
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_50 : List Nat := [0x89a7ab56948b45737835a34626725817916a13b124068049023015,0x7ab78958a46745938b36a26825723419a15614b137069048035012]
def set18_50_0 : List Pair := (Classify.Pack.Term.reps18_50.drop 0).zip [.s 0x5000500050004040600240014026c030400210021012122200064020000200510019d,.s 0x1400160410000000291011000408040214000200000000040100040031011d017b,.s 0x9001100100012001109c0040a1009042101000623010100220162000204200708015b,.s 0x900080c01060446008000200014006401040024022201080080040802500028001800a9,.s 0x500110000000201000000000a112101020080002b100921200364000301300020048c,.s 0x10000000200030112050800010408032005960022030c000801220104012001dc0013,.s 0x40301060104000000470044020401082968020a005e00300000005601260c32011d,.s 0x30011010200360300090d081100350bc40231032303110030046a0a200200091d0973]
def set18_50_8 : List Pair := (Classify.Pack.Term.reps18_50.drop 8).zip [.s 0x10001000000000004000100060203010000030001000000790002027901050113,.s 0x5000500020106000401000024007d02010031004802622220041902000339040e1098,.s 0x50008080500020158003a040a006104000895064200222120020404220179020924b9,.s 0x501010007000101400000062803440004080804440020014c20220052032002ac031b,.s 0x5000800000013053000110302050208100016001204300000020604020124061f,.s 0x1100110092003209000000002100040836010600003030031000300a020002002e0115,.s 0x103000a0000000200000101000a006800160108011e04400000005405000140060a,.s 0x801000002001200d0040100010408002a048201060006005801000154012000d60413]
def set18_50_16 : List Pair := (Classify.Pack.Term.reps18_50.drop 16).zip [.s 0x900060508000900d1051100400220000a090400240104046400220104011021640200,.s 0x1000100000001000a030200020100000a0016000400000002020201780417,.s 0x3010100100122030009090241022101c1001903230211003004700a2000310311057d,.s 0x100022000000040900020c020102240001010000000443090402010218007a,.a 0xb1347a173690416723566802482534f45100123512350 0x200a0000 1 [0xc2000159a,0x830001789,0x2040c000028ab],.a 0xb1347a173690416726356804582534f41200152315230 0x20020156 1 [0x8000018ab],.s 0x30005000500010000000a002a0300010211c0002800080014012200000000018a0502,.s 0x600050000000200090029032800100014000a010e000c00000100000611020616]
def set18_50_24 : List Pair := (Classify.Pack.Term.reps18_50.drop 24).zip [.s 0x100030001000300000101000300280012008800360114006601220144000c01c00402,.s 0x5000100120410000100020902092200230843004400622022041b010300a901380013,.s 0x5011900100011000509041048100400100104005000260124222203021030055a0119,.a 0xb1347a153790814716828364560425f42300123512350 0x20060000 2 [0x3040800002579,0xc0000169a],.s 0x11001300000000000102020006012a010a090a080a010c000000060102016a0403,.s 0x2011200000000020208000132001600040000010c0000091401020032000b,.s 0x90000010a0130000000020021001005080000000002140501001101210e16,.s 0x60024002600000909002d0004002400100003000000000c400900030000100108]
def set18_50_32 : List Pair := (Classify.Pack.Term.reps18_50.drop 32).zip [.s 0x3002205220000091100140004026402250303010800000c580904010103010815,.s 0x5000300200020000500050905004001200a01002300082222094a0900021001000268,.s 0x1010020012400000001090000020001040100010029000000710822002001150879,.s 0x110000000805c809000043091101110401000106230400002100d2000200300213087a,.s 0x9000400040904001101d20000006b08000503062000000022021200010101033b097b,.s 0x4100040403210000022153010302041002216a02220146000400300058001a00160218,.a 0xb1347a163790614715266358480523f52400123412340 0x20080000 2 [0xc00001789],.a 0xb1347a163790614715266834580425f42300123512350 0x40060000 4 [0x3080408180000359a,0xc100018ab]]
def set18_50_40 : List Pair := (Classify.Pack.Term.reps18_50.drop 40).zip [.s 0xd04010001000000450248020601081002020a01121014000000561110205e0317,.s 0x300050000000200090123002001120014000a031600140000030000060006000a,.s 0x3001100030000000502480324001201140a0a001e001400000900000600000404,.a 0xb1347a163790814715828364560524f52300123412340 0x40080000 6 [0x3080a08140000359a,0x8100018ab],.a 0xb1347a163790814715828354660523f52400123412340 0x20080000 2 [0x80000159a],.s 0x30003000000120011001206000068001e030a050a000c00000000010001000607,.a 0xb1347a163790814715828345660423f45200123512350 0x20060000 2 [0xc0000159a],.a 0xb1347a1637908177268582436f6051514230123412340 0x60020567 3 [0x20102c0000259a,0x10000018ab]]
def set18_50_48 : List Pair := (Classify.Pack.Term.reps18_50.drop 48).zip [.s 0x20000000000010000010001020102001c00040000001e00000002011a0134031e,.s 0x40000000300000000002200020100001a000400000118000000040208090a000f,.a 0xb1347a1637906177825680536f6240514230123412340 0xa0040586 66 [0x2b040080000259a,0xf04084000028ab],.s 0x40006000000000309012b00620100080001100012000400000210000a0004090b,.s 0x2101220000000000040011050502210c200000000000150908022101161914,.s 0x2100000112000000040005050002210c100000000000150908022101160d14,.a 0xb1347a163790817782568364540312f35200152615260 0xa0040267 66 [0xa040880000259a,0xa04044000028ab],.s 0x400000000000102000000000802010804000100000000022400020020011b001b]
def set18_50_56 : List Pair := (Classify.Pack.Term.reps18_50.drop 56).zip [.s 0x10301120112000000040902002208210a510005006000000c710321005900200c0e,.a 0xb1347a193790845712858243640361f35200152615260 0x140020000 5 [0x480000156a,0xd91c05e8300c64500758804560c066e1002a810007679,0x28c100018ab],.s 0x4101020209210001402200011302621110011404480016043400300152012a0024011f,.s 0x6000900000140004102120328001a0004060a0006052c00000106000801200517,.a 0xb1347a193790458715828063461423f45200123512350 0x60040000 1 [0x810080000256a,0x2c20144024301410004679,0x14000018ab],.s 0x3000101050300010200200308040300c10219004102400030027904020478001c0c23,.a 0xb1347a1937906487168280536f6240514230123412340 0x20040586 1 [0x80000156a],.s 0x3001000000100030003000101000101c0000900500951003000050800003908121911]
def set18_50_64 : List Pair := (Classify.Pack.Term.reps18_50.drop 64).zip [.a 0xb1347a193790846716828364540312f35200152615260 0x20040267 1 [0x80000156a],.s 0x50005000b000100020130003001020422001c03200030041410120002011a01be0c11,.s 0x24008711010000110900430300010a090800000006115c10220000000201980211,.s 0x9090300010082004201000503010640c000520018052820240090000a011805280605,.s 0x30009000b000900d105000000000201680904002c0530051400120102040200360119,.s 0x110092001109000001002a0306110801060a0c1012031e003008000200015c0403,.s 0x3000500020003001301120010010a0568009400200124005a111207100002006a0413,.s 0x100050000000100050004004200020200000000080030002012120002000603640019]
def set18_50_72 : List Pair := (Classify.Pack.Term.reps18_50.drop 72).zip [.s 0x300000013013303000300000209c201320104001200300124003008060010003e081e,.s 0x50007000b000300130101016304020070019602080136017811120152041a01700312,.s 0x100013000100000101022300060032011202080822010200000942031a01780106,.a 0xb1348a153890817827567354660312f34200142514250 0x40020257 1 [0x1400001459,0x3080808100000369a,0x8000017ab],.s 0x10003000001070005000201040104021604c4002400200052031203040002067c0418,.s 0xa090600040384012600090000427402e400200311001212a002200108061009021322,.s 0x5000502050004000403240030002401050219023000301210041c02100208090601ba,.s 0x8090c000200a40024010c011100200005001500090008128004500208037000080191]
def set18_50_80 : List Pair := (Classify.Pack.Term.reps18_50.drop 80).zip [.k,.s 0x50101000100010002011102410300000801020022004600341012001000600196040b,.a 0xb1348a163890614805266357471523f52400123412340 0x80060000 7 [0x441000159a,0x808020201c00003789],.s 0x100010014000000901010100000100010000220806000000000006003a107a0101,.a 0xb1348a163890814826577123460435f45200152315230 0x60060000 14 [0x80000159a,0x244030100820003679,0x24200017ab],.s 0x110002010800c009000050080100020422100004070460002109c00143017805212241,.s 0x200040000000030911020003020028100409040222000c00000008014a00000c14,.s 0x203010500000001010901210206001001100214006601480000006a00080026010f]
def set18_50_88 : List Pair := (Classify.Pack.Term.reps18_50.drop 88).zip [.s 0x5000500000004010400140040006502000001001100111210006500080231040e04b0,.s 0x3011000020300090802210211011102c0001804000a520030121400620021040b265e,.s 0x90008010a0009002802c8020000000463010400100050001100900540001800182038,.s 0x5000500030003000000010018010802220094000c0352017211120100000409100b17,.s 0x5000300050001000300030018030000240814000c0372005610120000010000900002,.s 0x5000300050001020200030018032001200814000c027600761012010a010000b40308,.s 0x900110006013600210963080908410821040406070073000304e10c01001104290557,.s 0x500200142100000040042050400400022020014090822120108ed00200159020d2191]
def set18_50_96 : List Pair := (Classify.Pack.Term.reps18_50.drop 96).zip [.a 0xb1348a1935908458235771234f3601614250152415240 0xa0020000 14 [0x41801850171003c30100801410006679,0x150408c0000268a,0x408028100027ab],.s 0x201010400000000010a024102400102011002120032000a0000006800420108011c,.s 0x7002000400000014100000906003800080a12011000200000004e010c090c0c06,.s 0x10001001000000000009000803000200000004006200000101000101010038055d,.s 0x900004028000141008109054002100602080004280001601102008200100018040c0516,.s 0x300110202000009000001002600280018000c0132014200000900010a042c0309,.s 0x5000400040004000400000114007900000200000002401210000100080049010600bd,.s 0x5020400600005012004100a14005d0a49020008100061121100980c64000102112159]
def set18_50_104 : List Pair := (Classify.Pack.Term.reps18_50.drop 104).zip [.s 0x20004000000040091004000300010208040c00021600240000000a014a052c0508,.s 0x5020100410003010101000a10014a0108009008140376005e11120064001004480218,.s 0x90001030a01008101210100030101680108000400000074407600820522011a007a0608,.s 0x20000000000020000010100040132010a000001020108000000120010002e021c,.s 0x10001301210000080000000104013a0002000c0910014400000052010a11360a14,.s 0x200000000000200000101000100040038000001030000020800100011000c0123,.s 0x1400120000000000000800002d000502300000030100000011080003000101000f,.s 0x900060000000000240000002100210504000008030000001b0500020000190100]
def set18_50_112 : List Pair := (Classify.Pack.Term.reps18_50.drop 112).zip [.s 0x3000a00000000002100000403002202100000002200000d090500010000190201,.s 0x5001100080012090510090005058000000245040500222121006b000203200100023b,.s 0x900100900084b001a0000082200220403060100000009026203020020021b041b,.s 0x9000a030000420110000300010068000201980108050221220028000200220120071f,.s 0x2400000082210100001105008308000300091c000000000012200c0000000201540106,.a 0xb1437a1356715821206968023f2450834950354935490 0x40020126 1 [0x800001467,0x408100000279a],.s 0x30003001103010101000302010162000601c8090000380022013c091600000140001c,.s 0x1000000183002201010901010209020000085a00140024001201000006010000f40415]
def set18_50_120 : List Pair := (Classify.Pack.Term.reps18_50.drop 120).zip [.a 0xb1437a135690615120677824562483f23500345834580 0x80080000 1 [0x9140a0803c30003489,0x908020203c0000379a],.a 0xb1437a135790415716244835680625f62300123512350 0x4002035b 2 [0x20c0e10101000369a,0x40814000028ab],.s 0x1000300030004000001030164010c0208011401180000000c0116001202260511,.s 0x30003000900120000001206000068001e030c050c0000000c0000010001000607,.a 0xb1437a135790815716828345660423f45200123512350 0x8004035b 2 [0xc0c070402c1000369a,0xc080b82020000038ab],.s 0x201000000010001020102001c0008001e000000000002011a01320618,.a 0xb1437a1357908177248682534f4601615230123512350 0x40040000 6 [0x3080800141000369a,0x60814000028ab],.a 0xb1437a1357904177824680634f4520615230123512350 0xe0020000 138 [0x2c420170103780000369a,0xb410298000028ab]]
def set18_50_128 : List Pair := (Classify.Pack.Term.reps18_50.drop 128).zip [.s 0x1000000060000000803040004020a0008011800000000010000020034060b,.s 0x20000000040000000502100a04020808000000000000010004001008100932,.s 0x21000000060000000502200005002111000000000000131200021001010100,.s 0x8000c0011000004120202020104040000000000010020020000100215,.s 0x500050000002609050005000c01ac0204081100050022282806290a0001110411000a,.s 0x903090200200946000000002804026100200103000000490a6209000a210200206d,.s 0x110009002800c00901006c0900010100000a0004050021002801a90003022001390000,.s 0x3000200020000000400000002006102040100000000080c080002022000140079]
def set18_50_136 : List Pair := (Classify.Pack.Term.reps18_50.drop 136).zip [.a 0xb1437a135990816712858243640356f35200152615260 0x20020000 2 [0xc00001479],.s 0x500040004000000020000002900020402020000000c0800080001001102230079,.a 0xb1437a135990416715244835680625f62300123512350 0x80040000 8 [0x708090002810003789,0x382028000028ab],.s 0x30003000000010101000300210000002001d002000032002201240004030a00700018,.s 0x22000100010004000000201006003a030c120801000000000c01480304030a0207,.s 0x4000032100000510002101012801060a3400060000033e001204140106030011cc0008,.s 0x100010009002000000020000001000100020c040c0000000c0600006800060101,.a 0xb1437a135990816715828354660523f52400123412340 0x20080000 2 [0x80000167a]]
def set18_50_144 : List Pair := (Classify.Pack.Term.reps18_50.drop 144).zip [.s 0x9000500080101006200030033020000000196020c002a212208280622012001620109,.s 0x500000001000001010005019202020000000200040022002220240026010000600015,.s 0x300040000002201000002001c000801300000000002040004030a060f,.s 0x201120000020204000132001600080124000000000102051800340308,.s 0x303110010000008050a040300013302e20208010400300031084303220220021c0063,.s 0x2000401000000000802010204000100000000042200020020011d001d,.s 0x140008010800020000001009080202001100080c24000000060025040102240256,.s 0x4000d010800020000001800480302001102000435000002000055050002382000]
def set18_50_152 : List Pair := (Classify.Pack.Term.reps18_50.drop 152).zip [.s 0x20004000c014300000504044e0222041204080000000001000055051003220253,.s 0x300140008010400000904044e03230210000808350000010400040501003e0253,.a 0xb1437a173590415724564635880623f61200132513250 0x20000254 1 [0x800001789],.s 0x3000501050100002303000020001801c2001003210411003000680621000902260004,.s 0x30009000500010064000205020008002208c00029050d0020016801010001003a02df,.s 0x500000001000401050004000401e000200201002001000020000e03090018013601ce,.s 0x500010100010000004800090582040200044000044e032000820168045800220204020d,.s 0x100010107011002110001004004020032000e024200240022004a0552012005f80012]
def set18_50_160 : List Pair := (Classify.Pack.Term.reps18_50.drop 160).zip [.s 0x505000104000001040005001401e400010001004100220800007a0224000000150810,.s 0x11001001000000080000000800040000000002000004600008000100010233055f,.s 0x30011001000220003000000030803000000c6004000220440030b0800010004010079,.s 0x20002000100220000001100000070100080a100000000000080c09005800280c40,.s 0x900060c0905420141000200500012002108910648000021200a160101000001222089,.s 0x41011824090509105121000050001200030400064804200021009e0201103001242805,.s 0x1000090100104100000040000000020015060801250000000c0218111100062040,.s 0x21008101000541090011002010080e0202080208490211002100ea0044012001160a52]
def set18_50_168 : List Pair := (Classify.Pack.Term.reps18_50.drop 168).zip [.s 0x3000101000005010700020006004a020102cb004800300020031c011000280110009b,.a 0xb1437a153671284130696802482395f34500254925490 0x60020000 3 [0x860145018402c30082014101400007567,0x1010100000279a,0xc000018ab],.s 0x500000008050900200008000801d802210804010000200020011005000530001c02cf,.s 0x3030000120912002103000000020100c5083800500c6100300a180400001004000d12,.s 0x140006010104220000090900380204000900110c14000008410622043006130401,.s 0xc000a0309044b0000051100080065080003110014000000480000061100010206,.s 0x90020010308000240000104110200080c010c0a2200002022011c00280158049a0007,.s 0x30107000302080121000300120562000e09c8032200220022017c0422011001320a1d]
def set18_50_176 : List Pair := (Classify.Pack.Term.reps18_50.drop 176).zip [.s 0x1010000000000000b0001000105020000001600220020002201060402000200f20415,.s 0x4000090008000a015821010101040000000010241200100012000a0048140411c00005,.s 0x410100210a0109004921000200004205061000045000500030010a044a143a01200100,.s 0x800020042080000510002064004080060048a0a000400210001200314092000d60114,.s 0x1001000000010060401100008050400040000000000020302003e051c,.s 0x1000000006000000300a040024020a09000108000000000202030200380615,.s 0x5000000010101000600050380010402000302000800080012103c004400080248020d,.s 0x48210120001007000001030100140002082104000e0000004800421008021c060a]
def set18_50_184 : List Pair := (Classify.Pack.Term.reps18_50.drop 184).zip [.s 0x500030301000a012100110080026a0402011a000401220012103c05020010007e021d,.a 0xb1438a1358908178246772534f4601615230123512350 0xa0040000 66 [0xb0800c10002459,0x15040b80000269a,0xa04008000027ab],.s 0x5002402451100040000051030038c020102111000001218300813002002110208102f,.s 0x1080802001a0948000c00000422080300510203000001400432006000410109004c,.s 0x10001000900200000000300000100000c002c05060000000c0408015200060303,.a 0xb1438a135990816827457153660425f42300123512350 0x60040000 6 [0xc202c00002479,0x180000168a,0x8100017ab],.s 0x30002000600030000000500180065022c01240000000806030104022001010060,.s 0x901000800000000430022000100020020000204241003002103c0014301a803310020]
def set18_50_192 : List Pair := (Classify.Pack.Term.reps18_50.drop 192).zip [.s 0x5010401010000000100110083000201020110000200140012187400400140010e011c,.s 0x300050000002300000023000601120052060000360000050c04000100000a0107,.s 0x9090000080041022c00000511022300110106000000410052052000000200201c,.a 0xb1438a135990817825477235660312f34500152415240 0xe0020000 8 [0x19440194302d4202a4101fc00005469,0x54101740000268a,0xcc100017ab],.s 0x2050300010205010403080184017202e102100301000500b0007e00010278042c1b95,.a 0xb1438a163590617130253724678456f68200245824580 0x80060000 7 [0xc100e0603020003459,0x604024100027ab,0x480000189a],.s 0x110101008c00040900110004020500020100090009002101e000010018021a120c,.s 0x11008401010022080201001100000200840009040d010100e80415008102200684]
def set18_50_200 : List Pair := (Classify.Pack.Term.reps18_50.drop 200).zip [.s 0x8050000030013007000090182050401380044050c01040082405600020362003e0f18,.s 0x5210082000100031109008200020104105a1106000400a0408a0002030201380518,.s 0x410001200310010008210002000440090e1004000a01700030007204120158012e031f,.s 0x303000101011001110300000005c40010011000420030002200fa041201200020081d,.s 0x9000100080141004900010500010008000102040a0420100000fc0452001803b20207,.s 0x401000d0108050400000160051603031009021101150000007e004104680130230f,.s 0x800050000015100000540010400010001020100040000007c00400409000e234a,.s 0x3021101040000080303000000094000c0001102010044003010760045043102303242]
def set18_50_208 : List Pair := (Classify.Pack.Term.reps18_50.drop 208).zip [.s 0x3030001010000000102020000000000c000800048004401101012000500a000220080,.s 0x1100220141108c00410900140204000502005314010805002100e40020010903141043,.s 0x1100210142108c0241090014000400082005001403002100700ce80020000900010236,.s 0x3000a03080204000002000510030004790010011400000a010001000904350055,.s 0x50000010c01090004000400c200030010000d00100010003204080508010000dd,.s 0x50000040101110008000804da02000601040c00100010010200110010002a00dc,.s 0x2050300050003000103100188016000e300080308000500b0025602410020000a1e92,.s 0x1100940011000709000004004001010602080812100030021608040010011c1247]
def set18_50_216 : List Pair := (Classify.Pack.Term.reps18_50.drop 216).zip [.s 0x105000001000a0110001101810500040201060028002e0082405402420022003c0804,.s 0x3000001020002000200000001000a016a001e00220122000000240106001200720006,.s 0x908210062005001220001000000041022000408120440101200700c40002a0196001d,.s 0x50000010208030800400011038002400412000a040c00600082405a0040003a004a0012,.k,.s 0x20500050014004500000604007404400609040105000000117c0041021005240046,.a 0xb1438a1936908478246760412f4530715230132513250 0x60040468 7 [0x14402c3000258a,0x201030000027ab],.s 0x41000120140000010121000804005403031001000810700030001808510010001c104b]
def set18_50_224 : List Pair := (Classify.Pack.Term.reps18_50.drop 224).zip [.a 0xb1438a1936908458264760415f4230712350132513250 0x60040468 7 [0xc501c40282038100830280000658a,0x840203018200037ab],.a 0xb1438a1936906458042661574f4230712350132513250 0x60020486 1 [0x143018101420180000458a,0x24302010002789],.s 0x210180041401600102110011240240000401200803002208f3006a0960023001092407,.s 0x3020000660412083103000900022104c40439080000450030121d0c6008080610210b,.s 0x9008121050000006021000240010811020100062e000a008241f4040000060408061a,.s 0x812100001201012100010209020000000a00240024008241900006010001200415,.s 0x8121000003100b2100030104040428000400240024008240920100050a001a0019,.a 0xb143aa165890415803244635771326f35200125612560 0x40040000 1 [0x50808081800003689,0xa08140000279a]]
def set18_50_232 : List Pair := (Classify.Pack.Term.reps18_50.drop 232).zip [.s 0x901090005000600050063000218000300000a02281200039200060a060428000a,.s 0x90500000c000100040006106201011004002004201201019002080510011801c2,.a 0xb143aa175890815826347235660413f45200123512350 0xc0040000 3 [0xe8805d0c0ee1016410004479,0x1e100f41000269a,0x38080580000278b],.s 0x30005051100440003000208620110022004d2092900050010016003000011010201ca,.s 0x9001404050064000600040842006010220a01080808111210000409410011002c01c4,.s 0x210084000000060305110010050224002502000006008202b1040100000010000d0002,.s 0x11001001000000080000000400080000000001000000010469000202300004045e,.s 0x900120611012300060005106000440036000e000a0910121201240a06002210300208]
def set18_50_240 : List Pair := (Classify.Pack.Term.reps18_50.drop 240).zip [.s 0x2100820210006000051100000500211145021008040081401200930a40010001142152,.s 0x11001001000000080000000800040000000002000004600008000100010233055f,.a 0xb143aa195890648713244506361582f52300123812380 0x20020124 1 [0xc00001579],.s 0x30500000000040005026301000090100000200022030000900204000202120302,.s 0x50000110001010300080882001203230402002c0a080020011401010100023e02c6,.a 0xb143aa175990816823457253660524f51300123412340 0xc0020000 21 [0xc0800a0c0b61003810004479,0x2a080bc0000268a,0x120804c0000278b],.s 0x300030000000008002100020404000a020200d8002000200020000204010008013800c8,.a 0xb143aa175990816825347263560345f31200152415240 0x100040000 27 [0x8060122281041006f86009820005479,0xe8200f80000268a,0x88400801000278b]]
def set18_50_248 : List Pair := (Classify.Pack.Term.reps18_50.drop 248).zip [.s 0x501050100000900280011048800180001000000210444001100c10041040000382020,.s 0x1100000022008009030900000300020822010400060002008201b000000002404a001d,.s 0x90007000200420800000500410166100e000e081201101212002601540826090e061e,.s 0x100010041080000000002010000000006080001520000000c00540926000c0605,.s 0x5000400040041080400100182082000011c01080800000001009c00550008013204d6,.s 0x421006000050102000001460004022010031000007500000004114501000330021d,.s 0x3000300020200000000010000006400080002000000700c08000000010010016b,.s 0x221006000030104000002200146000400161000017400000004124601020234001c]
def set18_50_256 : List Pair := (Classify.Pack.Term.reps18_50.drop 256).zip [.s 0x500050004040000000064000800010000000100000c010079000000010015016b,.s 0x10524058a00090143110c01860cc003034a42002c062500a0095c1045042003164014,.a 0xb143aa156790416712344625880623f63500132513250 0x60060000 6 [0x240000178b,0x14203c1000289a],.s 0x20021008a000b01451100000100620c04425a000c05060082019411460422032e021f,.a 0xb143aa156790416713244635880623f62500123512350 0x80040000 6 [0x440000178b,0x908068202c0000389a],.s 0x200080000000305060002000200020000000001240402000200320219,.s 0x20002000000030002012600040002000000000122010400020016011a,.s 0x9010500000001000405120200000c0000000001160102040002080116]
def set18_50_264 : List Pair := (Classify.Pack.Term.reps18_50.drop 264).zip [.a 0xb143aa156790417725344625880623f61300123512350 0x80040354 33 [0x4040741000278b,0x20202c0000289a],.s 0x400080000050600020003020000010000000001240401000100320219,.s 0x40004000000020126000304000001000000000122020400010016011a,.s 0x9010300000004040002000002000c0000000000040004040002080013,.s 0x8002200910000004011040804014402a2001101000c050380005e10442130000a40c9,.s 0x110108008400030900100008000001020300040005008100b80000081802104007,.a 0xb143aa165790415712344625880623f63500132513250 0x20020000 2 [0xc00001679],.s 0x30000000900080041000000020000016200110528042800000104010901090028000c]
def set18_50_272 : List Pair := (Classify.Pack.Term.reps18_50.drop 272).zip [.s 0x8001800830000007009040502004602420004050c00081280050e04081160011045cf,.s 0x40c000c0101004b0018048800880202041506000005100000220014119902000405,.s 0xc00140000000700140980016c022110020a00020c12000308010511010022021d,.s 0x200110009008a01400900020310660c0200020406010c0082019800420822417c020f,.s 0x3000300030000000500430066008e0110030a01080300009c0002000201200710,.s 0x300010001000000050243000600900100020a00080300009c004a000801000100,.s 0x2011101010087000509010003106201000200000c010a00a004a60006001e03f40311,.s 0x1001100830009002b0900010305020002414a002e002c0082009e040810680004041f]
def set18_50_280 : List Pair := (Classify.Pack.Term.reps18_50.drop 280).zip [.s 0x1001100850000010209000223000200040102002e022800820594020010680110001f,.s 0x418008901010068091102810408100a0014060c040e108210260416119a417a000b,.a 0xb143aa165790615713266348580423f45200123512350 0x20080000 2 [0xc00001479],.s 0x3001100870000010209000021000211600114002e03280082059402000000010a000c,.s 0x9001100000101000502420804100200060a0a0006120000b60014010001020019,.s 0x2010000000001010400040102000200000000003600080102010e021f,.s 0x800140080004a0020091100820406000010060000060600824000000a116001360000,.s 0x4010000000002000802000201000100000000012200080008010e001f]
def set18_50_288 : List Pair := (Classify.Pack.Term.reps18_50.drop 288).zip [.a 0xb143aa165790617726346358480523f51200132413240 0x60060246 3 [0x201000178b,0x14102c0000289a],.s 0x300030000000a0044000300000162050603d005220120001201020002000203300918,.a 0xb143aa175690415725344625880623f61300123512350 0x20040354 1 [0xc0000189a],.s 0x1000900110400080600040106044612020201002008211210012c00440021033e03ce,.a 0xb143aa175690415724354635880623f61200132513250 0x20040254 1 [0x80000189a],.s 0x100050004000301020009008100060122110600220124001205120000016a00120303,.s 0x3000500060001000000090283000a0162010200220124001205000000012a11040010,.a 0xb143aa175690615725366128480523f53400132413240 0x8002013a 7 [0xa280310080602c20004479,0x40c03840080000389a]]
def set18_50_296 : List Pair := (Classify.Pack.Term.reps18_50.drop 296).zip [.s 0x60304000404200224002d00000260040800000300140802040604021800150474,.a 0xb1734a1356782353026869012f2450915480145814580 0xa0000236 1 [0x1b180285006100783012080a410006467,0x1a080a8100028ab],.s 0x60006000002000021020800000208006000000200140002000004003106100132,.s 0x500050411000001050124002101000102021000220814003e303009100028101c0312,.a 0xb1734a1356725363508280695f5140691240124912490 0xc000012b 1 [0x40a0051004a1c05e301145015080260c0564806420009478,0x101405620068300038ab],.s 0x900010009010a01600020000000210101000002110014023c0303003900290606,.s 0x500010005010000000120000000010001000002111414003d0003043800290404,.s 0x140001001201010921000000000100044400001020002811000202002800240101]
def set18_50_304 : List Pair := (Classify.Pack.Term.reps18_50.drop 304).zip [.s 0x2400011105000108210000000001000100000002000038140c1000002a000a0101,.s 0x500280121110c01000860002200210203040000220610243000101220001900040b1a,.s 0xa0002000000080042010121030100042202d200060004000c010000120110004c0202,.s 0x5001100100001010101000021080003000106002208140012202800220120017c0103,.s 0x110006002301c208010003000300620006098c09220100092208240022002000700d0e,.s 0x6030000050508002402210520003000c40019030002112411006806080031041e0838,.s 0x3030500040408022402250629001101c00219032202000c3802050620023004090077,.s 0x500040101020102080039000002010010000002110c080230002000310c100270]
def set18_50_312 : List Pair := (Classify.Pack.Term.reps18_50.drop 312).zip [.a 0xb1734a135990614723454806282536f61500123512350 0x20020124 1 [0x8000018ab],.s 0x60003000500020126000000020230004a0000000a0104050c0004020811020117,.a 0xb1734a135990416724354516860523f58200123812380 0xa0040000 46 [0x741000167a,0x21080a810002789,0x5c000018ab],.s 0x110108000111000008000a000002030001000000181210001e00000419010a0244,.s 0x30006000903080400030a04680002026200d0002001000028090c0005042800280489,.a 0xb1734a153672635301828069569145f12400254925490 0xe0020137 46 [0x48801bc7023860188502bc4006830006478,0xd8401cc300f02000379a,0x48200401008c000038ab],.s 0x280001100d084511080024000002210a01000006011504015c0301003900280654,.s 0x240001100d00041108086c000002010201000000010404005e0001043800280456]
def set18_50_320 : List Pair := (Classify.Pack.Term.reps18_50.drop 320).zip [.s 0x30021010900010046140a010e00020b0200c3002006300015013010010911033a0089,.a 0xb1734a153790814726848235660413f45200123512350 0xc0040127 22 [0x470c016100a010003579,0xc61003c1000269a,0x3808048000028ab],.s 0x30003010001030106000200030060010602c2002201220016006800200008025a0311,.s 0x240024000500011108006000000000080000000010002401001000001100020858,.s 0x1101040008000a00011100000004050001000000181410001e0000041902090224,.a 0xb1734a163572683360126948590815f82400142514250 0x60040000 1 [0x1440303034201810004457,0x20000018ab],.s 0xa000a004d0010060002010000000800710000040114000a440000024100110342,.s 0x5000a000c0011062c00110000010902300000001104100a440301020900210110]
def set18_50_328 : List Pair := (Classify.Pack.Term.reps18_50.drop 328).zip [.s 0x1200110021000200030000100000360042000009000102006a0004010200060503,.s 0x101000000010200000001000100000104000400220022002001060002010000fe0115,.a 0xb1734a163790614726456358480523f51200132413240 0x20000246 1 [0x800001789],.s 0x3010800010108000d03020400001001c00040032001310811006200210071003a00cb,.s 0x301010008010c004106000405001101c10401032100200418089d0023023002250175,.s 0x50008000c0309004800010664002101000010002104210c2002c90202007908000201,.s 0x30000110031090300040002000003200042002000000838080e0901020001360057,.s 0x9000000090000006c03010500200005040411004100200010026d040004010818009b]
def set18_50_336 : List Pair := (Classify.Pack.Term.reps18_50.drop 336).zip [.a 0xb1734a193590648724838052661345f51200142314230 0x40060000 2 [0x21004101430003579,0x81000167a,0x40814000028ab],.s 0x9000500400406000c0041000000040a0006090000004801620000000102102026,.s 0x11010a0208020102010800000001010c3100020000047908140020043108140757,.s 0x11000a0209020102010800000001010c30000400000459081c00200411081c0050,.s 0x50009000c004100400406000000020a0006080000002801020000000101102046,.s 0x9030900410040000200000002000906080000042904080200000101042052,.s 0x500000005030101200000044c002003020411004100200010016e040902010828009b,.s 0x103110115090209020024000002210043002500000a6101780301003908200554]
def set18_50_344 : List Pair := (Classify.Pack.Term.reps18_50.drop 344).zip [.s 0x4101012111010109020900100e0002020304820065212006600278020100390030059d,.s 0x101000302004208030201000100660022010608420022012a00300154092201d40105,.s 0x8000302020a0000440002210100200820034e00000006002801000002010600e00017,.a 0xb1734a193790458725848062361324f45100123512350 0x2002012a 1 [0x3040c00002679],.s 0x300100011011100040a000400001001c0080100440320004000040c00003900180887,.a 0xb1734a1937906487824680536f6120513240142314230 0x2002058a 1 [0xc00001579],.s 0x41010b0409010c025021110115001100211215046022220450001d0050012801122506,.a 0xb1734a193790647725868042361324f45100123512350 0x20040000 1 [0x304080000256a,0xc403080c10003589,0xc000018ab]]
def set18_50_352 : List Pair := (Classify.Pack.Term.reps18_50.drop 352).zip [.s 0x10111001100010900000000000100010000220000003808640814000e000a0101,.s 0x100010003010003000000014201020106002200000118007c0014002a010e0212,.s 0x100010100000001000001000000010100000300000039006c00030069003c0202,.s 0x11100060200080003090200000000000a5100220000042108040020040908040131,.s 0x11101060200080003080200000000000a50002400000461080c00200449080c0636,.s 0x100010100010000000001000000010001000300000029007c00030079002c0404,.s 0x2000a000000000053000000020460080a001200000400000200220108056a000a0003,.s 0x50000020009009000210642000a0132080006060022002011100102000201340200]
def set18_50_360 : List Pair := (Classify.Pack.Term.reps18_50.drop 360).zip [.s 0x6000303130120000500050040096001261310000600000136007e08060110012a0413,.s 0x60082008002021800110500e000601022000a0a0a00820300410200061020013a0101,.s 0x302030202011100910008018105620060000806240312001200720106002a01ea0a1d,.s 0x1100110000003200000000010208020002000400001812001200740800000801100017,.s 0x20381031102120105110100810964001a0012122e0090001641680802010003ea081c,.s 0x8100010505000111100182018201030001122c00810004015200080018010e4dc5,.s 0x303110000050001030008000809920361100800200a310030104401000001030a00df,.s 0x5051100240003001008a0010802810402030400010035006008000008011209d6]
def set18_50_368 : List Pair := (Classify.Pack.Term.reps18_50.drop 368).zip [.s 0x1400140001000600140880014e02810e0203000a00000401020001020800260b18,.s 0x8201080003000011000003000604804148110a0012008200b00000041201220808,.s 0x80008000905840144050c00800c000101000000280008068000100051242000044212,.s 0x5000000000300200021004105060080100003000020002200900404000201020a09,.s 0x5000a000300200011008201000586090603000020000a00980404000201060b0b,.s 0x30382010811000101110001040412036140410028003900b0013001051408003a4215,.a 0xb173aa156890816823577263460435f41200132513250 0x20020000 1 [0x800001459],.s 0x30380010411000102110001050015036110310028013800b108580103447902381325]
def set18_50_376 : List Pair := (Classify.Pack.Term.reps18_50.drop 376).zip [.a 0xb173aa165990814825367234560524f51300123412340 0x80020000 6 [0x1020100000248b,0xa20050c040404c10004679,0x2020280000278a],.s 0x210000000405000004000800a4000210000208002010100020000002080051000a00cf,.s 0x300060126000501140005060100700c01007100050011023808d90803062904240430,.a 0xb173aa165990814826357253460345f31200152415240 0xa0060000 21 [0x1f040680000248b,0x404014140f430003679,0x150c0882000278a],.s 0x900000022050001400011088900100301002000210611113008d10800100904180011,.s 0x500090008050300510018048000d106040981032406100c0802040000140002130162,.s 0x20100008a0003004009000203006204940000091204820110009400540032416a0a1a,.s 0x1008105050001090800820082010200010a3100880008018600110008010248c0]
def set18_50_384 : List Pair := (Classify.Pack.Term.reps18_50.drop 384).zip [.s 0x10011011101210101001002830d000008000a06220a28003201aa0016010400fa080c,.s 0x20010500050100010100010043000001000d000022220a001a00342016000208fa0101,.s 0x50004008209090182091102e00100000a4152063000900010008a000c00080918080a,.a 0xb173aa1658803277354660523f3410591240124912490 0xe004012b 2 [0x83002020030100200000448b,0xc90044800fc70224602b4501e44008430007689,0x34500c440124300c42000479a],.s 0x11051101540002000000210a4500100101029103010039101009d40001041800280099,.s 0xa08030042000002600000020300020178000c0c0000000122001a0812100e01260316,.s 0x410001500050003000808a6010801830403000403040271001608010019003e08d6,.s 0x6001100110003000500050042094200001218000600060078012c0900000001040204]
def set18_50_392 : List Pair := (Classify.Pack.Term.reps18_50.drop 392).zip [.s 0x503010500050300020018008900d1000401a000210322108908610000002800150502,.s 0x503000500050300030018008900d1000500a100240324004800150000100108010700,.s 0x3030300060500022000090484000100290070002200220421021105040000000d0131,.a 0xb173aa195690845826357253460314f31200152415240 0xe0060000 116 [0x94100580000248b,0x23840048501d830003679,0x4c3011c2000278a],.s 0x101000002008000050900028200060032000200240a8401584108004e0114030c0106,.s 0x20004000080000004000000006041212020009140000000021010000090078012a0001,.s 0x2100610009000000610000050004000000000114000000005900021400003900020201,.s 0x8001431189140401421809018404900205102914210a024000027d002008700806229f]
def set18_50_400 : List Pair := (Classify.Pack.Term.reps18_50.drop 400).zip [.s 0x81004011081100004111000205041003090801140200a040700014000410280a0c0b5d,.s 0x411188050400400909008404900300000014000aa10808088800000001000430bb,.a 0xb173aa19579084582735f734036012614250152415240 0xa0040000 168 [0xc20070408c0000348b,0xc2000168a],.s 0x100010041000008000000010000000002000408000000015a010200540826000c0207,.s 0x1000100c0002109010900000104020000000808240c840052401a00400820011c0011,.s 0x500000111002108010010098201080401000800010604083001780020002000160ed0,.s 0x2050310014200210103001108800209044400390823060000b914700064003802082d5d,.s 0x28103900040140001011818088802900244001808240a0010510a0900621021101b2035]
def set18_50_408 : List Pair := (Classify.Pack.Term.reps18_50.drop 408).zip [.s 0x1010000800003000109000201010000920000002409840058401a0022005801220a0b,.s 0x2100610009000000610000000005000400000214000000005a01061400013800020204,.s 0xa0000011041100000111001109084802000000000200a0003100020004100002000a5f,.s 0xa50040008c1103004118001100001902040580140409241071020c00010000002b0b59,.s 0x11001101020000002100000603090a08320800000600000048017c0506002201300400,.s 0x203031600460005012400050405006808400061082000030450009805600019000d296d,.a 0xb173aa19579084782537f726060314312450152415240 0x40020158 6 [0x80000148b,0x3080408140000368a],.s 0x5000000030101001100800102018008020006030600520124000a000201280b1c]
def set18_50_416 : List Pair := (Classify.Pack.Term.reps18_50.drop 416).zip [.s 0x10200008503050100090200060084010002c800210aa40209016200180058110649d0,.s 0xc200a1104309051800028209041020404c1800122400284158094a01140204081d,.s 0x49500410c000101091008c8001002021001082400801051000400640010001240db,.s 0x4002000210021000908090081000000010002060000b100010c00001100040164,.s 0x49401460c000503091108c100200005102008200081002000940041180004302463,.s 0x500050004010400050001007901010201000300020230007900080031011e04b9,.s 0x42400640006012400240044006904040080080003000021000e0c43023000280515,.s 0x4910042092103000921054309020122080a082406a6117801100040000250480716]
def set18_50_424 : List Pair := (Classify.Pack.Term.reps18_50.drop 424).zip [.s 0x11001001060000020400000201002909080a310002000004790801002000200a150455,.s 0x11001000060000020500000201002908090a300004000000480a1d0020041108090150,.s 0x50381008300000905180000a201440008120400241224115840480002020041580317,.s 0x50001000300080084000003810402000403040270000400010001012609d0,.s 0x10000220083010110050006038100060992034a120600040066002a005603200328010c,.s 0x101030002000101030102030101000090004e0044002400740184014e000600fc0200,.a 0xb1a34a356790615713255806482436f61200142314230 0x60060000 7 [0x10402c30002479,0xc0000178b,0x10302c2000289a],.s 0x101280082100300000007118009061006004a12440020014402140002020601fa0305]
def set18_50_432 : List Pair := (Classify.Pack.Term.reps18_50.drop 432).zip [.s 0x3000300030002030000030160000c0096000a0190000600740100010c01000007,.s 0x812000010111010004008101000902000222000002002400de0006022a01680317,.s 0x301090100010200060301110100621104030200440022015001e00002000600f8001f,.s 0x1000100000301000001000101020004010400420020001600140002010001fe021c,.s 0x1100030011000300011800030008060096050000061006005605f00000002201060002,.a 0xb1a34a356890615805235726471436f61200132413240 0xa0080000 7 [0x61807c50361008430004489,0x1c2000178b,0x5c0000179a],.s 0x50005000000000000002e001000100222100100010101020000f003080001000401d7,.s 0x500140008090200040908001000031802000800910400010200050200022602ce]
def set18_50_440 : List Pair := (Classify.Pack.Term.reps18_50.drop 440).zip [.s 0x100000600040000000201080008031003801810000402010050030800500009020a07cb,.s 0x50005000000000000002e001000100222100100010200010100f003040001000402d7,.s 0x300030001080009000000030003040301d000420401001310320003002103200728,.s 0x300030000090108000000030003040301d000420401001510340003002103200728,.s 0x11010200811000000500810024040801000a000102020000bc0000001a00320208,.a 0xb1a34a365790615713266148580423f45200123512350 0x20060126 1 [0x800001479],.s 0x4000002100001220010001000008041002011200000004010200460016010200620119,.s 0x12008100050009000410080082020206900a0000090621002c0400000801104254]
def set18_50_448 : List Pair := (Classify.Pack.Term.reps18_50.drop 448).zip [.s 0x12008100000025000410060082000104900a00000804080114040102000032404f,.s 0xa00050011090100080008110210030693000408040460001e02040010010201d3,.s 0x103030000000c00470408010c030202810482004000200580021202410020031003cf,.s 0x1100030000004100000900030000060090050200061002014600f00004012001000103,.s 0x30305030402000009020a00080012036114d80044050002e9111600000451050e010e,.s 0x40000000002000400000a0066000002020040000002000000010000410021052e0200,.s 0x5001200020005030100110840002a12000006080403d0010400000102026c010c,.s 0x40000000402000000000a0066000002020040000000000200010000410021052e0100]
def set18_50_456 : List Pair := (Classify.Pack.Term.reps18_50.drop 456).zip [.s 0x4000002011001100042801000010000106020800000106000a086e0812010c12660506,.s 0x400005000100040010210000050011050002040022240000580005000801610100093e,.s 0x100021100480804010009030000040303400000004308700021004302301231021b,.s 0x600050000000103000068000003430809000002080249001200040021000a0e16,.s 0x240024000500011100006000000000080000000040002401001000001100020810,.a 0xb1a34a3759908148234571524f4601613250123512350 0x80020000 14 [0x3810001679,0xe18060804020600000468a,0x1c1000178b],.s 0x1000110100090008060001000000000202000000030260002c0000005902150502,.s 0x5000105110148050a0022094000110423100300030963284003f80400015800040914]
def set18_50_464 : List Pair := (Classify.Pack.Term.reps18_50.drop 464).zip [.s 0x12001400240903000a082000000022005300000005080003220300010000120000,.s 0x500030000000904410502011600100201005300010055040401d200040100011a0ad9,.s 0x3090109080c0142044005090124120001001ab10060000200690011034000390012041c,.s 0xc00000042110c0044140900341111202012200006054008010a000300000001042205,.s 0x500010009000a04420501011500110104022100210028045901d001000059021c0312,.s 0x5000905090500006c00410135001105000a010009046806b901de0202022000110f01,.s 0x6000c000000650600006600000063080800000500020101020300000100040114,.s 0x204010200000021030a004200000360084100000545002910220440004000040810]
def set18_50_472 : List Pair := (Classify.Pack.Term.reps18_50.drop 472).zip [.s 0x120011002100020003000008060022005600000902010200660004010200060903,.s 0x500090302000000140212006011000243025100050005006500f00200054901020116,.s 0x500840014002400032804006600900200040322000801020403220004000800024154,.s 0x900050900000000600000001400110005061100030003006500f00400030001020104,.a 0xb1a34a3856906148042661374f4520715230123512350 0x4004012b 1 [0x21404200c2000378b,0x40c0810140000379a],.s 0x41000020010020000528010000100201060310000000060130136209000022116a0009,.s 0x30005020002090009000100110011006106090005050002f002d800000051060c0304,.s 0x141000500050000042220090104001101050008001101d8044000d62461041902390312]
def set18_50_480 : List Pair := (Classify.Pack.Term.reps18_50.drop 480).zip [.s 0x40024002400010800006000000000040000000800000900020040001801000018,.s 0x30000010003000003000300030002010800d60022002000180112010200200010011a,.s 0x100011000108000800000100000000010000000000005900040003006900340006,.s 0x103030500000020020a001200000260044000000040044000020545003108220018,.s 0x600040000000102000070000002430808000000040021001202080249000a0018,.s 0x300011100480800000208030000040200420000004010400808004300210021001e,.a 0xb1a34a385990817826457243560513f51200142314230 0xa0060000 18 [0x44300a0803c10003469,0x980000167a,0x200000178b],.a 0xb1a34a385990617805267243561345f51200142314230 0x20080000 1 [0x30c0820002489,0x81000167a,0x80000178b]]
def set18_50_488 : List Pair := (Classify.Pack.Term.reps18_50.drop 488).zip [.s 0x210081010c00020460040c002400811000022812210368000801c8044100110030013e,.s 0x6000c000000640600006600000062080900000300000100040500020101020409,.a 0xb1a34a3859908168264560435f4120713250152315230 0x2000015a 1 [0x810001479],.s 0x120010002000030002000008040022004e000000040102010209020102016e0119,.s 0x90502000100110011000a014411000303084000050400027109de0000006900020206,.s 0x12001400240503000a08260000002200420000000502010b2009000100011a0108,.a 0xb1a37a356880327715465602469123f34100124912490 0x80020000 7 [0x14200d0c070405410004589,0xb080b0201c0000379a],.s 0x10000010101000301030003000000000002009e00060000007400580056012001280006]
def set18_50_496 : List Pair := (Classify.Pack.Term.reps18_50.drop 496).zip [.s 0x81000c12000020000a0080100200020680120000200400010204010000103e4046,.s 0x300060108000c00800504000401640063021800200120021001040104063100240bdf,.s 0x50000140020000603040040002002830603002008450009003008000210010808ce,.s 0x80010020400100084000c098000060202061006000804024801000050203109364342,.s 0x30011080800100188082105010a0004430010002200230469022504000880001b033a,.s 0x505000016082000110883050000500021100100050160202307d30802082902190028,.s 0x1000181018200001b1100800c0a0081100300851244004100000530006009080012090a,.s 0x30010080e00110088082005000a010442051400220020089104000403007102310139]
def set18_50_504 : List Pair := (Classify.Pack.Term.reps18_50.drop 504).zip [.a 0xb1a37a356890816823577124660325f34100152415240 0xa0060000 7 [0x31c02c601d140ac402d0c09420006459,0xc2007040340000379a],.s 0x140514040000030c00030000191859120401850022004102990023000004090a150006,.s 0x110011000c0003082003000100180014040584002400240071080c0402003000110020,.s 0x5000200020012030104280009062401840011008500080ac10300049802100128,.s 0x10012000301210000050109020402000a045c00500982002009800002000200f20410,.s 0x40500000a00820503004100020400099c002200400102202000000008090c010e,.s 0x8100811200000418120080002e020100800a0002001210010c0009000011284344,.s 0x500200024002405040004006a0001020000080808028100040c040220010c0add]
def set18_50_512 : List Pair := (Classify.Pack.Term.reps18_50.drop 512).zip [.s 0x5001505000021000303000050002201801002000c08d5026500280800002801180910,.s 0x1103050020030603060006004a008106c100480a800020011e0801020010340a02,.s 0x840300110100011101000300041104094600420004018001160002010001ba001d,.s 0x60081000200010a1000810000018a080a0a0000040102080a0002000000be0008,.s 0x3001000230021002005000a01014200040114000a000000d808940c06010a05640406,.s 0x2030103030101030300020100018800cc0048000a008200ac0006011801740302,.s 0x1001100100311009206000800000a0581081000440820004102100244003101240001,.s 0x20201030c0003004200020408001a036104910004000104540b38024500380b0000df]
def set18_50_520 : List Pair := (Classify.Pack.Term.reps18_50.drop 520).zip [.s 0x10094000003000c110a1108880001058504000a42002004180213044400200815414b,.s 0x11001100450021002105000000110a0223080100050900007001d605000011010c0a01,.s 0x90003000c000a00d2050200080028022308910001000504080ad803040010020008dd,.s 0x1d0900046000210943050009111211000528110003084308b500f00000012802012504,.s 0x100010011009300010500050000020102000a00080092089c0000000201740807,.s 0x302050021000001050a000000002a01600211000000010278002809140220111c0206,.s 0x100018801000912008a000801010c0304030891004204410805023400620170000d142f,.s 0x11008a0030090009001009090009000800181400410403003005e9000201310000023a]
def set18_50_528 : List Pair := (Classify.Pack.Term.reps18_50.drop 528).zip [.s 0x1100810030090000200900090010190c010209005009c81030011a040100000421113e,.s 0x300010003002000010300040600800018000a0020008a0090040400020156000b,.a 0xb1a37a38579081582756f716060423413520123512350 0x4000035b 4 [0x2080808080000348b,0x18603080408080000469a],.a 0xb1a37a38579081582756f716060423412530132513250 0x20000000 2 [0xc00001479],.s 0x1000000051008001200c20008100110e00000906010908083008ca04230061083449a0,.s 0x1000000800090019304010c000400000200020c00000800681848005000080948000f,.s 0x10001002100030012080000030c0a0010009600060006017801600542000a11320102,.s 0x100000005008100140424008000480603021006010008006009d0054000080000409c]
def set18_50_536 : List Pair := (Classify.Pack.Term.reps18_50.drop 536).zip [.s 0x10000a5009300810c080c020000090118900c0400200019001204040020081000d8,.s 0x12000a4009501800c050c050050010100010c030820001800d40415003000005868,.a 0xb1a37a38579041780627f746061235413520152315230 0x20040000 2 [0xc00001589],.s 0x1000110011000000080910000100000800000000000402007800040022006008000a2e,.s 0x9200480090099100200c030c00042018490c0001001849000805210001083c404a,.s 0x11000001520081080008010c2100810a01101806030003007100f100021021041a0631,.s 0x300820083000006000a0100440184001a0c0600000118084000000002119c0005,.s 0x830082010006010a000046008600020c0000080002104600020100096a001e]
def set18_50_544 : List Pair := (Classify.Pack.Term.reps18_50.drop 544).zip [.s 0x100860082000106090a000001024501850c00000210680019000400191a05435b,.s 0x500010000000104010009000100610201010100050000007902dd000202b800190330,.a 0xb1a37a385790415806257162462345f41300123512350 0x20021ab8 1 [0x2040c0000269a],.s 0x1010000000000000001000000000002010001080000002401200102000600300012030f,.s 0x120010000300000101000200000106001a004e0000080a093000240022012000600a0a,.s 0x11024400a500000c20058400000603041006090808008008d00004003105044854,.s 0x11004500a401020c2105840000070100200608090000b0081c00200400001548b0,.s 0x1110041000a080800b008000503040208990022044010510004006300200021082b]
def set18_50_552 : List Pair := (Classify.Pack.Term.reps18_50.drop 552).zip [.s 0x9100000040008801080ab00c01140004021008140004011849002b002308680a280017,.s 0x8101000008008101090030040011000401000114210443082808f90061100000232034,.s 0x1010101810921012401000c00002000210801004403411051013a05600048001a1417,.s 0x500010003000000080002003202020094000402040070010400040130011804de,.s 0x1010101a30924082001000c0500100201181000420040085106180c60005804161031,.a 0xb1a37a38599081682657f712060345351420142514250 0x40020000 2 [0x1c10001479,0x80000148b,0x81000167a],.s 0x2400c60921092109090c000030022018110042030308a006210500001104010000,.a 0xb1a37a38599081682657f712060345341520152415240 0xe0000000 42 [0xa0200c8000c41000348b,0xa430160200f81023c0000467a]]
def set18_50_560 : List Pair := (Classify.Pack.Term.reps18_50.drop 560).zip [.s 0x10002a4090001200100090010110504001100600843003108290c60002100101533,.s 0x10000a40900002201000900101104010020006009480001001a0c41001000281113,.s 0x3000100020012020003010444018a0112000a00860004004800080548009a010e,.s 0x109850108008401410404110408500201000514010101044500f600510059002608c9,.s 0xa00090003014200030300000609800148000a000a008000ba0000040001040109,.a 0xb1a38a356790416713828064562534f41200152315230 0xc0060000 22 [0xc080140000247b,0x68c0261407e2013830004579,0x182006c3000289a],.s 0x900000080098600140a0c00810225010402800602020202e8000500080229100e489c,.s 0x1030285010402020024140c0184004504640030120001400641101d0050037100040021]
def set18_50_568 : List Pair := (Classify.Pack.Term.reps18_50.drop 568).zip [.s 0x90000000000200081000900810504001000020606000201000072000203020134091d,.s 0x8100031100001200090081050001380102120000000104009e0002030001220804,.s 0x810009000a01080482140a00810003129812000401000500350003102003300622,.s 0x300000003000005000200020024000200c9002000090228082a02000001010402d6,.s 0x50000050005000400040040002400000600000400050249012c00010200013201d0,.s 0x30000010000050300000200020006010004d2002000200219010400010020001201da,.s 0x95001500001205000e0984085401020c8312040000005901080a040000011c4290,.s 0x905000802008101190421000900c00201000406030061203100f9040002000419023b]
def set18_50_576 : List Pair := (Classify.Pack.Term.reps18_50.drop 576).zip [.a 0xb1a38a356990817825467235660312f34100152415240 0x60040000 8 [0x84014301420003459,0x2c0000147b,0xc0000178a],.s 0x50000008c090300000a00002000110005048000030201008502e000040121100c0118,.s 0x3030000080300000103000000000000e20009004800c0043010120105040000241000,.s 0x3030002000300000203000000000000e20009004800c0001012100004002012121000,.a 0xb1a38a356990814826457123660415f42300132513250 0x140040000 242 [0x2120805980000247b,0x248801560c077210123810004579,0x1800803440000278a],.s 0x60014040a00000811000000390a18044404140000060200280401000000110200022e,.s 0x500040805000410001101a800410601040100210644042902dc00020a31001a0331,.a 0xb1a38a3659908148245660412f4530713250152315230 0x2000015a 1 [0x800001679]]
def set18_50_584 : List Pair := (Classify.Pack.Term.reps18_50.drop 584).zip [.s 0x90080000000041187121400810224000402800606120202e2000100000a1810080026,.s 0x90000001a00810c000011001100810900000106030003007000e9000004000401020c,.s 0x303060502000300030003004000280070009a000601000066097a010000002164021a,.s 0x100010002000a019305030201040a01521092004200240034010801560028005e0209,.a 0xb1a38a3659906178052672356f6140512340132413240 0x80020000 14 [0x340000147b,0x30c028205420003489,0x280000178a],.s 0x3001405050021000500040046014202220a51000408550140000209040200011a01d4,.s 0x9000500000005038100120080012400030882060c00c11214011e000002010002404c,.s 0x30000022101000300000300030104001600da00220824003001140818012a00100419]
def set18_50_592 : List Pair := (Classify.Pack.Term.reps18_50.drop 592).zip [.a 0xb1a38a365790617723868052461425f51300123412340 0x80080000 7 [0x102815100f0600c20004459,0x908060200c0000389a],.s 0x50080030300030a120080010600a008840a0a0022018800a601000100105c0013,.a 0xb1a38a365790617723868042561524f41300123512350 0xa0040000 11 [0x4c10001459,0x842000147b,0x101402440140c0182015040380000689a],.a 0xb1a38a3658908168246760425f4130712350152315230 0x4000015b 1 [0xc40106040806080c00005459,0x30c08100c0000379a],.a 0xb1a38a365890814827467163540352f31200152615260 0xa0020000 22 [0x4c2018040280000347b,0x24100d810310c05420004569],.s 0x24000605050003040100021140005210220284000400440060030201000111001004df,.s 0x1000000100091009105200c81060400100108064409040020081400080162189c041d,.s 0x2020400100000011400000a0000300561020900000d11020008140011026909240106]
def set18_50_600 : List Pair := (Classify.Pack.Term.reps18_50.drop 600).zip [.s 0x1000000050200000603040002001800820042004000200100030400440020040410d8,.a 0xb1a38a3756906177258680524f5130614230123412340 0xa0000000 34 [0x1e0c02010250809400004459,0x140403c0000247b,0xb0404c0000289a],.s 0x2000852402110601141205030508690545028100220402063904182210086119040217,.a 0xb1a38a37589081482746f716060523513240123412340 0x80000000 42 [0x1820200000247b,0x30801020680000369a],.s 0x100a10001001401940c240980001a0f0102090a00015000090938000000780810484f,.s 0x909240124001400d105050905107004000000004100440a3800c1082000000800181b,.a 0xb1a38a37589081482746f716040352312560152615260 0x40000000 2 [0x1400001579,0xc0000169a],.s 0x9000410092099a00200c030c00042318910c0201001849021405200001000044ba]
def set18_50_608 : List Pair := (Classify.Pack.Term.reps18_50.drop 608).zip [.s 0x100000014800810101081100210c80020108000600040208f000180022007800110627,.s 0x9201480091099000110c010c03040018510c030401001908e40020188900084654,.s 0x2100030021112400000000180000200022081200000850030909280900010100140107,.a 0xb1a38a37589081482467f712046053613250152315230 0x40000000 2 [0x80000147b,0xa080c00002579],.s 0x100000101000000000300000300000000820001004400420031020a0041010000381010,.s 0x82008300010a0106000046008600020c060004010011420002000208ae011f,.s 0x30083008200000a00060101440084001a0c000000001a09440000010010580207,.s 0x240005000600000411000012000070044000050000140202290010000000010805032b]
def set18_50_616 : List Pair := (Classify.Pack.Term.reps18_50.drop 616).zip [.s 0x86008300010a0106090001024400840c05000400011add000208a80001435b,.s 0x101810081000a0900050005020100000a0c42054a000809dc004400081110070b,.s 0x8000000000101000000000000002210000003000002000100020c0014121101280201,.s 0x42110000820012002214810600202a089206000500004409000000000200040205,.s 0x24000500050000041200001100007014020219000004400005082800000001031a0807,.s 0x120011000201010000000000030106001a00560000002201200060080a093000240909,.s 0x11001100000000200a10520058106060022001206440044012001100942094218ba0106,.s 0x1100140021012400050004000400600501000000040c200051001400080820081000d8]
def set18_50_624 : List Pair := (Classify.Pack.Term.reps18_50.drop 624).zip [.s 0x8100110441002100a014000c00001a00030c1014000401007900340810010001000005,.a 0xb1a38a37599061780527f756061324512340142314230 0x20000000 2 [0x800001489],.s 0x1400110423010400000000000500780104001900000823046104250218093100061020,.s 0x10001101080000080808320000000104220018000001020060000c0522007802180020,.s 0x9100000148008800000a8114000c010003081014000000185100190000105802000605,.s 0x9000000040008900080ab114010c00042308101403010010400ad8052218b90003020d,.s 0x300411121002100050004180200080222085000042055014c000e09040001001400df,.s 0x220003002211240000000018000010086002290000010208220c190904010101050815]
def set18_50_632 : List Pair := (Classify.Pack.Term.reps18_50.drop 632).zip [.s 0x880040112800a80980204118011d000c22180214030140184301c2090308a90228220e,.s 0x820000000100860100120506000001014502891402000210680019000800291906459d,.s 0xa090002000000005400000300200105440818000004480008080e0020020008090937,.s 0xb0109000300490003030005480008019c000605440440015a0046090800220613,.s 0x10102010100030000030000030104008400580044011000500058005001500000060e,.s 0x102010100030001030003000046008a01000044004600400112004000400106001d]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_0 : good 18 openCases18_50 set18_50_0 = true := by decide +kernel
  private theorem pass18_50_8 : good 18 openCases18_50 set18_50_8 = true := by decide +kernel
  private theorem pass18_50_16 : good 18 openCases18_50 set18_50_16 = true := by decide +kernel
  private theorem pass18_50_24 : good 18 openCases18_50 set18_50_24 = true := by decide +kernel
  private theorem pass18_50_32 : good 18 openCases18_50 set18_50_32 = true := by decide +kernel
  private theorem pass18_50_40 : good 18 openCases18_50 set18_50_40 = true := by decide +kernel
  private theorem pass18_50_48 : good 18 openCases18_50 set18_50_48 = true := by decide +kernel
  private theorem pass18_50_56 : good 18 openCases18_50 set18_50_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_64 : good 18 openCases18_50 set18_50_64 = true := by decide +kernel
  private theorem pass18_50_72 : good 18 openCases18_50 set18_50_72 = true := by decide +kernel
  private theorem pass18_50_80 : good 18 openCases18_50 set18_50_80 = true := by decide +kernel
  private theorem pass18_50_88 : good 18 openCases18_50 set18_50_88 = true := by decide +kernel
  private theorem pass18_50_96 : good 18 openCases18_50 set18_50_96 = true := by decide +kernel
  private theorem pass18_50_104 : good 18 openCases18_50 set18_50_104 = true := by decide +kernel
  private theorem pass18_50_112 : good 18 openCases18_50 set18_50_112 = true := by decide +kernel
  private theorem pass18_50_120 : good 18 openCases18_50 set18_50_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_128 : good 18 openCases18_50 set18_50_128 = true := by decide +kernel
  private theorem pass18_50_136 : good 18 openCases18_50 set18_50_136 = true := by decide +kernel
  private theorem pass18_50_144 : good 18 openCases18_50 set18_50_144 = true := by decide +kernel
  private theorem pass18_50_152 : good 18 openCases18_50 set18_50_152 = true := by decide +kernel
  private theorem pass18_50_160 : good 18 openCases18_50 set18_50_160 = true := by decide +kernel
  private theorem pass18_50_168 : good 18 openCases18_50 set18_50_168 = true := by decide +kernel
  private theorem pass18_50_176 : good 18 openCases18_50 set18_50_176 = true := by decide +kernel
  private theorem pass18_50_184 : good 18 openCases18_50 set18_50_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_192 : good 18 openCases18_50 set18_50_192 = true := by decide +kernel
  private theorem pass18_50_200 : good 18 openCases18_50 set18_50_200 = true := by decide +kernel
  private theorem pass18_50_208 : good 18 openCases18_50 set18_50_208 = true := by decide +kernel
  private theorem pass18_50_216 : good 18 openCases18_50 set18_50_216 = true := by decide +kernel
  private theorem pass18_50_224 : good 18 openCases18_50 set18_50_224 = true := by decide +kernel
  private theorem pass18_50_232 : good 18 openCases18_50 set18_50_232 = true := by decide +kernel
  private theorem pass18_50_240 : good 18 openCases18_50 set18_50_240 = true := by decide +kernel
  private theorem pass18_50_248 : good 18 openCases18_50 set18_50_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_256 : good 18 openCases18_50 set18_50_256 = true := by decide +kernel
  private theorem pass18_50_264 : good 18 openCases18_50 set18_50_264 = true := by decide +kernel
  private theorem pass18_50_272 : good 18 openCases18_50 set18_50_272 = true := by decide +kernel
  private theorem pass18_50_280 : good 18 openCases18_50 set18_50_280 = true := by decide +kernel
  private theorem pass18_50_288 : good 18 openCases18_50 set18_50_288 = true := by decide +kernel
  private theorem pass18_50_296 : good 18 openCases18_50 set18_50_296 = true := by decide +kernel
  private theorem pass18_50_304 : good 18 openCases18_50 set18_50_304 = true := by decide +kernel
  private theorem pass18_50_312 : good 18 openCases18_50 set18_50_312 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_320 : good 18 openCases18_50 set18_50_320 = true := by decide +kernel
  private theorem pass18_50_328 : good 18 openCases18_50 set18_50_328 = true := by decide +kernel
  private theorem pass18_50_336 : good 18 openCases18_50 set18_50_336 = true := by decide +kernel
  private theorem pass18_50_344 : good 18 openCases18_50 set18_50_344 = true := by decide +kernel
  private theorem pass18_50_352 : good 18 openCases18_50 set18_50_352 = true := by decide +kernel
  private theorem pass18_50_360 : good 18 openCases18_50 set18_50_360 = true := by decide +kernel
  private theorem pass18_50_368 : good 18 openCases18_50 set18_50_368 = true := by decide +kernel
  private theorem pass18_50_376 : good 18 openCases18_50 set18_50_376 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_384 : good 18 openCases18_50 set18_50_384 = true := by decide +kernel
  private theorem pass18_50_392 : good 18 openCases18_50 set18_50_392 = true := by decide +kernel
  private theorem pass18_50_400 : good 18 openCases18_50 set18_50_400 = true := by decide +kernel
  private theorem pass18_50_408 : good 18 openCases18_50 set18_50_408 = true := by decide +kernel
  private theorem pass18_50_416 : good 18 openCases18_50 set18_50_416 = true := by decide +kernel
  private theorem pass18_50_424 : good 18 openCases18_50 set18_50_424 = true := by decide +kernel
  private theorem pass18_50_432 : good 18 openCases18_50 set18_50_432 = true := by decide +kernel
  private theorem pass18_50_440 : good 18 openCases18_50 set18_50_440 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_448 : good 18 openCases18_50 set18_50_448 = true := by decide +kernel
  private theorem pass18_50_456 : good 18 openCases18_50 set18_50_456 = true := by decide +kernel
  private theorem pass18_50_464 : good 18 openCases18_50 set18_50_464 = true := by decide +kernel
  private theorem pass18_50_472 : good 18 openCases18_50 set18_50_472 = true := by decide +kernel
  private theorem pass18_50_480 : good 18 openCases18_50 set18_50_480 = true := by decide +kernel
  private theorem pass18_50_488 : good 18 openCases18_50 set18_50_488 = true := by decide +kernel
  private theorem pass18_50_496 : good 18 openCases18_50 set18_50_496 = true := by decide +kernel
  private theorem pass18_50_504 : good 18 openCases18_50 set18_50_504 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_512 : good 18 openCases18_50 set18_50_512 = true := by decide +kernel
  private theorem pass18_50_520 : good 18 openCases18_50 set18_50_520 = true := by decide +kernel
  private theorem pass18_50_528 : good 18 openCases18_50 set18_50_528 = true := by decide +kernel
  private theorem pass18_50_536 : good 18 openCases18_50 set18_50_536 = true := by decide +kernel
  private theorem pass18_50_544 : good 18 openCases18_50 set18_50_544 = true := by decide +kernel
  private theorem pass18_50_552 : good 18 openCases18_50 set18_50_552 = true := by decide +kernel
  private theorem pass18_50_560 : good 18 openCases18_50 set18_50_560 = true := by decide +kernel
  private theorem pass18_50_568 : good 18 openCases18_50 set18_50_568 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_50_576 : good 18 openCases18_50 set18_50_576 = true := by decide +kernel
  private theorem pass18_50_584 : good 18 openCases18_50 set18_50_584 = true := by decide +kernel
  private theorem pass18_50_592 : good 18 openCases18_50 set18_50_592 = true := by decide +kernel
  private theorem pass18_50_600 : good 18 openCases18_50 set18_50_600 = true := by decide +kernel
  private theorem pass18_50_608 : good 18 openCases18_50 set18_50_608 = true := by decide +kernel
  private theorem pass18_50_616 : good 18 openCases18_50 set18_50_616 = true := by decide +kernel
  private theorem pass18_50_624 : good 18 openCases18_50 set18_50_624 = true := by decide +kernel
  private theorem pass18_50_632 : good 18 openCases18_50 set18_50_632 = true := by decide +kernel
end
def table18_50 := set18_50_0 ++ set18_50_8 ++ set18_50_16 ++ set18_50_24 ++ set18_50_32 ++ set18_50_40 ++ set18_50_48 ++ set18_50_56 ++ set18_50_64 ++ set18_50_72 ++ set18_50_80 ++ set18_50_88 ++ set18_50_96 ++ set18_50_104 ++ set18_50_112 ++ set18_50_120 ++ set18_50_128 ++ set18_50_136 ++ set18_50_144 ++ set18_50_152 ++ set18_50_160 ++ set18_50_168 ++ set18_50_176 ++ set18_50_184 ++ set18_50_192 ++ set18_50_200 ++ set18_50_208 ++ set18_50_216 ++ set18_50_224 ++ set18_50_232 ++ set18_50_240 ++ set18_50_248 ++ set18_50_256 ++ set18_50_264 ++ set18_50_272 ++ set18_50_280 ++ set18_50_288 ++ set18_50_296 ++ set18_50_304 ++ set18_50_312 ++ set18_50_320 ++ set18_50_328 ++ set18_50_336 ++ set18_50_344 ++ set18_50_352 ++ set18_50_360 ++ set18_50_368 ++ set18_50_376 ++ set18_50_384 ++ set18_50_392 ++ set18_50_400 ++ set18_50_408 ++ set18_50_416 ++ set18_50_424 ++ set18_50_432 ++ set18_50_440 ++ set18_50_448 ++ set18_50_456 ++ set18_50_464 ++ set18_50_472 ++ set18_50_480 ++ set18_50_488 ++ set18_50_496 ++ set18_50_504 ++ set18_50_512 ++ set18_50_520 ++ set18_50_528 ++ set18_50_536 ++ set18_50_544 ++ set18_50_552 ++ set18_50_560 ++ set18_50_568 ++ set18_50_576 ++ set18_50_584 ++ set18_50_592 ++ set18_50_600 ++ set18_50_608 ++ set18_50_616 ++ set18_50_624 ++ set18_50_632
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_50 : Eliminate 18 Classify.Pack.Term.reps18_50 openCases18_50 := by
  exact Audit.Short.finish table18_50 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_50_0 pass18_50_8) pass18_50_16) pass18_50_24) pass18_50_32) pass18_50_40) pass18_50_48) pass18_50_56) pass18_50_64) pass18_50_72) pass18_50_80) pass18_50_88) pass18_50_96) pass18_50_104) pass18_50_112) pass18_50_120) pass18_50_128) pass18_50_136) pass18_50_144) pass18_50_152) pass18_50_160) pass18_50_168) pass18_50_176) pass18_50_184) pass18_50_192) pass18_50_200) pass18_50_208) pass18_50_216) pass18_50_224) pass18_50_232) pass18_50_240) pass18_50_248) pass18_50_256) pass18_50_264) pass18_50_272) pass18_50_280) pass18_50_288) pass18_50_296) pass18_50_304) pass18_50_312) pass18_50_320) pass18_50_328) pass18_50_336) pass18_50_344) pass18_50_352) pass18_50_360) pass18_50_368) pass18_50_376) pass18_50_384) pass18_50_392) pass18_50_400) pass18_50_408) pass18_50_416) pass18_50_424) pass18_50_432) pass18_50_440) pass18_50_448) pass18_50_456) pass18_50_464) pass18_50_472) pass18_50_480) pass18_50_488) pass18_50_496) pass18_50_504) pass18_50_512) pass18_50_520) pass18_50_528) pass18_50_536) pass18_50_544) pass18_50_552) pass18_50_560) pass18_50_568) pass18_50_576) pass18_50_584) pass18_50_592) pass18_50_600) pass18_50_608) pass18_50_616) pass18_50_624) pass18_50_632) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_50 : List Nat := []
theorem final18_50 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_50 retained18_50 :=
  finish18 _ _ _ screened18_50 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_51 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(2,9),(2,10),(2,11),(3,9),(4,11),(5,11),(6,11),(9,10)],[0,2,3,7,9,10,11,1,8,4,5,6],2060732,12)
end Orchard.Orbit
namespace Orchard.Stage
def s18_51_0 : List Triple := Classify.Keys.row 6 0x1ab38b79b089169459
def s18_51_1 : List Triple := Classify.Keys.row 6 0x1ab38b79b069159489
def s18_51_2 : List Triple := Classify.Keys.row 6 0x1ab38b79b019489569
def s18_51_3 : List Triple := Classify.Keys.row 6 0x1ab37b89b069179459
def s18_51_4 : List Triple := Classify.Keys.row 6 0x1ab37b89b069159479
def s18_51_5 : List Triple := Classify.Keys.row 6 0x1ab37b89b019479569
def s18_51_6 : List Triple := Classify.Keys.row 6 0x19b3ab78b089479569
def s18_51_7 : List Triple := Classify.Keys.row 6 0x19b3ab78b069489579
def s18_51_8 : List Triple := Classify.Keys.row 6 0x19b38b7ab089479569
def s18_51_9 : List Triple := Classify.Keys.row 6 0x19b38b7ab069489579
def s18_51_10 : List Triple := Classify.Keys.row 6 0x19b38b7ab069459789
def s18_51_11 : List Triple := Classify.Keys.row 3 0x1ab38b79b
def s18_51_12 : List Triple := Classify.Keys.row 3 0x1ab37b89b
def s18_51_13 : List Triple := Classify.Keys.row 3 0x19b3ab78b
def s18_51_14 : List Triple := Classify.Keys.row 3 0x19b38b7ab
def s18_51_15 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_51_0 : List (List Triple) := [s18_51_0,s18_51_1,s18_51_2]
private def maps18_51_0 : List Nat := [946151722395113213237054903943170,946151867466211566992829672849410,946151799464134213669697003716610,946151717861641389681937800757249,946151790397190566559704389255169,946151722395113213237054903943169,946151799464134213669697003716609,946151867466211566992829672849409,946151871999683390547705184124929,946151790397190566559704389255168,946151799464134213669697003716608,946151867466211566992829672849408]
def kids18_51_1 : List (List Triple) := [s18_51_3,s18_51_4,s18_51_5]
private def maps18_51_1 : List Nat := [946151722395113213237054903943170,946151867466211566992829672849410,946151799464134213669697003716610,946151717861641389681937800757249,946151790397190566559704389255169,946151790397190566559704389255168,946151722395113213237054903943169,946151799464134213669697003716609,946151799464134213669697003716608,946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408]
def kids18_51_2 : List (List Triple) := [s18_51_6,s18_51_7]
private def maps18_51_2 : List Nat := [946151717861641389681937800757249,946151790397190566559704389255169,946151722395113213237054903943169,946151799464134213669697003716609,946151867466211566992829672849409,946151871999683390547705184124929,946151722395113213237054903943168,946151867466211566992829672849408,946151799464134213669697003716608]
def kids18_51_3 : List (List Triple) := [s18_51_8,s18_51_9,s18_51_10]
private def maps18_51_3 : List Nat := [946151790397190566559704389255170,946151717861641389681937800757249,946151790397190566559704389255169,946151799464134213669697003716610,946151722395113213237054903943169,946151799464134213669697003716609,946151867466211566992829672849410,946151867466211566992829672849409,946151871999683390547705184124929,946151722395113213237054903943168,946151867466211566992829672849408,946151799464134213669697003716608]
def kids18_51_4 : List (List Triple) := [s18_51_11,s18_51_12,s18_51_13,s18_51_14]
private def maps18_51_4 : List Nat := [946013222715799936298399142248448,946013222715799936298399142248451,946013222715799936298399142248450,946013222715799936298399142248449,946151717861641389681937800757251,946151717861641389681937800757250,946151717861641389681937800757249,946151717861641389681937800757248]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_51_0 : allSteps graph18_51.1 kids18_51_0 (starPaths graph18_51.1 s18_51_11 0xba8765432109 8) maps18_51_0 = true := by decide +kernel
  theorem branch18_51_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_51_0, Remainder graph18_51.1 B m keys) :
      Remainder graph18_51.1 s18_51_11 m keys :=
    reduce 0xba8765432109 8 maps18_51_0 pass18_51_0 h
  private theorem pass18_51_1 : allSteps graph18_51.1 kids18_51_1 (starPaths graph18_51.1 s18_51_12 0xba8765432109 8) maps18_51_1 = true := by decide +kernel
  theorem branch18_51_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_51_1, Remainder graph18_51.1 B m keys) :
      Remainder graph18_51.1 s18_51_12 m keys :=
    reduce 0xba8765432109 8 maps18_51_1 pass18_51_1 h
  private theorem pass18_51_2 : allSteps graph18_51.1 kids18_51_2 (starPaths graph18_51.1 s18_51_13 0xba8765432109 8) maps18_51_2 = true := by decide +kernel
  theorem branch18_51_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_51_2, Remainder graph18_51.1 B m keys) :
      Remainder graph18_51.1 s18_51_13 m keys :=
    reduce 0xba8765432109 8 maps18_51_2 pass18_51_2 h
  private theorem pass18_51_3 : allSteps graph18_51.1 kids18_51_3 (starPaths graph18_51.1 s18_51_14 0xba8765432109 8) maps18_51_3 = true := by decide +kernel
  theorem branch18_51_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_51_3, Remainder graph18_51.1 B m keys) :
      Remainder graph18_51.1 s18_51_14 m keys :=
    reduce 0xba8765432109 8 maps18_51_3 pass18_51_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_51_4 : allSteps graph18_51.1 kids18_51_4 (starPaths graph18_51.1 s18_51_15 0xa9876543210b 6) maps18_51_4 = true := by decide +kernel
  theorem branch18_51_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_51_4, Remainder graph18_51.1 B m keys) :
      Remainder graph18_51.1 s18_51_15 m keys :=
    reduce 0xa9876543210b 6 maps18_51_4 pass18_51_4 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_51 : List Nat := [0x8ab78957a46845937b36a25624723819b16714a135069058034012,0x8ab78967a46845937b35a25624723819b15714a136069058034012,0x8ab78956a47a45937b36826724823519b15714613a069058034012,0x8ab78957a46a45937b36826724823519b15614713a069058034012,0x8ab78957a46845937b35634a26723819b16a147125069058024013,0x8ab78967a46845937b35634a25723819b15a147126069058024013,0x8ab78956747a45937b36a34826823519b15a146127069058024013,0x8ab78957a46745937b36a34826823519b15614a127069058024013,0x8ab78956746a45937b35a34826824719b17a136125069058023014,0x8ab78957a46a45937b35634826824719b16713a125069058023014,0x8ab67858947946a37b35a25724823619b17a156134069045038012,0x8ab57956848947a37b36a27824623519b16715a134069045038012,0x8ab67a57956848937b34a27824623519b15a147136069045038012,0x8ab57956a48947a37b36827824623519b16714513a069058034012,0x8ab67a57948945a37b36827824623519b15614713a069058034012,0x8ab57956a48946737b36834a27823519b17a145126069058024013,0x8ab67a57948945637b36834a27823519b15a147126069058024013,0x8ab57956a48947a37b36834527824619b16713a125069058023014,0x8ab57956a48946737b36834a27824519b17a135126069058023014,0x8ab67857948947a37b35a34625623819b16a145127069058024013,0x8ab67857948947a37b36a34525623819b15a146127069058024013,0x8ab67857948945a37b36a25624723819b17a146135069058034012,0x8ab67857948946a37b35a25624723819b17a145136069058034012,0x8ab67857948946a37b35a25824723619b17a156134069045038012,0x8ab67957a46845937b35834a27823619b16a147125089056024013,0x8ab67956a47a46845937b35827823419b15713a126089036025014,0x8ab67956847a45937b35a34827824619b16a157123089036025014,0x8ab67957a47845937b36834a25824619b16a135127089056023014,0x8ab67957a56847845937b34a24623819b16a135127089036025014,0x8ab67957a47846a45937b35826823419b15613a127089036025014,0x8ab67957856a46845937b34a24723819b17a135126089036025014,0x8ab67957846a45937b35a34826824719b17a136125089056023014,0x8ab67957846a45937b35a34826824719b17a156123089036025014,0x8ab67a57947846945a37b35826823419b15613a127089036025014,0x8ab67857947a46937b35a34825823619b16a145127089056024013,0x8ab67857956a46945837b34a24723819b17a135126089036025014,0x8ab67a56947946845a37b35827823419b15713a126089036025014,0x8ab67857a56947945837b34a24623819b16a135127089036025014,0x7ab78956a48a45938b36726824723519b15714613a069058034012,0x7ab78956a48a45938b35734626824719b16713a125069058023014,0x7ab78956748a45938b36a26824723519b15a146137069058034012,0x7ab78956748a45938b36a34726823519b15a146127069058024013,0x7ab67857948a46938b35a25824723619b16a145137089056034012,0x7ab67957848a45938b35a34626823719b16a147125089056024013,0x7ab78956748a45938b35a34626823719b16a147125069058024013,0x7ab67857948a46938b35a34725823619b16a145127089056024013,0x7ab67957848a45938b35a34626824719b16a137125089056023014,0x7ab78956748a45938b35a34626824719b16a137125069058023014,0x7ab67956848a45938b35a34727824619b16a157123089036025014,0x7ab67858a56947946a38b34524823719b15713a126089036025014,0x7ab67958a47846a45938b35726823419b15613a127089036025014,0x7ab58a57947846938b36a26824523719b16714a135089056034012,0x7ab58a57947846938b36a34526823719b16714a125089056024013,0x7ab67958a46845938b35734a27823619b16a147125089056024013,0x7ab58a57947846938b36734a26823519b16a145127089056024013,0x7ab58a57947846938b36734a26824519b16a135127089056023014,0x7ab68a57948945a38b36727824623519b15614713a069058034012,0x7ab68a57948945a38b35634727824619b16713a125069058023014,0x7ab78968a46745938b35a25624823719b15714a136069058034012,0x7ab68a57948946738b35a27824523619b15614a137069058034012,0x7ab78968a46745938b35a25724823619b15614a137069058034012,0x7ab68a57946945838b35a34727823619b16714a125089056024013,0x7ab68a57948945638b35a34727823619b16714a125069058024013,0x7ab68a57948945638b36734a27823519b15a147126069058024013,0x7ab68a57948946738b35634a27824519b15a137126069058023014,0x7ab68a56947945838b35734a27824619b16715a123089036025014,0x78b67a58948a4793ab35626825723419b15a146137069045038012,0x78b58a57948946a3ab36726824723519b17a156134069045038012,0x78b68a57948947a3ab35626724523819b15a146137069058034012,0x78b68a57948947a3ab35625824623719b16715a134069045038012,0x78b68a57948947a3ab35626725823419b15a146137069045038012,0x78b68a57948947a3ab36734525623819b15a146127069058024013,0x78b68a57948945a3ab35634726723819b17a146125069058024013,0x78b68a57948945a3ab36725624723819b17a146135069058034012,0x78b68a57946945a3ab35834726724819b17a136125089056023014,0x78b68a57946945a3ab35834726724819b17a156123089036025014,0x78b58a57947a4693ab36734826823519b16a145127089056024013,0x78b58a57947a4693ab36734826824519b16a135127089056023014,0x78b58a57947a4693ab36826724823519b16a145137089056034012,0x78b58a57947a4693ab36834526724819b16a137125089056023014,0x78b67a57956848a4693ab34524723819b15a137126089036025014,0x78b67958a46a4593ab35734826824719b17a136125089056023014,0x78b67958a46a4593ab35734826824719b17a156123089036025014,0x78b67957a48a4593ab35834626823719b16a147125089056024013,0x78b67957a48a4593ab35834626824719b16a137125089056023014,0x78b67957a48a4593ab36825824623719b16a147135089056034012,0x78b67957a48a4593ab36834725824619b16a135127089056023014,0x78b67957a56848a4593ab34724623819b16a135127089036025014,0x8ab79b58947a46836a35727825623416715a14913b069045038012,0x8ab79b58947846a37a35626825723416715a14913b069045038012,0x8ab79b56748945a37836a26824723517a15914613b069058034012,0x8ab79b67848945a36a35725624723817a15914613b069058034012,0x8ab79b56748945a37a36827824623516a15914713b069058034012,0x8ab79b67848945a37a35625724623816a15914713b069058034012,0x8ab79b56a48945737a36827824623516715914a13b069058034012,0x8ab79b57a48945637836a26824723516715914a13b069058034012,0x8ab79b57856a48936734a26824723517a15914613b069045038012,0x8ab79b67856a48935734a25824723617a15914613b069045038012,0x8ab79b57a56848936734a27824623516a15914713b069045038012,0x8ab79b67857a48935634a25824623716a15914713b069045038012,0x8ab79b57846945a37a36826724823516a15914713b089056034012,0x8ab79b67846945a37a35825724823616a15914713b089056034012,0x8ab79b56748946a36835a34727824517a15913b126069058023014,0x8ab79b56a48946736835734a27824517a15913b126069058023014,0x8ab79b67856a46945735834a24823717a15913b126089036025014,0x8ab79b67856a46945835734a24723817a15913b126089036025014,0x8ab79b57847a46936735a34826824516a15913b127089056023014,0x8ab79b57a47846936735834a26824516a15913b127089056023014,0x8ab79b56747846945a37a35826823416a15913b127089036025014,0x8ab79b56747a46945837835a26823416a15913b127089036025014,0x8ab79b67a46845937835a25824723616915714a13b089056034012,0x8ab79b67a47845936835a25824623716915714a13b089056034012,0x8ab79b57846a45936735a34826824717a16913b125089056023014,0x8ab79b57846a45936835a34726724817a16913b125089056023014,0x8ab79b56747846a45937a35826823416915a13b127089036025014,0x8ab79b67a56847845935734a24623816915a13b127089036025014,0x79b78a56748946a38b35a2682452371ab159147136069058034012,0x79b78a56748945a38b36a2682472351ab159146137069058034012,0x79b78a56748945a38b36a3472682351ab159146127069058024013,0x79b78a56a48945738b36734a2682351ab159146127069058024013,0x79b68a56748945a38b37a2782462351ab159147136069058034012,0x79b68a56748947a38b35a2782452361ab159146137069058034012,0x79b68a56748945a38b37a3462782351ab159147126069058024013,0x79b68a57a48945638b36734a2782351ab159147126069058024013,0x79b68a56748947a38b35a3462782451ab159137126069058023014,0x79b68a57a48946738b35634a2782451ab159137126069058023014,0x79b57856a48a46938b37a3452682471ab167159123089036025014,0x79b78a56a46945838b35734a2682471ab167159123089036025014,0x79b67a56848a46945738b35a2782341ab159137126089036025014,0x79b68a56747a46945838b35a2782341ab159137126089036025014,0x79b67858a46a45938b37a2572482361ab169147135089056034012,0x79b67857a48a45938b36a2582462371ab169147135089056034012,0x79b67a58a46845938b35734a2782361ab169147125089056024013,0x79b67a57848a45938b35a3462682371ab169147125089056024013,0x79b67a57848a45938b35a3462682471ab169137125089056023014,0x79b68a57847a45938b35a3462672481ab169137125089056023014,0x79b67857a48a45938b36a3472582461ab169135127089056023014,0x79b68a57a47845938b36734a2582461ab169135127089056023014,0x79b67a56848a45938b35a3472782461ab169157123089036025014,0x79b78a56846a45938b35a3472672481ab169157123089036025014,0x79b57856a48a46745938b37a2682341ab169135127089036025014,0x79b58a56747846a45938b37a2682341ab169135127089036025014,0x89b7ab68a46745937835a25724823617915614a13b069058034012,0x89b7ab68a47845936735a25724623817915614a13b069058034012,0x89b7ab68a47945637835a25724823616715914a13b069058034012,0x89b7ab56a47946838a35727824523616715914a13b069058034012,0x89b7ab68a57947835634a25824623716715a14913b069045038012,0x89b7ab56748a45937836a26824723517915a14613b069058034012,0x89b7ab67848a45936a35725624723817915a14613b069058034012,0x89b7ab57948a45637836a26824723516715a14913b069058034012,0x89b7ab57956848a36a34727824623516715a14913b069045038012,0x89b7ab57947846a38a35626824523716715a14913b069058034012,0x89b7ab56748a45936835a34727824617916a13b125069058023014,0x89b7ab56748a45937835a34626824717916a13b125069058023014,0x89b68a57a4794563ab37826724823517b15914a136069058034012,0x89b78a56a4794683ab35726724523817b15914a136069058034012,0x89b68a57a4794563ab36734827823517b15914a126069058024013,0x89b78a56a4794683ab36734525723817b15914a126069058024013,0x89b67a57948a4563ab37826824723517b15a149136069058034012,0x89b68a57947a4563ab37826724823517b15a149136069058034012,0x89b67a57956848a3ab34727824623517b15a149136069045038012,0x89b78a57956846a3ab34726724823517b15a149136069045038012,0x89b67a57948a4563ab36834727823517b15a149126069058024013,0x89b68a57947a4563ab36734827823517b15a149126069058024013,0x89b78a57946745a3ab36825624823717b16a149135069058034012,0x89b78a57946845a3ab36725624723817b16a149135069058034012,0x89b78a57946745a3ab35634826823717b16a149125069058024013,0x89b78a57946845a3ab35634726723817b16a149125069058024013,0x89b57a56848a4793ab36727824623517b16a159134069045038012,0x89b67857a48a4793ab35625824623717b16a159134069045038012,0x89b67a57947845a38a37b3462682351ab156149127069058024013,0x89b78a57946745a37b36a3482682351ab156149127069058024013,0x89b78a57946845a37b36a2562472381ab167149135069058034012,0x89b57956a47a46838a37b2782452361ab167149135069058034012,0x89b57956a47a46838a37b3452782361ab167149125069058024013,0x89b68a57947a45637b35a3482782361ab167149125069058024013,0x89b78a56747945a37b36a3482682351ab159146127069058024013,0x89b67857a48a47937b36a3452562381ab159146127069058024013,0x89b78a56847946a37b35a2572482361ab167159134069045038012,0x89b57a56848a47937b36a2782462351ab167159134069045038012,0x89b67856a47a45938a37b2572482361ab179146135069058034012,0x89b67857a48a45937b36a2562472381ab179146135069058034012,0x89b68a56747a45937b35a3482782361ab179146125069058024013,0x89b68a57a47845937b35634a2672381ab179146125069058024013,0x89b68a56747a45937b35a3482782461ab179136125069058023014,0x89b78a56746a45937b35a3482682471ab179136125069058023014]
theorem sub18_51 : reps18_51 ⊆ reps18_51 := fun _ h => h
private def u18_51_0x0 := Classify.Keys.row 7 0x1ab38b79b089169459012
private def u18_51_0x1 := Classify.Keys.row 7 0x1ab38b79b089169459013
private def u18_51_0x2 := Classify.Keys.row 7 0x1ab38b79b089169459014
private def u18_51_0x3 := Classify.Keys.row 7 0x1ab38b79b089169459015
private def u18_51_1x0 := Classify.Keys.row 7 0x1ab38b79b069159489028
private def u18_51_1x1 := Classify.Keys.row 7 0x1ab38b79b069159489058
private def u18_51_2x0 := Classify.Keys.row 7 0x1ab38b79b019489569028
private def u18_51_2x1 := Classify.Keys.row 7 0x1ab38b79b019489569058
private def u18_51_2x2 := Classify.Keys.row 7 0x1ab38b79b019489569068
private def u18_51_3x0 := Classify.Keys.row 7 0x1ab37b89b069179459012
private def u18_51_3x1 := Classify.Keys.row 7 0x1ab37b89b069179459013
private def u18_51_3x2 := Classify.Keys.row 7 0x1ab37b89b069179459014
private def u18_51_3x3 := Classify.Keys.row 7 0x1ab37b89b069179459015
private def u18_51_4x0 := Classify.Keys.row 7 0x1ab37b89b069159479127
private def u18_51_4x1 := Classify.Keys.row 7 0x1ab37b89b069159479167
private def u18_51_5x0 := Classify.Keys.row 7 0x1ab37b89b019479569127
private def u18_51_5x1 := Classify.Keys.row 7 0x1ab37b89b019479569157
private def u18_51_5x2 := Classify.Keys.row 7 0x1ab37b89b019479569167
private def u18_51_6x0 := Classify.Keys.row 7 0x19b3ab78b08947956917a
private def u18_51_6x1 := Classify.Keys.row 7 0x19b3ab78b08947956957a
private def u18_51_6x2 := Classify.Keys.row 7 0x19b3ab78b08947956967a
private def u18_51_7x0 := Classify.Keys.row 7 0x19b3ab78b06948957958a
private def u18_51_7x1 := Classify.Keys.row 7 0x19b3ab78b06948957968a
private def u18_51_8x0 := Classify.Keys.row 7 0x19b38b7ab089479569278
private def u18_51_8x1 := Classify.Keys.row 7 0x19b38b7ab089479569578
private def u18_51_8x2 := Classify.Keys.row 7 0x19b38b7ab089479569678
private def u18_51_10x0 := Classify.Keys.row 7 0x19b38b7ab069459789028
private def u18_51_10x1 := Classify.Keys.row 7 0x19b38b7ab069459789048
private def u18_51_10x2 := Classify.Keys.row 7 0x19b38b7ab069459789058
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_51_0x0 : Remainder graph18_51.1 u18_51_0x0 18 reps18_51 :=
    close reps18_51 [x3,x2,x4,x12,x13,x14,x26,x21,x22,x23,x61,x41,x47,x52,x36,x43,x49] [946151871999683390547705184125058, 946151871999683390547705184125059, 946151867466211566992829672849539, 946151867466211566992829672849538] sub18_51 (by decide +kernel)
  private theorem end18_51_0x1 : Remainder graph18_51.1 u18_51_0x1 18 reps18_51 :=
    close reps18_51 [x3,x1,x4,x11,x13,x14,x36,x21,x30,x31,x61,x26,x41,x47,x54] [946151871999683390547705184125060, 946151871999683390547705184125061, 946151867466211566992829672849541, 946151867466211566992829672849540] sub18_51 (by decide +kernel)
  private theorem end18_51_0x2 : Remainder graph18_51.1 u18_51_0x2 18 reps18_51 :=
    close reps18_51 [x1,x2,x4,x11,x12,x14,x41,x43,x22,x30,x39,x61,x26,x47,x52,x36,x49,x54,x24,x32,x45] [946151871999683390547705184125063, 946151871999683390547705184125062, 946151871999683390547705184125065, 946151871999683390547705184125064, 946151871999683390547705184125067, 946151871999683390547705184125066, 946151871999683390547705184125069, 946151871999683390547705184125068, 946151799464134213669697003716735, 946151799464134213669697003716734, 946151799464134213669697003716737, 946151799464134213669697003716736] sub18_51 (by decide +kernel)
  private theorem end18_51_0x3 : Remainder graph18_51.1 u18_51_0x3 18 reps18_51 :=
    close reps18_51 [x1,x2,x3,x11,x12,x13,x47,x49,x23,x31,x45,x61,x26,x41,x52,x36,x43,x54,x24,x32,x39] [946151867466211566992829672849543, 946151867466211566992829672849542, 946151867466211566992829672849545, 946151867466211566992829672849544, 946151867466211566992829672849547, 946151867466211566992829672849546, 946151867466211566992829672849549, 946151867466211566992829672849548, 946151790397190566559704389255295, 946151790397190566559704389255294, 946151790397190566559704389255297, 946151790397190566559704389255296] sub18_51 (by decide +kernel)
  theorem end18_51_0 : Remainder graph18_51.1 s18_51_0 18 reps18_51 := by
    apply split_at [x0]
    have h : ends graph18_51.1 s18_51_0 [x0] = [u18_51_0x0,u18_51_0x1,u18_51_0x2,u18_51_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_0x0,List.forall_mem_cons.mpr ⟨end18_51_0x1,List.forall_mem_cons.mpr ⟨end18_51_0x2,List.forall_mem_cons.mpr ⟨end18_51_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_51_1x0 : Remainder graph18_51.1 u18_51_1x0 18 reps18_51 :=
    close reps18_51 [x0,x2,x3,x61,x47,x52,x11,x12,x13,x15,x21,x22,x23,x24,x36,x43,x49,x30,x31,x32,x38,x39] [946013222715799936298399142248537, 946013222715799936298399142248536, 946013218182328112743523630973027, 946013218182328112743523630973026, 946013218182328112743523630973025, 946013218182328112743523630973024, 946013218182328112743523630973023, 946013218182328112743523630973022, 946013218182328112743523630973021, 946013218182328112743523630973020, 946013218182328112743523630973019, 946013218182328112743523630973018] sub18_51 (by decide +kernel)
  private theorem end18_51_1x1 : Remainder graph18_51.1 u18_51_1x1 18 reps18_51 :=
    close reps18_51 [x61,x0,x1,x2,x26,x11,x12,x13,x49,x23,x31,x38,x45,x36,x43,x21,x22,x30,x32,x39] [946151871999683390547705184125048, 946151871999683390547705184125049, 946151871999683390547705184125050, 946151871999683390547705184125051, 946151871999683390547705184125052, 946151871999683390547705184125053, 946151871999683390547705184125044, 946151871999683390547705184125045, 946151871999683390547705184125046, 946151871999683390547705184125047, 946013218182328112743523630973031, 946013218182328112743523630973030] sub18_51 (by decide +kernel)
  theorem end18_51_1 : Remainder graph18_51.1 s18_51_1 18 reps18_51 := by
    apply split_at [x7]
    have h : ends graph18_51.1 s18_51_1 [x7] = [u18_51_1x0,u18_51_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_1x0,List.forall_mem_cons.mpr ⟨end18_51_1x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_51_2x0 : Remainder graph18_51.1 u18_51_2x0 18 reps18_51 :=
    close reps18_51 [x4,x2,x3,x61,x47,x52,x11,x12,x13,x14,x15,x21,x22,x23,x24,x36,x43] [946013141113307112310398347378799, 946013141113307112310398347378798, 946013218182328112743523630973029, 946013218182328112743523630973028, 946013073111229758987748862066789, 946013073111229758987748862066788, 946013068577757935432631758880879, 946013068577757935432631758880878] sub18_51 (by decide +kernel)
  private theorem end18_51_2x1 : Remainder graph18_51.1 u18_51_2x1 18 reps18_51 :=
    close reps18_51 [x61,x1,x2,x3,x26,x14,x11,x12,x13,x15,x49,x23,x31,x38,x36,x43,x21,x22,x30,x32,x39] [946013218182328112743523630973034, 946013218182328112743523630973035, 946013218182328112743523630973037, 946013218182328112743523630973036, 946013141113307112310398347378803, 946013141113307112310398347378802, 946013141113307112310398347378801, 946013141113307112310398347378800, 946013218182328112743523630973032, 946013218182328112743523630973033] sub18_51 (by decide +kernel)
  private theorem end18_51_2x2 : Remainder graph18_51.1 u18_51_2x2 18 reps18_51 :=
    close reps18_51 [x61,x1,x2,x3,x26,x15,x11,x12,x13,x14,x54,x24,x32,x39,x36,x43,x21,x22,x30,x31,x38] [946013073111229758987748862066794, 946013073111229758987748862066795, 946013073111229758987748862066797, 946013073111229758987748862066796, 946013068577757935432631758880883, 946013068577757935432631758880882, 946013068577757935432631758880881, 946013068577757935432631758880880, 946013073111229758987748862066792, 946013073111229758987748862066793] sub18_51 (by decide +kernel)
  theorem end18_51_2 : Remainder graph18_51.1 s18_51_2 18 reps18_51 := by
    apply split_at [x7]
    have h : ends graph18_51.1 s18_51_2 [x7] = [u18_51_2x0,u18_51_2x1,u18_51_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_2x0,List.forall_mem_cons.mpr ⟨end18_51_2x1,List.forall_mem_cons.mpr ⟨end18_51_2x2,(by simp)⟩⟩⟩
  private theorem end18_51_3x0 : Remainder graph18_51.1 u18_51_3x0 18 reps18_51 :=
    close reps18_51 [x3,x2,x4,x12,x13,x14,x25,x21,x22,x23,x58,x40,x46,x51,x36,x43,x49] [946151871999683390547705184125109, 946151871999683390547705184125108, 946151867466211566992829672849588, 946151867466211566992829672849589] sub18_51 (by decide +kernel)
  private theorem end18_51_3x1 : Remainder graph18_51.1 u18_51_3x1 18 reps18_51 :=
    close reps18_51 [x3,x1,x4,x11,x13,x14,x36,x21,x30,x31,x58,x25,x40,x46,x54] [946151871999683390547705184125111, 946151871999683390547705184125110, 946151867466211566992829672849590, 946151867466211566992829672849591] sub18_51 (by decide +kernel)
  private theorem end18_51_3x2 : Remainder graph18_51.1 u18_51_3x2 18 reps18_51 :=
    close reps18_51 [x1,x2,x4,x11,x12,x14,x40,x43,x22,x30,x39,x58,x25,x46,x51,x36,x49,x54,x24,x32,x45] [946151871999683390547705184125113, 946151871999683390547705184125112, 946013218182328112743523630972936, 946013218182328112743523630972937, 946013218182328112743523630972933, 946013218182328112743523630972932, 946013218182328112743523630972934, 946013218182328112743523630972935, 946013218182328112743523630972929, 946013218182328112743523630972928, 946013218182328112743523630972930, 946013218182328112743523630972931] sub18_51 (by decide +kernel)
  private theorem end18_51_3x3 : Remainder graph18_51.1 u18_51_3x3 18 reps18_51 :=
    close reps18_51 [x1,x2,x3,x11,x12,x13,x46,x49,x23,x31,x45,x58,x25,x40,x51,x36,x43,x54,x24,x32,x39] [946151867466211566992829672849593, 946151867466211566992829672849592, 946013222715799936298399142248456, 946013222715799936298399142248457, 946013222715799936298399142248453, 946013222715799936298399142248452, 946013222715799936298399142248454, 946013222715799936298399142248455, 946013222715799936298399142248449, 946013222715799936298399142248448, 946013222715799936298399142248450, 946013222715799936298399142248451] sub18_51 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_51_3 : Remainder graph18_51.1 s18_51_3 18 reps18_51 := by
    apply split_at [x0]
    have h : ends graph18_51.1 s18_51_3 [x0] = [u18_51_3x0,u18_51_3x1,u18_51_3x2,u18_51_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_3x0,List.forall_mem_cons.mpr ⟨end18_51_3x1,List.forall_mem_cons.mpr ⟨end18_51_3x2,List.forall_mem_cons.mpr ⟨end18_51_3x3,(by simp)⟩⟩⟩⟩
  private theorem end18_51_4x0 : Remainder graph18_51.1 u18_51_4x0 18 reps18_51 :=
    close reps18_51 [x0,x12,x13,x58,x46,x51,x1,x2,x3,x4,x21,x22,x23,x24,x36,x43,x49,x54,x30,x31,x32,x38,x39] [946151871999683390547705184125105, 946013218182328112743523630972939, 946151867466211566992829672849578, 946013218182328112743523630972940, 946151871999683390547705184125104, 946151867466211566992829672849579, 946013218182328112743523630972945, 946013218182328112743523630972941, 946013218182328112743523630972944, 946013218182328112743523630972942, 946013218182328112743523630972946, 946013218182328112743523630972943] sub18_51 (by decide +kernel)
  private theorem end18_51_4x1 : Remainder graph18_51.1 u18_51_4x1 18 reps18_51 :=
    close reps18_51 [x58,x0,x11,x12,x25,x1,x2,x3,x54,x24,x32,x39,x45,x36,x43,x21,x22,x30,x31,x38] [946151867466211566992829672849581, 946151871999683390547705184125107, 946151867466211566992829672849582, 946151867466211566992829672849583, 946013218182328112743523630972948, 946013218182328112743523630972947, 946151867466211566992829672849580, 946151871999683390547705184125106, 946013222715799936298399142248458, 946013218182328112743523630972951, 946013218182328112743523630972949, 946013218182328112743523630972950] sub18_51 (by decide +kernel)
  theorem end18_51_4 : Remainder graph18_51.1 s18_51_4 18 reps18_51 := by
    apply split_at [x16]
    have h : ends graph18_51.1 s18_51_4 [x16] = [u18_51_4x0,u18_51_4x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_4x0,List.forall_mem_cons.mpr ⟨end18_51_4x1,(by simp)⟩⟩
  private theorem end18_51_5x0 : Remainder graph18_51.1 u18_51_5x0 18 reps18_51 :=
    close reps18_51 [x14,x12,x13,x58,x46,x51,x1,x2,x3,x4,x5,x21,x22,x23,x24,x36,x43] [946013141113307112310398347378714, 946013068577757935432631758880792, 946013068577757935432631758880793, 946013222715799936298399142248484, 946013141113307112310398347378713, 946013150180250759420390961840164, 946013068577757935432631758880794, 946013141113307112310398347378712] sub18_51 (by decide +kernel)
  private theorem end18_51_5x1 : Remainder graph18_51.1 u18_51_5x1 18 reps18_51 :=
    close reps18_51 [x58,x11,x12,x13,x25,x4,x1,x2,x3,x5,x49,x23,x31,x38,x36,x43,x21,x22,x30,x32,x39] [946013150180250759420390961840165, 946013141113307112310398347378716, 946013073111229758987748862066722, 946013141113307112310398347378717, 946013141113307112310398347378715, 946013218182328112743523630972961, 946013068577757935432631758880798, 946013073111229758987748862066723, 946013068577757935432631758880800, 946013068577757935432631758880799] sub18_51 (by decide +kernel)
  private theorem end18_51_5x2 : Remainder graph18_51.1 u18_51_5x2 18 reps18_51 :=
    close reps18_51 [x58,x11,x12,x13,x25,x5,x1,x2,x3,x4,x54,x24,x32,x39,x36,x43,x21,x22,x30,x31,x38] [946013222715799936298399142248485, 946013068577757935432631758880796, 946013218182328112743523630972962, 946013068577757935432631758880797, 946013068577757935432631758880795, 946013073111229758987748862066721, 946013141113307112310398347378718, 946013218182328112743523630972963, 946013141113307112310398347378720, 946013141113307112310398347378719] sub18_51 (by decide +kernel)
  theorem end18_51_5 : Remainder graph18_51.1 s18_51_5 18 reps18_51 := by
    apply split_at [x16]
    have h : ends graph18_51.1 s18_51_5 [x16] = [u18_51_5x0,u18_51_5x1,u18_51_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_5x0,List.forall_mem_cons.mpr ⟨end18_51_5x1,List.forall_mem_cons.mpr ⟨end18_51_5x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_51_6x0 : Remainder graph18_51.1 u18_51_6x0 18 reps18_51 :=
    close reps18_51 [x46,x25,x33,x61,x43,x49,x0,x1,x2,x3,x4,x11,x12,x13,x14,x26,x34] [946151722395113213237054903943242, 946151722395113213237054903943243, 946151790397190566559704389255249, 946151790397190566559704389255250, 946151717861641389681937800757329, 946151717861641389681937800757330, 946151867466211566992829672849482, 946151867466211566992829672849483] sub18_51 (by decide +kernel)
  private theorem end18_51_6x1 : Remainder graph18_51.1 u18_51_6x1 18 reps18_51 :=
    close reps18_51 [x61,x16,x25,x33,x19,x4,x0,x1,x2,x3,x47,x14,x23,x31,x26,x34,x11,x12,x21,x22,x30] [946151867466211566992829672849485, 946151867466211566992829672849484, 946151867466211566992829672849487, 946151867466211566992829672849486, 946151717861641389681937800757335, 946151717861641389681937800757334, 946151722395113213237054903943248, 946151717861641389681937800757332, 946151717861641389681937800757333, 946151717861641389681937800757331] sub18_51 (by decide +kernel)
  private theorem end18_51_6x2 : Remainder graph18_51.1 u18_51_6x2 18 reps18_51 :=
    close reps18_51 [x61,x16,x25,x33,x19,x5,x0,x1,x2,x3,x52,x15,x24,x32,x26,x34,x11,x12,x21,x22,x30] [946151722395113213237054903943245, 946151722395113213237054903943244, 946151722395113213237054903943247, 946151722395113213237054903943246, 946151790397190566559704389255255, 946151790397190566559704389255254, 946151867466211566992829672849488, 946151790397190566559704389255252, 946151790397190566559704389255253, 946151790397190566559704389255251] sub18_51 (by decide +kernel)
  theorem end18_51_6 : Remainder graph18_51.1 s18_51_6 18 reps18_51 := by
    apply split_at [x58]
    have h : ends graph18_51.1 s18_51_6 [x58] = [u18_51_6x0,u18_51_6x1,u18_51_6x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_6x0,List.forall_mem_cons.mpr ⟨end18_51_6x1,List.forall_mem_cons.mpr ⟨end18_51_6x2,(by simp)⟩⟩⟩
  private theorem end18_51_7x0 : Remainder graph18_51.1 u18_51_7x0 18 reps18_51 :=
    close reps18_51 [x7,x26,x34,x58,x19,x43,x4,x0,x1,x2,x14,x23,x31,x38,x16,x25,x33,x40,x11,x12,x21,x22,x30] [946013218182328112743523630973083, 946013222715799936298399142248609, 946013222715799936298399142248607, 946013218182328112743523630973082, 946013222715799936298399142248606, 946013222715799936298399142248608, 946013218182328112743523630973085, 946151871999683390547705184124995, 946013222715799936298399142248611, 946013218182328112743523630973084, 946013222715799936298399142248610, 946151867466211566992829672849474] sub18_51 (by decide +kernel)
  private theorem end18_51_7x1 : Remainder graph18_51.1 u18_51_7x1 18 reps18_51 :=
    close reps18_51 [x58,x7,x26,x34,x19,x43,x0,x1,x2,x3,x51,x15,x24,x32,x39,x16,x25,x33,x11,x12,x21,x22,x30] [946013222715799936298399142248613, 946013222715799936298399142248612, 946013222715799936298399142248615, 946013222715799936298399142248614, 946151871999683390547705184125001, 946151871999683390547705184125000, 946013218182328112743523630973097, 946013218182328112743523630973096, 946151871999683390547705184124997, 946151871999683390547705184124998, 946151871999683390547705184124996, 946151871999683390547705184124999] sub18_51 (by decide +kernel)
  theorem end18_51_7 : Remainder graph18_51.1 s18_51_7 18 reps18_51 := by
    apply split_at [x61]
    have h : ends graph18_51.1 s18_51_7 [x61] = [u18_51_7x0,u18_51_7x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_7x0,List.forall_mem_cons.mpr ⟨end18_51_7x1,(by simp)⟩⟩
  private theorem end18_51_8x0 : Remainder graph18_51.1 u18_51_8x0 18 reps18_51 :=
    close reps18_51 [x46,x16,x33,x61,x41,x47,x1,x0,x2,x3,x4,x11,x21,x22,x23,x19,x36] [946151722395113213237054903943229, 946151799464134213669697003716673, 946151790397190566559704389255221, 946151717861641389681937800757296, 946151717861641389681937800757301, 946151790397190566559704389255216, 946151867466211566992829672849469, 946151871999683390547705184124993] sub18_51 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_51_8x1 : Remainder graph18_51.1 u18_51_8x1 18 reps18_51 :=
    close reps18_51 [x61,x16,x25,x33,x26,x4,x0,x1,x2,x3,x49,x14,x23,x31,x19,x36,x11,x12,x13,x21,x30] [946151867466211566992829672849463, 946151867466211566992829672849462, 946151867466211566992829672849460, 946151867466211566992829672849459, 946151790397190566559704389255218, 946151722395113213237054903943213, 946151722395113213237054903943210, 946151717861641389681937800757294, 946151799464134213669697003716657, 946151717861641389681937800757291] sub18_51 (by decide +kernel)
  private theorem end18_51_8x2 : Remainder graph18_51.1 u18_51_8x2 18 reps18_51 :=
    close reps18_51 [x61,x16,x25,x33,x26,x5,x0,x1,x2,x3,x54,x15,x24,x32,x19,x36,x11,x12,x13,x21,x30] [946151722395113213237054903943223, 946151722395113213237054903943222, 946151722395113213237054903943220, 946151722395113213237054903943219, 946151717861641389681937800757298, 946151867466211566992829672849453, 946151867466211566992829672849450, 946151790397190566559704389255214, 946151871999683390547705184124977, 946151790397190566559704389255211] sub18_51 (by decide +kernel)
  theorem end18_51_8 : Remainder graph18_51.1 s18_51_8 18 reps18_51 := by
    apply split_at [x56]
    have h : ends graph18_51.1 s18_51_8 [x56] = [u18_51_8x0,u18_51_8x1,u18_51_8x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_8x0,List.forall_mem_cons.mpr ⟨end18_51_8x1,List.forall_mem_cons.mpr ⟨end18_51_8x2,(by simp)⟩⟩⟩
  theorem end18_51_9 : Remainder graph18_51.1 s18_51_9 18 reps18_51 :=
    close reps18_51 [x7,x0,x1,x2,x3,x56,x16,x25,x33,x40,x61,x19,x36,x43,x11,x14,x21,x22,x31,x38] [946013222715799936298399142248598, 946013222715799936298399142248594, 946013218182328112743523630973073, 946013218182328112743523630973072, 946013222715799936298399142248597, 946013222715799936298399142248599, 946151871999683390547705184124987, 946151871999683390547705184124984, 946151871999683390547705184124991, 946151871999683390547705184124990, 946151871999683390547705184124992, 946151871999683390547705184124985] sub18_51 (by decide +kernel)
  private theorem end18_51_10x0 : Remainder graph18_51.1 u18_51_10x0 18 reps18_51 :=
    close reps18_51 [x3,x0,x2,x61,x41,x47,x25,x11,x21,x22,x23,x16,x33,x40,x46,x19,x36] [946013218182328112743523630973076, 946013218182328112743523630973075, 946013218182328112743523630973071, 946013218182328112743523630973070, 946013222715799936298399142248591, 946013222715799936298399142248590, 946013222715799936298399142248596, 946013222715799936298399142248595] sub18_51 (by decide +kernel)
  private theorem end18_51_10x1 : Remainder graph18_51.1 u18_51_10x1 18 reps18_51 :=
    close reps18_51 [x61,x0,x1,x2,x26,x40,x43,x13,x22,x30,x16,x25,x33,x46,x19,x36,x11,x12,x14,x21,x31] [946151867466211566992829672849446, 946151867466211566992829672849448, 946151867466211566992829672849449, 946151867466211566992829672849452, 946151867466211566992829672849447, 946151867466211566992829672849455, 946151867466211566992829672849466, 946151867466211566992829672849468, 946013222715799936298399142248601, 946013222715799936298399142248600] sub18_51 (by decide +kernel)
  private theorem end18_51_10x2 : Remainder graph18_51.1 u18_51_10x2 18 reps18_51 :=
    close reps18_51 [x61,x0,x1,x2,x26,x46,x49,x14,x23,x31,x16,x25,x33,x40,x19,x36,x11,x12,x13,x21,x30] [946151871999683390547705184124966, 946151871999683390547705184124968, 946151871999683390547705184124969, 946151871999683390547705184124972, 946151871999683390547705184124967, 946151871999683390547705184124975, 946151871999683390547705184124986, 946151871999683390547705184124988, 946013218182328112743523630973081, 946013218182328112743523630973080] sub18_51 (by decide +kernel)
  theorem end18_51_10 : Remainder graph18_51.1 s18_51_10 18 reps18_51 := by
    apply split_at [x7]
    have h : ends graph18_51.1 s18_51_10 [x7] = [u18_51_10x0,u18_51_10x1,u18_51_10x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_51_10x0,List.forall_mem_cons.mpr ⟨end18_51_10x1,List.forall_mem_cons.mpr ⟨end18_51_10x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_51_0 : Remainder graph18_51.1 s18_51_11 18 reps18_51 := by
    apply branch18_51_0
    unfold kids18_51_0
    exact List.forall_mem_cons.mpr ⟨end18_51_0,List.forall_mem_cons.mpr ⟨end18_51_1,List.forall_mem_cons.mpr ⟨end18_51_2,(by simp)⟩⟩⟩
  private theorem joined18_51_1 : Remainder graph18_51.1 s18_51_12 18 reps18_51 := by
    apply branch18_51_1
    unfold kids18_51_1
    exact List.forall_mem_cons.mpr ⟨end18_51_3,List.forall_mem_cons.mpr ⟨end18_51_4,List.forall_mem_cons.mpr ⟨end18_51_5,(by simp)⟩⟩⟩
  private theorem joined18_51_2 : Remainder graph18_51.1 s18_51_13 18 reps18_51 := by
    apply branch18_51_2
    unfold kids18_51_2
    exact List.forall_mem_cons.mpr ⟨end18_51_6,List.forall_mem_cons.mpr ⟨end18_51_7,(by simp)⟩⟩
  private theorem joined18_51_3 : Remainder graph18_51.1 s18_51_14 18 reps18_51 := by
    apply branch18_51_3
    unfold kids18_51_3
    exact List.forall_mem_cons.mpr ⟨end18_51_8,List.forall_mem_cons.mpr ⟨end18_51_9,List.forall_mem_cons.mpr ⟨end18_51_10,(by simp)⟩⟩⟩
  private theorem joined18_51_4 : Remainder graph18_51.1 s18_51_15 18 reps18_51 := by
    apply branch18_51_4
    unfold kids18_51_4
    exact List.forall_mem_cons.mpr ⟨joined18_51_0,List.forall_mem_cons.mpr ⟨joined18_51_1,List.forall_mem_cons.mpr ⟨joined18_51_2,List.forall_mem_cons.mpr ⟨joined18_51_3,(by simp)⟩⟩⟩⟩
end
theorem checked18_51 : Pack.Checked graph18_51.1 18 reps18_51 :=
  Orchard.Stage.finish joined18_51_4
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_51LLL : passes 18 (((reps18_51.take 93).take 46).take 23) = true := by decide +kernel
  private theorem good18_51LLR : passes 18 (((reps18_51.take 93).take 46).drop 23) = true := by decide +kernel
  private theorem good18_51LL : passes 18 ((reps18_51.take 93).take 46) = true := divide 23 good18_51LLL good18_51LLR
  private theorem good18_51LRL : passes 18 (((reps18_51.take 93).drop 46).take 23) = true := by decide +kernel
  private theorem good18_51LRR : passes 18 (((reps18_51.take 93).drop 46).drop 23) = true := by decide +kernel
  private theorem good18_51LR : passes 18 ((reps18_51.take 93).drop 46) = true := divide 23 good18_51LRL good18_51LRR
  private theorem good18_51L : passes 18 (reps18_51.take 93) = true := divide 46 good18_51LL good18_51LR
  private theorem good18_51RLL : passes 18 (((reps18_51.drop 93).take 46).take 23) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_51RLR : passes 18 (((reps18_51.drop 93).take 46).drop 23) = true := by decide +kernel
  private theorem good18_51RL : passes 18 ((reps18_51.drop 93).take 46) = true := divide 23 good18_51RLL good18_51RLR
  private theorem good18_51RRL : passes 18 (((reps18_51.drop 93).drop 46).take 23) = true := by decide +kernel
  private theorem good18_51RRR : passes 18 (((reps18_51.drop 93).drop 46).drop 23) = true := by decide +kernel
  private theorem good18_51RR : passes 18 ((reps18_51.drop 93).drop 46) = true := divide 23 good18_51RRL good18_51RRR
  private theorem good18_51R : passes 18 (reps18_51.drop 93) = true := divide 46 good18_51RL good18_51RR
  private theorem good18_51 : passes 18 reps18_51 = true := divide 93 good18_51L good18_51R
end
theorem valid18_51 : ∀ k ∈ reps18_51, Packing (Keys.row 18 k) := sound good18_51
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_51 : List Nat := [0x7ab67957848a45938b35a34626823719b16a147125089056024013]
def set18_51_0 : List Pair := (Classify.Pack.Term.reps18_51.drop 0).zip [.a 0xb1937a143690645716246258480523f51300123412340 0x20060346 1 [0x8000018ab],.a 0xb1937a143590645715245806282346f61300123412340 0xa0000000 11 [0x50c0c01011080cc0000467a,0xc20090407000003789],.a 0xb1937a134790645715266148380524f52300123412340 0xa0020000 28 [0x15080b41000256a,0x140c044100e0804800004789,0x1508018100028ab],.a 0xb1937a134690645714266158380524f52300123412340 0x100040000 116 [0x5f0a010c401021813d080eb82016800006789,0xbe840508100028ab],.a 0xb1937a163490645714266358480523f51200132413240 0x20080246 1 [0x8000018ab],.s 0x301000005000900000002040c000a020300c0004000210010004a000804300102008a,.s 0x180001000510100000000410020000001100000004020400060009110101340154,.a 0xb1937a143690645712466158280534f52300132413240 0xa0040000 22 [0x18040b800002789,0x2020120400c000038ab]]
def set18_51_8 : List Pair := (Classify.Pack.Term.reps18_51.drop 8).zip [.s 0x4101010109000a00002100050002140005064100602121000902590018022000020011,.s 0x4101002109000800082100000000110101060000500090003102500408103901000162,.s 0x101020301001300100001011002060026011800420628002a01200400006a00dc0013,.s 0x1020000310b03000100010002082000220040004208000122016a0912104a00f40216,.a 0xb1937a153490648714824506261385f52300123812380 0x20060000 1 [0xc0000167a],.s 0x10001100020900000000120206012a00000000030208060014090a001201360508,.s 0x90003008001820022090000010106016808120c440020009a0028010005300116090a,.s 0x110011001100050000040200100000001000000a04007101060c00010800040851]
def set18_51_16 : List Pair := (Classify.Pack.Term.reps18_51.drop 16).zip [.s 0xc00080008001400000412090802020200000000040c0001020009001801300147,.s 0x3001000000100030003000101000101c0000900500991003000050800003908121911,.a 0xb1937a1734906487824680536f6120513240142314230 0xc0040000 2 [0x12100161807c2000356a,0x6e1007810002579,0x2608100000028ab],.s 0x3000500030105000500020006002801230ac0004000240224050e030800210112018c,.a 0xb1937a153690648712868052361425f53400132413240 0x80040000 14 [0x442000147a,0x68600820002579,0x28000018ab],.a 0xb1937a173690648724868052361425f51300123412340 0x40040346 1 [0x82000145a,0x1400001579,0xc000018ab],.s 0x30100020301030001000300020122002200c200420024002a012e0118003200540216,.a 0xb1937a173590648724866152350482f41300123812380 0x6000012a 7 [0xc3024100c2000346a,0xc300c201c10003579]]
def set18_51_24 : List Pair := (Classify.Pack.Term.reps18_51.drop 24).zip [.s 0x800040009000800000412000603020041000001000811010000090068012a0002,.a 0xb1937a134790845715828354660312f34200142514250 0x20040257 1 [0x3100c2000256a,0x820001679,0xc000018ab],.s 0x1200040008080200000500020500050429000000080c010116000104000035037d,.s 0x5000005090508012000110194043000010201004200230a6100500408001101100b6d,.s 0x12000900100902080200000400042300030000000202410a14000101000035097d,.s 0x300050500000201200000041200230a44000000210504091c0501000100310a74,.s 0x1101080188002108000028090000000c010000006000220848020c0422003102090014,.s 0x11010801850008000c090024000220000508000060002000090010022800200100005c]
def set18_51_32 : List Pair := (Classify.Pack.Term.reps18_51.drop 32).zip [.s 0x11010201850000000009002100020001240009006000280019010a0122003100100011,.a 0xb1937a134590846712848263560315f34200142514250 0xc0020000 1 [0xa880500c0be1007810004579,0xc1000167a,0x7c000018ab],.s 0x40808020005001400000004083200220804000000040a0505000328011101100146,.a 0xb1937a173490846724868234560312f35100142514250 0x180000000 44 [0x56438014f1806648a0077c402700180bd00802c882013dc0000856a,0x2b2020153c000028ab],.s 0x9000400100028000800000420000002000000000100010049060104010135007b,.s 0x3001100180201000a082400030402042102c000420820002003090403006106300056,.s 0x20000000000020000010100040132010a000001020108000000120010002e021c,.s 0x200000000000200000101000100040038000001030000020800100011000c0123]
def set18_51_40 : List Pair := (Classify.Pack.Term.reps18_51.drop 40).zip [.s 0x50000010102000001000011008102000000010c000a0082000441780018001800020004,.s 0x50000040102020c010400100380007202420214000804850045054800190558103204d6,.a 0xb1938a1635908468256760523f5140713240123412340 0x60000568 1 [0x1c40203010201c1000448a,0x184010300c202410004579],.k,.a 0xb1938a1635906458052663475f5120714230132413240 0x20020586 1 [0x3080c1000248a,0x2080c000027ab],.a 0xb1938a1635908468256760523f5140712340132413240 0x2002056b 1 [0x8203040c0000348a],.s 0x110100018805000020084110240055030004010200022204f8020d06a002490408113a,.s 0x50000010104000000040009008100240001000000120082447800140210021100060022]
def set18_51_48 : List Pair := (Classify.Pack.Term.reps18_51.drop 48).zip [.s 0x1001040504080000000024000400000401000000200a0000060003043902311057,.s 0x1100000024000600000000002100210302000008030000001d0900040000190100,.s 0x10005050000020100000000130101084400000033050400190003013801210a47,.s 0x30003002309100122000300020106087001c600120490011201780c000038014e0506,.s 0x40024090400240000010408720500040100000015000800000c000041050a0449,.s 0x800050201000800000114000403030010000000010a11005c0009043804300343,.s 0x100210911002100000500000800010000000002040871001e0c00004100120041,.s 0x500030103011000020011048502110605007400030001007504f10020010905080975]
def set18_51_56 : List Pair := (Classify.Pack.Term.reps18_51.drop 56).zip [.s 0x9000a00000000000300060022011000000022050600000100050001020104,.s 0xc000a000000000021040c000502280000030100000011030004000104000f,.s 0x30008000901010118000300020406180201c2000a04800812017a04180010004e001b,.s 0x303000101011001110300000005c40010011000420030002200fa041201200020081d,.s 0x80009010300100000000104001804000000000012080a000a0012011000660011,.s 0x30008000801040000000205120303005800000114000801160009040801360142,.s 0x3000800080105000000020402010302510000001000080114000904110038004e,.s 0x500080008010400000010000802030210000000010401005400090511013e004f]
def set18_51_64 : List Pair := (Classify.Pack.Term.reps18_51.drop 64).zip [.a 0xb1938a153490648805277134661235f52400142314230 0x40060000 1 [0x1000001579,0x86028a06100a18101000568a,0x8300017ab],.s 0x10104050000120000042400010504000000000031000900440003047002280901,.s 0x21008700070300030111000220114a0120001e000a00a6017009bc0200012c0404071d,.s 0x1000100000101110000000103020500010a000200420022003a002a0406012a00f60502,.s 0x30006000303000000002000420128000a00000006007005420200000001020101,.s 0x60002020000020000004100220150000600000000020001040006006809220101,.a 0xb193aa154790648713266143550482f42300123812380 0xc0060000 28 [0x340c052101e410003579,0x1f41000168a,0x6c0000178b],.s 0x500060005050000000042002e03210a0000000005027505420100000000040100]
def set18_51_72 : List Pair := (Classify.Pack.Term.reps18_51.drop 72).zip [.s 0x504040005050000000164002201030a0000000005027900460218000000040300,.s 0x30202000303000000010301640022000a00000006017a00460118000000040300,.s 0x50301030003000106000501040090002100490022002100610a590000005000100602,.s 0x4140000028102000504000c1085028400240201080000080000001200a200200818025f,.s 0x50020052109000405001000a6003a0203080500010201082500f00a080170010604d2,.s 0x900030502008605020500012110090205007100110080085106bc000800190406057d,.s 0x411000102a1000002020011008200200122000c080002060056119409a201600130011f,.a 0xb193aa1647908468243671326f6051512340142314230 0x20020000 2 [0xc00001579,0x2080c1000258a,0xc0000178b]]
def set18_51_80 : List Pair := (Classify.Pack.Term.reps18_51.drop 80).zip [.a 0xb193aa154890846823567132460312f34500142514250 0x60020000 1 [0x1440243008103020004579,0x2420101000267a,0x1410100000278b],.s 0x50301030102020002000901c00210004502690022032300211249000800690012007a,.a 0xb193aa174690845826347243560315f31200142514250 0x60040000 2 [0x1410080000258a,0x105008402430003679,0xc1000178b],.s 0x400040505000400000042016401020c0000000224000000040009027900260506,.a 0xb193aa1648908458263560534f5120713240142314230 0x60020568 1 [0x2020101000257a,0x2c10001679,0x100000178b],.s 0x20002030300020000010200420164000c0000012400000004000a017a00260506,.s 0x110501008a030a000409000100042814410245001101a0400500b0000801780106102f,.s 0x505020500000000000106000500e100211001000300030a2009fc0003082802200202]
def set18_51_88 : List Pair := (Classify.Pack.Term.reps18_51.drop 88).zip [.s 0x1000500070000011200010021050a002a001e05160022001c10300104012004cc0c03,.s 0x10100110002000a00090400000200420604020000240000000601600028000f,.s 0x8000900030210001103060552001003060404051200000008051201020c09,.a 0xb1379a173672435340824618990615f62500125812580 0x8000012a 1 [0x718088a02c4000345a,0x312028800c3810180b0a02040006678],.s 0x2000800030011001202000140001e0306040000020000000a05120136050e,.s 0x2100210086000a00030000000803040168090e21240404002600301108050801060718,.a 0xb1379a143790615120677824562483f23500345834580 0x20060000 1 [0xc0000156a],.s 0xa00080012000200020402040000480000040004000000000a000800780011]
def set18_51_96 : List Pair := (Classify.Pack.Term.reps18_51.drop 96).zip [.s 0x3000101000006010001020300001a000c00200214000000020144002a0513,.a 0xb1379a173472435380628259490615f61400124512450 0xe0020000 22 [0x1047038c602dc50180400a0302a42011c1000756a,0x1042018c101cc000038ab],.a 0xb1379a163471482380528945690615f62400124512450 0x80040000 7 [0x68401c10002367,0x5c2000157a,0x28000018ab],.s 0x1040005000100250005000203020d00000a020c001e000002000022091a0117,.s 0x100020009001102020200002a000406060020000600000102051a01260005,.a 0xb1379a163790815120477258682435f23600345634560 0x600a0000 14 [0x8801870186018503440103000645a,0x2440001469,0x8000018ab],.s 0x30003000602100002040d0305025503e00058032a001100300621040803280b120169,.a 0xb1379a1734782353026869012f2450915480145814580 0x80000236 1 [0x1620040c048403c10004467,0x5840441000256a]]
def set18_51_104 : List Pair := (Classify.Pack.Term.reps18_51.drop 104).zip [.a 0xb1379a173472345360588902491546f61200142514250 0x80060000 7 [0x242000156a,0x514080402840003678,0x282028000028ab],.s 0x30005030801000108000e012600020a0103d20021061111300a6c00020079030c0633,.s 0x50005000400040402012d000000440100022400200101302100a8000003380106006a,.s 0x300020002000000080200020400610008010000000604000802110510007d,.s 0x8050001080512050a001000010240000904080000015100030020032d0c21,.s 0x8000a010000080000050304000244000a00080000020000020130000c0417,.s 0x800080008000001010400090400020400010408060000000a006a0176030f,.s 0x300020002000a000102060160010a0100000a010a0000000a0222017e0403]
def set18_51_112 : List Pair := (Classify.Pack.Term.reps18_51.drop 112).zip [.a 0xb1379a1735724363024889026f2510916450145614560 0x14000014a 21 [0x400800c00e03411809422812c0402ac0604550804560807580000946a,0x400080804000028ab],.s 0x5000503000004000400080024022803000010002000103030080c000002000516006f,.a 0xb1379a1537908161402778456f4230826350253625360 0x80000147 14 [0x318010a020400e180408028204c00007459,0x6020300000246a,0x102008000028ab],.s 0x210000210080400900080000040200040400000010010a22008101a800020079030c001d,.s 0x211000000130301000010010442013204120000010601500160040a115a007a0204,.s 0x4100810009200900000011008103061400001222000406051600b40000052201120502,.s 0x501840002000d02002114008600e20303005422410405021005f00009055103345144,.s 0x50009000a00010015001000a214020303005500010001043001f202010501013c00d9]
def set18_51_120 : List Pair := (Classify.Pack.Term.reps18_51.drop 120).zip [.s 0x12000300080a020000000200040452014e0000040001040004000a0c02007c011c,.s 0x200000300020302000002010046016800160000010001040146000a004a017e021e,.s 0x14000800050a000000000600700102005100000005061100200200091102000101,.s 0xc000a00090034000000140c0a0300004900000005061100200400000001020100,.s 0x90200000600220386000902840005054100780600010206f014010008034802004848,.a 0xb1a38a345790615805277134661235f52400142314230 0x20060000 1 [0xc00001489],.s 0x1100810030090000200900090010190c010209005009c81030011a040100000421113e,.s 0x141000001050008042a20000011000404040000001800810080000e24a0045102150025]
def set18_51_128 : List Pair := (Classify.Pack.Term.reps18_51.drop 128).zip [.a 0xb1a38a354890815827567134560312f34200142514250 0xc0020000 22 [0xc1c036300445029080250805a180c810007469,0xc0801e0801c0000379b],.s 0x80800001201000008000000020000004900000001010000200002007901050416,.s 0x21008303020202000a1100030201460060105c0044142401e000180100055a004a031a,.s 0x10008000a0023000002000004006200020000012405080000040a007a0032051f,.s 0x8000800080008000001040c0000000200000004000a010008000900690136030c,.a 0xb1a38a3548908168265760534f5120714230132413240 0x2000013a 1 [0x3080c10002459],.s 0x1100020385030c1020090004050211026104190042010204b00a1005000079050a113d,.s 0x1100830380030c1006180904840235014002381200022202f80a0c0100027800080817]
def set18_51_136 : List Pair := (Classify.Pack.Term.reps18_51.drop 136).zip [.s 0x500050503038000240514008400e905440000064100210a5004e80400000000085041,.s 0x50000050005020000001100b000110105000500030201081502f500080121000e0918,.s 0x30010020d0080012206090980021003a404310609010008b019d2050300780439424e,.a 0xb1a38a354690816824566037271534f31200142514250 0x60040000 7 [0xc2020103400003459,0x8201c10300000378a],.a 0xb1a38a3748908168265771246f6031351420142514250 0x120040000 76 [0x9f1c00f46021e140558402470c08b420006459,0x13d0405880000279b],.s 0x9008800000598001800180c210581040310040a030401104000f00002003100010c19,.s 0x90009000900000001050008040102000c0036080a00000400010201540216,.s 0x3000200110023000105060040000e060c0036010a00000200010201580317]
def set18_51_144 : List Pair := (Classify.Pack.Term.reps18_51.drop 144).zip [.s 0x103000900090000010300020102005805040404002e00000008004a0110051e,.s 0x1001000000010060401100008050400040000000000020302003e051c,.s 0x10003000300010103010202060002005201c200100218002401300006026c01b0001f,.s 0x90009010100000003010205000152000c050604160000000a050801260710,.s 0x2000101000a0302020601060042000c020001000000000a0042003c0003,.s 0x90208000300000301004605000110000c040a040400000002054000620114,.s 0x100050000000101000004004200020200000000080030002010300002000601e60019,.s 0x1011200000000010305040102010a051e00000004000000080010000a0116]
def set18_51_152 : List Pair := (Classify.Pack.Term.reps18_51.drop 152).zip [.s 0x50005020400040004002c00000265010102090230001030300410021002100012017f,.s 0x201000c010202000505001102050039010100030000067c001804180c080322,.s 0x900090109002300000001010008000102000000160c06007804100000011a0407,.s 0x41000000052010001000090081010001020004222200220006042c0412010201320514,.s 0x900090109002500000100080000010201000000150c05007804100000011a0407,.a 0xb173aa145690615725366128480523f53400132413240 0xa0040000 56 [0x61402c40150c0d020004479,0x18080d41000278a,0x6040140000289b],.s 0x82000906000012112100430544040a0110120a00820404401800020500112a0401,.s 0xa0009030900430000000000440808000200000014040400020002000201360012]
def set18_51_160 : List Pair := (Classify.Pack.Term.reps18_51.drop 160).zip [.s 0x10012001002010102000102010100005a010400220822002200200806006c00fc080a,.a 0xb173aa154690614726346138550423f48200123812380 0x80040000 2 [0x1020050c058402810004579,0x81000178a,0x440000189b],.s 0x810001040c001011040446009002020001120804810004014000080058001648d0,.s 0xc0009008d004505100084080800000200060800840404000200010001013648d2,.s 0x500090003030a0018001100a200201102000c00220612002201280300000201000113,.s 0x4100062000000b0003001102c005020048101222220006002001060010140001160206,.a 0xb173aa164590614723466823580534f51200132413240 0x80020000 7 [0xa1812080f8207800004579,0x50804800181000378a],.a 0xb173aa164590614726346358480523f51200132413240 0x40060246 2 [0x820001579,0x102000178a,0x80000189b]]
def set18_51_168 : List Pair := (Classify.Pack.Term.reps18_51.drop 168).zip [.s 0x10301000302010001000103020144010a001e002200180022007e0006014801f00908,.s 0x40002000100000042000401420500000003000002012e0004014800020512,.s 0x500010104012404000000004800030214000001400004001e0008055101100012,.s 0x180001000511180000050010020000001100000444000400060008110101100410,.s 0x6000a000a0002000000100520054c101600000304040801060102050201600719,.s 0x2000200120052040000000404006800060000000001000100000a005211340113,.s 0x40004001400540400000000680400060000000000020001000009005109340113,.s 0xa0008000c01440000000608100202005100000000040001040009001000320010]
def set18_51_176 : List Pair := (Classify.Pack.Term.reps18_51.drop 176).zip [.a 0xb1a37a364590615712566148280534f52300132413240 0xe0020000 14 [0x1e040204301cc201081014c0000578a,0xf430178201bc1000389b],.s 0x103000202050101000003060004026302490000010100700c300119005111300413,.s 0x400000000220110300210100030104100601460012048a000a00280412000e11a6020d,.s 0x30000420a0000030000090000460020041c0000004a000a002a010010020002001b,.a 0xb1a37a3847906177258680524f5130614230123412340 0x40040000 4 [0x40c0e100c10003459,0x80000189b],.s 0x1000a000900020000030001460524000400000100015800040012050800240a16,.s 0x1100090009010100000c00010400000400000000050451012e00090a0100340116,.a 0xb1a37a345790617726848052361435f51200132413240 0x2006013a 1 [0x2040800002459]]
def set18_51_184 : List Pair := (Classify.Pack.Term.reps18_51.drop 184).zip [.s 0x3011202040086000206090884020501a00079064201220030060001100a580900417b,.s 0x501000001000c010c0005040500a400010200004200230220003d040802500114030f]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_51_0 : good 18 openCases18_51 set18_51_0 = true := by decide +kernel
  private theorem pass18_51_8 : good 18 openCases18_51 set18_51_8 = true := by decide +kernel
  private theorem pass18_51_16 : good 18 openCases18_51 set18_51_16 = true := by decide +kernel
  private theorem pass18_51_24 : good 18 openCases18_51 set18_51_24 = true := by decide +kernel
  private theorem pass18_51_32 : good 18 openCases18_51 set18_51_32 = true := by decide +kernel
  private theorem pass18_51_40 : good 18 openCases18_51 set18_51_40 = true := by decide +kernel
  private theorem pass18_51_48 : good 18 openCases18_51 set18_51_48 = true := by decide +kernel
  private theorem pass18_51_56 : good 18 openCases18_51 set18_51_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_51_64 : good 18 openCases18_51 set18_51_64 = true := by decide +kernel
  private theorem pass18_51_72 : good 18 openCases18_51 set18_51_72 = true := by decide +kernel
  private theorem pass18_51_80 : good 18 openCases18_51 set18_51_80 = true := by decide +kernel
  private theorem pass18_51_88 : good 18 openCases18_51 set18_51_88 = true := by decide +kernel
  private theorem pass18_51_96 : good 18 openCases18_51 set18_51_96 = true := by decide +kernel
  private theorem pass18_51_104 : good 18 openCases18_51 set18_51_104 = true := by decide +kernel
  private theorem pass18_51_112 : good 18 openCases18_51 set18_51_112 = true := by decide +kernel
  private theorem pass18_51_120 : good 18 openCases18_51 set18_51_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_51_128 : good 18 openCases18_51 set18_51_128 = true := by decide +kernel
  private theorem pass18_51_136 : good 18 openCases18_51 set18_51_136 = true := by decide +kernel
  private theorem pass18_51_144 : good 18 openCases18_51 set18_51_144 = true := by decide +kernel
  private theorem pass18_51_152 : good 18 openCases18_51 set18_51_152 = true := by decide +kernel
  private theorem pass18_51_160 : good 18 openCases18_51 set18_51_160 = true := by decide +kernel
  private theorem pass18_51_168 : good 18 openCases18_51 set18_51_168 = true := by decide +kernel
  private theorem pass18_51_176 : good 18 openCases18_51 set18_51_176 = true := by decide +kernel
  private theorem pass18_51_184 : good 18 openCases18_51 set18_51_184 = true := by decide +kernel
end
def table18_51 := set18_51_0 ++ set18_51_8 ++ set18_51_16 ++ set18_51_24 ++ set18_51_32 ++ set18_51_40 ++ set18_51_48 ++ set18_51_56 ++ set18_51_64 ++ set18_51_72 ++ set18_51_80 ++ set18_51_88 ++ set18_51_96 ++ set18_51_104 ++ set18_51_112 ++ set18_51_120 ++ set18_51_128 ++ set18_51_136 ++ set18_51_144 ++ set18_51_152 ++ set18_51_160 ++ set18_51_168 ++ set18_51_176 ++ set18_51_184
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_51 : Eliminate 18 Classify.Pack.Term.reps18_51 openCases18_51 := by
  exact Audit.Short.finish table18_51 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_51_0 pass18_51_8) pass18_51_16) pass18_51_24) pass18_51_32) pass18_51_40) pass18_51_48) pass18_51_56) pass18_51_64) pass18_51_72) pass18_51_80) pass18_51_88) pass18_51_96) pass18_51_104) pass18_51_112) pass18_51_120) pass18_51_128) pass18_51_136) pass18_51_144) pass18_51_152) pass18_51_160) pass18_51_168) pass18_51_176) pass18_51_184) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_51 : List Nat := []
theorem final18_51 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_51 retained18_51 :=
  finish18 _ _ _ screened18_51 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_52 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(2,9),(3,9),(4,10),(5,11),(6,11),(7,10),(7,11),(9,11)],[9,4,10,11,0,7,1,8,2,3,5,6],2616500,16)
end Orchard.Orbit
namespace Orchard.Stage
def s18_52_0 : List Triple := Classify.Keys.row 6 0x1ab28b34b26a38a59a
def s18_52_1 : List Triple := Classify.Keys.row 6 0x1ab28b34b26a35a89a
def s18_52_2 : List Triple := Classify.Keys.row 6 0x1ab28b34b23a59a68a
def s18_52_3 : List Triple := Classify.Keys.row 6 0x1ab28b34b23a56a89a
def s18_52_4 : List Triple := Classify.Keys.row 6 0x1ab23b48b28a36a59a
def s18_52_5 : List Triple := Classify.Keys.row 6 0x1ab23b48b26a35a89a
def s18_52_6 : List Triple := Classify.Keys.row 6 0x14b2ab38b19a36a58a
def s18_52_7 : List Triple := Classify.Keys.row 6 0x14b2ab38b16a35a89a
def s18_52_8 : List Triple := Classify.Keys.row 6 0x14b2ab38b13a59a68a
def s18_52_9 : List Triple := Classify.Keys.row 6 0x14b2ab38b13a56a89a
def s18_52_10 : List Triple := Classify.Keys.row 3 0x1ab28b34b
def s18_52_11 : List Triple := Classify.Keys.row 3 0x1ab23b48b
def s18_52_12 : List Triple := Classify.Keys.row 3 0x14b2ab38b
def s18_52_13 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_52_0 : List (List Triple) := [s18_52_0,s18_52_1,s18_52_2,s18_52_3]
private def maps18_52_0 : List Nat := [946143133883891497779115376099331,946151799464134213669697003716610,946143206419440674657123556507650,946151799464134213669697003716609,946151799464134213669697003716608,946143206419440674657123556507649,946143206419440674657123556507648]
def kids18_52_1 : List (List Triple) := [s18_52_4,s18_52_5]
private def maps18_52_1 : List Nat := [946151871981974516236943951659009,946151799446425339358935771250688,946143133866182623468354143633409,946151871981974516236943951659008,946151799464134213669697003716608,946143206419440674657123556507648]
def kids18_52_2 : List (List Triple) := [s18_52_6,s18_52_7,s18_52_8,s18_52_9]
private def maps18_52_2 : List Nat := [946143133883891497779115376099331,946151799464134213669697003716610,946143206419440674657123556507650,946151799464134213669697003716609,946143206419440674657123556507649,946151799464134213669697003716608,946143206419440674657123556507648]
def kids18_52_3 : List (List Triple) := [s18_52_10,s18_52_11,s18_52_12]
private def maps18_52_3 : List Nat := [946013222715799936298399142248448,946013222698091061987637909782530,946013222698091061987637909782528,946013222715799936298399142248450,946013222715799936298399142248449,946151871981974516236943951659010,946143133883891497779115376099330,946143133866182623468354143633409,946151871981974516236943951659008,946143133883891497779115376099328]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_52_0 : allSteps graph18_52.1 kids18_52_0 (starPaths graph18_52.1 s18_52_10 0xb9876543210a 8) maps18_52_0 = true := by decide +kernel
  theorem branch18_52_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_52_0, Remainder graph18_52.1 B m keys) :
      Remainder graph18_52.1 s18_52_10 m keys :=
    reduce 0xb9876543210a 8 maps18_52_0 pass18_52_0 h
  private theorem pass18_52_1 : allSteps graph18_52.1 kids18_52_1 (starPaths graph18_52.1 s18_52_11 0xb9876543210a 8) maps18_52_1 = true := by decide +kernel
  theorem branch18_52_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_52_1, Remainder graph18_52.1 B m keys) :
      Remainder graph18_52.1 s18_52_11 m keys :=
    reduce 0xb9876543210a 8 maps18_52_1 pass18_52_1 h
  private theorem pass18_52_2 : allSteps graph18_52.1 kids18_52_2 (starPaths graph18_52.1 s18_52_12 0xb9876543210a 8) maps18_52_2 = true := by decide +kernel
  theorem branch18_52_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_52_2, Remainder graph18_52.1 B m keys) :
      Remainder graph18_52.1 s18_52_12 m keys :=
    reduce 0xb9876543210a 8 maps18_52_2 pass18_52_2 h
  private theorem pass18_52_3 : allSteps graph18_52.1 kids18_52_3 (starPaths graph18_52.1 s18_52_13 0xa9876543210b 6) maps18_52_3 = true := by decide +kernel
  theorem branch18_52_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_52_3, Remainder graph18_52.1 B m keys) :
      Remainder graph18_52.1 s18_52_13 m keys :=
    reduce 0xa9876543210b 6 maps18_52_3 pass18_52_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_52 : List Nat := [0x8ab59a47846936735826825724b23a17916a14513b089056034012,0x8ab59a47846936835726725824b23a17916a14513b089056034012,0x8ab59a48946736835727825624b23a17916a14513b069058034012,0x8ab59a48946737835626825724b23a17916a14513b069058034012,0x8ab78959a45636834726725824b23a16a15714913b069048035012,0x8ab58956a47937834626825724b23a19a16714513b069048035012,0x8ab78956a45936834726725824b23a19a15714613b069048035012,0x8ab69a57846745935a34826824b23717915613b12a089036025014,0x8ab69a57846845935a34726724b23817915613b12a089036025014,0x8ab69a57847945635a34826824b23716715913b12a089036025014,0x8ab57947846936835a26a25824b23719a16714513b089056034012,0x8ab78946845936735a26a25724b23819a15614713b069058034012,0x8ab57947846936a35826825a24b23719a16714513b089056034012,0x8ab57856947936a34826825a24b23719a16714513b089046035012,0x8ab67957845936a34826825a24b23719a15614713b089046035012,0x8ab78946845936a35726725a24b23819a15614713b069058034012,0x8ab78956845936a34726725a24b23819a15714613b069048035012,0x8ab78956945836a34726725a24b23819a15714613b068049035012,0x89a67848b45936a3572ab25624723817915a14613b069058034012,0x89a57856948b36a3472ab26724523817915a14613b068049035012,0x78959a48b45638a3672ab26824723516a15714913b069058034012,0x78959a48b46738a3562ab26824523716a15714913b069058034012,0x59a57848b46938a3672ab26824723517916a14513b089056034012,0x67859a48b46938a3572ab25824723617916a14513b089056034012,0x59a57848b46938a3673452ab26824717916a13b125089056023014,0x78968a48b45936735a2ab25624723819a15714613b069058034012,0x78968a48b45936735a2ab25724623819a15614713b069058034012,0x68a57948b46937835a2ab25824723619a16714513b089056034012,0x78958a56948b36a3472ab25724623819a16714513b068049035012,0x78958a56948b36a3472ab26724523819a15714613b068049035012,0x58a57948b46937836a2ab26824723519a16714513b089056034012,0x58a56948b47937836a2ab26825723419a16714513b089046035012,0x67958a48b45937836a2ab26825723419a15614713b089046035012,0x78956a48b45938a3672ab26824723519a15714613b069058034012,0x78956a48b45938a3573462ab26824719a16713b125069058023014,0x8ab69a57845936734826825a24723b17915614b13a089046035012,0x8ab69a57845936834726725a24823b17915614b13a089046035012,0x8ab57946945837836a26825a24723b19a16714b135089056034012,0x8ab67958945736a34827825a24623b19a15614b137068049035012,0x8ab59a48946736835727826a24523b17915614b13a069058034012,0x8ab78959a45636734826a25824723b16915714b13a068049035012,0x8ab59a47946836735827826a24523b16915714b13a089056034012,0x8ab59a56847936734827826a24523b16915714b13a089046035012,0x8ab57948946736835a27826a24523b19a15614b137069058034012,0x8ab78946745936835a26a25724823b19a15614b137069058034012,0x89a5674784593ab36828b25a24623717916a14b135069058034012,0x89a5784794563ab36828b26725a23416a15914b137069048035012,0x68a5794694583ab37828b25a24723619a16714b135089056034012,0x68a5794894563ab37828b25a24723619a16714b135069058034012,0x68a5694794583ab37828b26725a23419a15714b136089046035012,0x68a5894794563ab37828b26725a23419a15714b136069048035012,0x89a5785694673ab34828b26a24523717915a14b136068049035012,0x58a5794784693ab36828b26a24523719a16714b135089056034012,0x68958a5794783ab34628b26a24523719a16714b135056049038012,0x67858a5694793ab34828b26a24523719a15714b136089046035012,0x78958a5694673ab34828b26a24523719a15714b136068049035012,0x67958a4784593ab36828b26a25723419a15614b137089046035012,0x89a56a47946838b3572ab27824523616715914b13a069058034012,0x89a57856a47938b3462ab26824523716715914b13a069048035012,0x78969a58a45638b3472ab25724823616715914b13a068049035012,0x78969a58a45738b3462ab25624823716715914b13a068049035012,0x69a58a47845938b3672ab26825723417915614b13a089046035012,0x69a67858a45938b3472ab25724823617915614b13a089046035012,0x69a67858a45938b3563472ab25724817914b13a126089046023015,0x68a59a47945838b3672ab27824623516915714b13a089056034012,0x68a59a47945838b3672ab27825623416915714b13a089046035012,0x68a59a48945738b3672ab27824623517915614b13a069058034012,0x68a59a48946738b3572ab27824523617915614b13a069058034012,0x89a56747946838b35a2ab27824523616a15914b137069058034012,0x89a67847945638b35a2ab25724823616a15914b137069058034012,0x78968a46745938b35a2ab25624823719a15714b136069058034012,0x68a57948946738b35a2ab27824523619a15614b137069058034012,0x78968a46745938b35a2ab25724823619a15614b137069058034012,0x89a57946745838b36a2ab27825623416915a14b137068049035012,0x58a57947846938b36a2ab26824523719a16714b135089056034012,0x67958a47845938b36a2ab26825723419a15614b137089046035012,0x89a57948b45637836a26825a24723b1ab167149135069058034012,0x69a57848b45938a36726825a24723b1ab179146135089056034012,0x69a57848b45938a36726825a24723b1ab179156134089046035012,0x89a56748b47936835a27826a24523b1ab159146137069058034012,0x89a57948b46736835a27826a24523b1ab156149137069058034012,0x78959a48b45638a36726a25824723b1ab169157134068049035012,0x59a56848b47938a36727826a24523b1ab169157134089046035012,0x78959a56848b36a34728a25724623b1ab167149135069045038012,0x68959a57848b36a34728a26724523b1ab179146135056049038012,0x67859a48b47936a35828a25724623b1ab169145137089056034012,0x59a56848b47937836a28a26724523b1ab169157134089046035012,0x89a56a47845938b36726825724b23a1ab179146135069058034012,0x69a58a47845938b36726825724b23a1ab179146135089056034012,0x69a58a47845938b36726825724b23a1ab179156134089046035012,0x78968a59a45638b34726725824b23a1ab157149136069048035012,0x68a59a48945738b36727825624b23a1ab179146135069058034012,0x68a59a48946738b35727825624b23a1ab179145136069058034012,0x68a59a47945838b36727825624b23a1ab169157134089046035012,0x89a56747845938b36a26825a24b2371ab179146135069058034012,0x89a57947845638b36a26825a24b2371ab167149135069058034012,0x89a57846745938b36a26825a24b2371ab179156134069048035012,0x89a57847945638b36a26825a24b2371ab167159134069048035012,0x59a57847946838b36a28a26724b2351ab169145137089056034012,0x67859a48945738b36a28a25624b2371ab179146135069058034012,0x78959a46845738b36a28a25624b2371ab167149135069058034012,0x78959a46845738b36a28a26724b2351ab156149137069058034012,0x67859a47945838b36a28a25624b2371ab169157134089046035012,0x78959a46745838b36a28a25624b2371ab169157134068049035012,0x89a57856a47936834b28b26724523a1ab159146137069048035012,0x69a58a57947836834b28b26724523a1ab156149137089046035012,0x78968a59a45836734b28b25724623a1ab169147135056049038012,0x68a59a57848936734b28b25624723a1ab179146135069045038012,0x89a57956847836a34b28b25a2462371ab167149135069045038012,0x89a67857945836a34b28b25a2462371ab169147135056049038012,0x69a58956747838a34b28b25a2462371ab179145136068049035012,0x78969a56745838a34b28b25a2462371ab159147136068049035012,0x67959a56847838a34b28b26a2452371ab157149136089046035012,0x78959a56846738a34b28b26a2452371ab157149136069048035012,0x67859a46945838a35734b28b26a2471ab179136125089056023014,0x67859a48945638a35734b28b26a2471ab179136125069058023014,0x67859a46945838a35734b28b26a2471ab179156123089036025014]
theorem sub18_52 : reps18_52 ⊆ reps18_52 := fun _ h => h
private def u18_52_0x0 := Classify.Keys.row 7 0x1ab28b34b26a38a59a023
private def u18_52_0x1 := Classify.Keys.row 7 0x1ab28b34b26a38a59a123
private def u18_52_0x2 := Classify.Keys.row 7 0x1ab28b34b26a38a59a235
private def u18_52_0x3 := Classify.Keys.row 7 0x1ab28b34b26a38a59a237
private def u18_52_1x0 := Classify.Keys.row 7 0x1ab28b34b26a35a89a023
private def u18_52_1x1 := Classify.Keys.row 7 0x1ab28b34b26a35a89a123
private def u18_52_1x2 := Classify.Keys.row 7 0x1ab28b34b26a35a89a237
private def u18_52_2x0 := Classify.Keys.row 7 0x1ab28b34b23a59a68a038
private def u18_52_2x1 := Classify.Keys.row 7 0x1ab28b34b23a59a68a358
private def u18_52_2x2 := Classify.Keys.row 7 0x1ab28b34b23a59a68a378
private def u18_52_3x0 := Classify.Keys.row 7 0x1ab28b34b23a56a89a012
private def u18_52_3x1 := Classify.Keys.row 7 0x1ab28b34b23a56a89a024
private def u18_52_3x2 := Classify.Keys.row 7 0x1ab28b34b23a56a89a025
private def u18_52_3x3 := Classify.Keys.row 7 0x1ab28b34b23a56a89a026
private def u18_52_4x0 := Classify.Keys.row 7 0x1ab23b48b28a36a59a038
private def u18_52_4x1 := Classify.Keys.row 7 0x1ab23b48b28a36a59a358
private def u18_52_4x2 := Classify.Keys.row 7 0x1ab23b48b28a36a59a378
private def u18_52_5x0 := Classify.Keys.row 7 0x1ab23b48b26a35a89a028
private def u18_52_5x1 := Classify.Keys.row 7 0x1ab23b48b26a35a89a258
private def u18_52_5x2 := Classify.Keys.row 7 0x1ab23b48b26a35a89a278
private def u18_52_6x0 := Classify.Keys.row 7 0x14b2ab38b19a36a58a013
private def u18_52_6x1 := Classify.Keys.row 7 0x14b2ab38b19a36a58a123
private def u18_52_6x2 := Classify.Keys.row 7 0x14b2ab38b19a36a58a135
private def u18_52_6x3 := Classify.Keys.row 7 0x14b2ab38b19a36a58a137
private def u18_52_7x0 := Classify.Keys.row 7 0x14b2ab38b16a35a89a013
private def u18_52_7x1 := Classify.Keys.row 7 0x14b2ab38b16a35a89a123
private def u18_52_7x2 := Classify.Keys.row 7 0x14b2ab38b16a35a89a137
private def u18_52_8x0 := Classify.Keys.row 7 0x14b2ab38b13a59a68a019
private def u18_52_8x1 := Classify.Keys.row 7 0x14b2ab38b13a59a68a169
private def u18_52_8x2 := Classify.Keys.row 7 0x14b2ab38b13a59a68a179
private def u18_52_9x0 := Classify.Keys.row 7 0x14b2ab38b13a56a89a019
private def u18_52_9x1 := Classify.Keys.row 7 0x14b2ab38b13a56a89a159
private def u18_52_9x2 := Classify.Keys.row 7 0x14b2ab38b13a56a89a169
private def u18_52_9x3 := Classify.Keys.row 7 0x14b2ab38b13a56a89a179
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_52_0x0 : Remainder graph18_52.1 u18_52_0x0 18 reps18_52 :=
    close reps18_52 [x11,x22,x23,x12,x31,x32,x7,x8,x0,x3,x4,x60,x41,x47,x52,x18,x42,x53,x13,x38,x39] [946004484582299169219048101756937, 946004484582299169219048101756935, 946143206401731800346362324041830, 946143206401731800346362324041831, 946151871999683390547705184125043, 946151871999683390547705184125042, 946143206401731800346362324041827, 946143206401731800346362324041828, 946143133883891497779115376099438, 946143133883891497779115376099439, 946143206419440674657123556507760, 946143206419440674657123556507761] sub18_52 (by decide +kernel)
  private theorem end18_52_0x1 : Remainder graph18_52.1 u18_52_0x1 18 reps18_52 :=
    close reps18_52 [x1,x22,x23,x2,x31,x32,x18,x0,x13,x14,x15,x60,x7,x41,x47,x52,x42] [946143206419440674657123556507764, 946004484582299169219048101756936, 946013150162541885109629729374216, 946151871999683390547705184125044] sub18_52 (by decide +kernel)
  private theorem end18_52_0x2 : Remainder graph18_52.1 u18_52_0x2 18 reps18_52 :=
    close reps18_52 [x1,x11,x22,x2,x12,x32,x47,x4,x14,x38,x45,x60,x7,x41,x52,x8,x18,x42,x53] [946143206401731800346362324041826, 946143206401731800346362324041829, 946151871981974516236943951659109, 946151871981974516236943951659106] sub18_52 (by decide +kernel)
  private theorem end18_52_0x3 : Remainder graph18_52.1 u18_52_0x3 18 reps18_52 :=
    close reps18_52 [x1,x11,x22,x2,x12,x31,x56,x57,x16,x40,x46,x60,x7,x41,x47,x8,x18,x42,x3,x13,x38] [946151871999683390547705184125040, 946151871999683390547705184125041, 946151799464134213669697003716718, 946151799464134213669697003716719, 946151871981974516236943951659107, 946151871981974516236943951659108, 946143206419440674657123556507763, 946143206419440674657123556507762, 946151871981974516236943951659110, 946151871981974516236943951659111, 946013150162541885109629729374217, 946013150162541885109629729374215] sub18_52 (by decide +kernel)
  theorem end18_52_0 : Remainder graph18_52.1 s18_52_0 18 reps18_52 := by
    apply split_at [x21]
    have h : ends graph18_52.1 s18_52_0 [x21] = [u18_52_0x0,u18_52_0x1,u18_52_0x2,u18_52_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_0x0,List.forall_mem_cons.mpr ⟨end18_52_0x1,List.forall_mem_cons.mpr ⟨end18_52_0x2,List.forall_mem_cons.mpr ⟨end18_52_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_52_1x0 : Remainder graph18_52.1 u18_52_1x0 18 reps18_52 :=
    close reps18_52 [x34,x11,x22,x23,x12,x7,x8,x0,x3,x4,x41,x47,x18,x42,x48,x53,x13,x14,x38,x39,x45] [946143206401731800346362324041824, 946143206401731800346362324041825, 946143206401731800346362324041822, 946143206401731800346362324041823, 946004557117848346097056282165262, 946004557117848346097056282165261, 946004484582299169219048101756938, 946004557117848346097056282165260, 946143133883891497779115376099436, 946143133883891497779115376099437] sub18_52 (by decide +kernel)
  private theorem end18_52_1x1 : Remainder graph18_52.1 u18_52_1x1 18 reps18_52 :=
    close reps18_52 [x1,x22,x23,x34,x2,x32,x18,x0,x13,x14,x15,x7,x41,x47,x52,x8,x42,x48,x53] [946013222698091061987637909782543, 946013150162541885109629729374219, 946004557117848346097056282165265, 946004557117848346097056282165264, 946013222698091061987637909782544, 946013222698091061987637909782545, 946004484582299169219048101756939, 946004557117848346097056282165263] sub18_52 (by decide +kernel)
  private theorem end18_52_1x2 : Remainder graph18_52.1 u18_52_1x2 18 reps18_52 :=
    close reps18_52 [x34,x1,x11,x22,x2,x12,x56,x57,x16,x40,x46,x7,x41,x47,x8,x18,x42,x48,x3,x4,x13,x14,x38] [946151799464134213669697003716716, 946151799464134213669697003716717, 946013150162541885109629729374218, 946013222698091061987637909782540, 946013222698091061987637909782542, 946013222698091061987637909782541, 946151871981974516236943951659102, 946151871981974516236943951659103, 946151871981974516236943951659104, 946151871981974516236943951659105] sub18_52 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_52_1 : Remainder graph18_52.1 s18_52_1 18 reps18_52 := by
    apply split_at [x21]
    have h : ends graph18_52.1 s18_52_1 [x21] = [u18_52_1x0,u18_52_1x1,u18_52_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_1x0,List.forall_mem_cons.mpr ⟨end18_52_1x1,List.forall_mem_cons.mpr ⟨end18_52_1x2,(by simp)⟩⟩⟩
  private theorem end18_52_2x0 : Remainder graph18_52.1 u18_52_2x0 18 reps18_52 :=
    close reps18_52 [x60,x12,x31,x32,x41,x47,x1,x8,x0,x3,x4,x11,x22,x23,x24,x18,x42,x53,x13,x38,x39] [946151871999683390547705184125035, 946013222698091061987637909782532, 946143206401731800346362324041820, 946143206401731800346362324041819, 946151871999683390547705184125034, 946013222698091061987637909782529, 946013222698091061987637909782528, 946013222698091061987637909782531, 946013222698091061987637909782530, 946143206401731800346362324041821] sub18_52 (by decide +kernel)
  private theorem end18_52_2x1 : Remainder graph18_52.1 u18_52_2x1 18 reps18_52 :=
    close reps18_52 [x2,x12,x32,x60,x7,x41,x23,x1,x11,x22,x24,x4,x14,x38,x45,x8,x18,x42,x53] [946151799446425339358935771250776, 946151799446425339358935771250777, 946151871981974516236943951659098, 946143133883891497779115376099433, 946151799464134213669697003716713, 946143206401731800346362324041818, 946143133866182623468354143633497, 946143133866182623468354143633496] sub18_52 (by decide +kernel)
  private theorem end18_52_2x2 : Remainder graph18_52.1 u18_52_2x2 18 reps18_52 :=
    close reps18_52 [x60,x2,x12,x31,x7,x41,x25,x1,x11,x22,x23,x57,x16,x40,x46,x8,x18,x42,x0,x3,x13,x38] [946004557117848346097056282165250, 946151871981974516236943951659101, 946004557117848346097056282165251, 946004557117848346097056282165248, 946143206419440674657123556507754, 946004557117848346097056282165249, 946151871981974516236943951659100, 946151871981974516236943951659099, 946143206419440674657123556507755, 946004557117848346097056282165252] sub18_52 (by decide +kernel)
  theorem end18_52_2 : Remainder graph18_52.1 s18_52_2 18 reps18_52 := by
    apply split_at [x34]
    have h : ends graph18_52.1 s18_52_2 [x34] = [u18_52_2x0,u18_52_2x1,u18_52_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_2x0,List.forall_mem_cons.mpr ⟨end18_52_2x1,List.forall_mem_cons.mpr ⟨end18_52_2x2,(by simp)⟩⟩⟩
  private theorem end18_52_3x0 : Remainder graph18_52.1 u18_52_3x0 18 reps18_52 :=
    close reps18_52 [x23,x22,x24,x2,x7,x8,x3,x4,x12,x18,x13,x14,x15,x34,x31,x32,x41,x47,x52,x42,x48,x53] [946151871999683390547705184125032, 946004484582299169219048101756933, 946004557117848346097056282165253, 946151799464134213669697003716712] sub18_52 (by decide +kernel)
  private theorem end18_52_3x1 : Remainder graph18_52.1 u18_52_3x1 18 reps18_52 :=
    close reps18_52 [x23,x11,x24,x2,x7,x8,x0,x4,x34,x12,x31,x32,x41,x42,x13,x38,x18,x48,x53] [946151871981974516236943951659095, 946004484582299169219048101756934, 946151799446425339358935771250775, 946004557117848346097056282165254] sub18_52 (by decide +kernel)
  private theorem end18_52_3x2 : Remainder graph18_52.1 u18_52_3x2 18 reps18_52 :=
    close reps18_52 [x11,x22,x24,x2,x7,x8,x0,x3,x31,x34,x12,x32,x47,x48,x14,x38,x41,x52,x18,x42] [946143133866182623468354143633495, 946013222698091061987637909782534, 946143133883891497779115376099432, 946013222698091061987637909782533] sub18_52 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_52_3x3 : Remainder graph18_52.1 u18_52_3x3 18 reps18_52 :=
    close reps18_52 [x11,x22,x23,x2,x7,x8,x0,x3,x32,x34,x12,x31,x52,x53,x15,x39,x41,x47,x18,x42] [946143206401731800346362324041815, 946013150162541885109629729374214, 946143206419440674657123556507752, 946013150162541885109629729374213] sub18_52 (by decide +kernel)
  theorem end18_52_3 : Remainder graph18_52.1 s18_52_3 18 reps18_52 := by
    apply split_at [x1]
    have h : ends graph18_52.1 s18_52_3 [x1] = [u18_52_3x0,u18_52_3x1,u18_52_3x2,u18_52_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_3x0,List.forall_mem_cons.mpr ⟨end18_52_3x1,List.forall_mem_cons.mpr ⟨end18_52_3x2,List.forall_mem_cons.mpr ⟨end18_52_3x3,(by simp)⟩⟩⟩⟩
  private theorem end18_52_4x0 : Remainder graph18_52.1 u18_52_4x0 18 reps18_52 :=
    close reps18_52 [x60,x12,x30,x31,x47,x1,x8,x0,x3,x4,x11,x22,x23,x24,x18,x42,x13,x14,x15,x38,x39] [946151871999683390547705184125012, 946013222698091061987637909782568, 946013222698091061987637909782569, 946013222698091061987637909782570, 946013150162541885109629729374244, 946143206419440674657123556507734, 946151871999683390547705184125011, 946013150162541885109629729374243, 946013222698091061987637909782567, 946143206401731800346362324041810] sub18_52 (by decide +kernel)
  private theorem end18_52_4x1 : Remainder graph18_52.1 u18_52_4x1 18 reps18_52 :=
    close reps18_52 [x2,x12,x30,x60,x7,x52,x23,x1,x11,x22,x24,x4,x14,x38,x45,x8,x18,x42] [946151799446425339358935771250765, 946151799446425339358935771250766, 946151871981974516236943951659089, 946143206419440674657123556507733, 946151871999683390547705184125013, 946143206401731800346362324041809, 946143133866182623468354143633486, 946143133866182623468354143633485] sub18_52 (by decide +kernel)
  private theorem end18_52_4x2 : Remainder graph18_52.1 u18_52_4x2 18 reps18_52 :=
    close reps18_52 [x60,x2,x12,x30,x7,x47,x25,x1,x11,x22,x23,x57,x16,x40,x46,x8,x18,x42,x0,x3,x13,x14,x38] [946004557117848346097056282165287, 946151871981974516236943951659090, 946143206419440674657123556507731, 946004484582299169219048101756963, 946151871999683390547705184125014, 946004484582299169219048101756964, 946004557117848346097056282165289, 946004557117848346097056282165290, 946143206419440674657123556507732, 946004557117848346097056282165288] sub18_52 (by decide +kernel)
  theorem end18_52_4 : Remainder graph18_52.1 s18_52_4 18 reps18_52 := by
    apply split_at [x34]
    have h : ends graph18_52.1 s18_52_4 [x34] = [u18_52_4x0,u18_52_4x1,u18_52_4x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_4x0,List.forall_mem_cons.mpr ⟨end18_52_4x1,List.forall_mem_cons.mpr ⟨end18_52_4x2,(by simp)⟩⟩⟩
  private theorem end18_52_5x0 : Remainder graph18_52.1 u18_52_5x0 18 reps18_52 :=
    close reps18_52 [x34,x11,x22,x23,x47,x2,x8,x0,x3,x4,x12,x30,x18,x42,x48,x53,x13,x14,x15,x38,x39] [946013150180250759420390961840165, 946143206401731800346362324041804, 946143206419440674657123556507727, 946143206419440674657123556507728, 946004557117848346097056282165286, 946013222715799936298399142248492, 946004484582299169219048101756971, 946004484582299169219048101756972, 946013222715799936298399142248491, 946013150180250759420390961840166] sub18_52 (by decide +kernel)
  private theorem end18_52_5x1 : Remainder graph18_52.1 u18_52_5x1 18 reps18_52 :=
    close reps18_52 [x1,x11,x22,x34,x7,x52,x2,x12,x30,x32,x48,x4,x14,x38,x45,x8,x18,x42,x53] [946143133866182623468354143633488, 946143133866182623468354143633487, 946004557117848346097056282165285, 946151799464134213669697003716684, 946143133883891497779115376099404, 946013222698091061987637909782565, 946151799446425339358935771250767, 946151799446425339358935771250768] sub18_52 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_52_5x2 : Remainder graph18_52.1 u18_52_5x2 18 reps18_52 :=
    close reps18_52 [x34,x1,x11,x22,x7,x47,x33,x2,x12,x30,x57,x16,x40,x46,x8,x18,x42,x0,x3,x13,x14,x38] [946004557135557220407817514631211, 946004484600008043529809334222886, 946013150162541885109629729374251, 946013150162541885109629729374252, 946013222698091061987637909782566, 946004557135557220407817514631212, 946151871999683390547705184125007, 946151871999683390547705184125008, 946004484600008043529809334222885, 946151871981974516236943951659084] sub18_52 (by decide +kernel)
  theorem end18_52_5 : Remainder graph18_52.1 s18_52_5 18 reps18_52 := by
    apply split_at [x26]
    have h : ends graph18_52.1 s18_52_5 [x26] = [u18_52_5x0,u18_52_5x1,u18_52_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_5x0,List.forall_mem_cons.mpr ⟨end18_52_5x1,List.forall_mem_cons.mpr ⟨end18_52_5x2,(by simp)⟩⟩⟩
  private theorem end18_52_6x0 : Remainder graph18_52.1 u18_52_6x0 18 reps18_52 :=
    close reps18_52 [x11,x14,x15,x21,x30,x31,x7,x8,x1,x3,x4,x60,x26,x41,x52,x42,x48,x53,x22,x38,x39] [946151799446425339358935771250738, 946151799446425339358935771250737, 946151871981974516236943951659061, 946151871981974516236943951659060, 946151799446425339358935771250736, 946151799446425339358935771250735, 946151871981974516236943951659063, 946151871981974516236943951659062, 946143206419440674657123556507723, 946151871981974516236943951659064, 946143133883891497779115376099399, 946143133883891497779115376099400] sub18_52 (by decide +kernel)
  private theorem end18_52_6x1 : Remainder graph18_52.1 u18_52_6x1 18 reps18_52 :=
    close reps18_52 [x0,x14,x15,x2,x30,x31,x26,x1,x22,x23,x24,x60,x7,x41,x52,x8,x42,x48,x53] [946013222715799936298399142248466, 946004557135557220407817514631187, 946013222715799936298399142248467, 946004557135557220407817514631186] sub18_52 (by decide +kernel)
  private theorem end18_52_6x2 : Remainder graph18_52.1 u18_52_6x2 18 reps18_52 :=
    close reps18_52 [x0,x11,x15,x2,x21,x30,x48,x4,x23,x38,x45,x60,x7,x26,x41,x52,x42] [946151799464134213669697003716678, 946151871999683390547705184125002, 946143206419440674657123556507722, 946143133883891497779115376099398] sub18_52 (by decide +kernel)
  private theorem end18_52_6x3 : Remainder graph18_52.1 u18_52_6x3 18 reps18_52 :=
    close reps18_52 [x0,x11,x14,x2,x21,x30,x56,x57,x25,x40,x46,x60,x7,x26,x41,x8,x42,x48,x3,x22,x38] [946151799464134213669697003716679, 946151799464134213669697003716680, 946151871999683390547705184125003, 946143206401731800346362324041784, 946143206401731800346362324041783, 946143206401731800346362324041782, 946143133866182623468354143633456, 946143133866182623468354143633455, 946143206401731800346362324041781, 946143206401731800346362324041780, 946143133866182623468354143633458, 946143133866182623468354143633457] sub18_52 (by decide +kernel)
  theorem end18_52_6 : Remainder graph18_52.1 s18_52_6 18 reps18_52 := by
    apply split_at [x12]
    have h : ends graph18_52.1 s18_52_6 [x12] = [u18_52_6x0,u18_52_6x1,u18_52_6x2,u18_52_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_6x0,List.forall_mem_cons.mpr ⟨end18_52_6x1,List.forall_mem_cons.mpr ⟨end18_52_6x2,List.forall_mem_cons.mpr ⟨end18_52_6x3,(by simp)⟩⟩⟩⟩
  private theorem end18_52_7x0 : Remainder graph18_52.1 u18_52_7x0 18 reps18_52 :=
    close reps18_52 [x18,x11,x21,x30,x32,x7,x8,x1,x3,x4,x26,x41,x47,x52,x42,x48,x53,x22,x23,x38,x45] [946143133883891497779115376099401, 946151871981974516236943951659054, 946143206419440674657123556507716, 946143206419440674657123556507717, 946004484600008043529809334222880, 946004484600008043529809334222879, 946004484600008043529809334222878, 946004557135557220407817514631195, 946151799446425339358935771250739, 946151871981974516236943951659053] sub18_52 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_52_7x1 : Remainder graph18_52.1 u18_52_7x1 18 reps18_52 :=
    close reps18_52 [x0,x18,x14,x2,x30,x32,x26,x1,x22,x23,x24,x7,x41,x47,x52,x8,x42,x48,x53] [946013222715799936298399142248474, 946013222715799936298399142248473, 946013150180250759420390961840156, 946013150180250759420390961840157, 946004484600008043529809334222877, 946004484600008043529809334222876, 946004557135557220407817514631193, 946004557135557220407817514631194] sub18_52 (by decide +kernel)
  private theorem end18_52_7x2 : Remainder graph18_52.1 u18_52_7x2 18 reps18_52 :=
    close reps18_52 [x18,x0,x11,x2,x21,x30,x56,x57,x25,x40,x46,x7,x26,x41,x47,x8,x42,x48,x3,x4,x22,x23,x38] [946143133866182623468354143633459, 946143206401731800346362324041773, 946013150180250759420390961840158, 946013222715799936298399142248475, 946013150180250759420390961840160, 946013150180250759420390961840159, 946151871999683390547705184124996, 946151871999683390547705184124997, 946151799464134213669697003716681, 946143206401731800346362324041774] sub18_52 (by decide +kernel)
  theorem end18_52_7 : Remainder graph18_52.1 s18_52_7 18 reps18_52 := by
    apply split_at [x12]
    have h : ends graph18_52.1 s18_52_7 [x12] = [u18_52_7x0,u18_52_7x1,u18_52_7x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_7x0,List.forall_mem_cons.mpr ⟨end18_52_7x1,List.forall_mem_cons.mpr ⟨end18_52_7x2,(by simp)⟩⟩⟩
  private theorem end18_52_8x0 : Remainder graph18_52.1 u18_52_8x0 18 reps18_52 :=
    close reps18_52 [x60,x11,x14,x15,x42,x53,x2,x7,x1,x3,x4,x21,x30,x31,x32,x26,x41,x47,x22,x38] [946004557135557220407817514631189, 946004557135557220407817514631188, 946143206419440674657123556507715, 946143206419440674657123556507714, 946013222715799936298399142248471, 946143133883891497779115376099391, 946013222715799936298399142248472, 946013222715799936298399142248470, 946143133883891497779115376099390, 946143133883891497779115376099389] sub18_52 (by decide +kernel)
  private theorem end18_52_8x1 : Remainder graph18_52.1 u18_52_8x1 18 reps18_52 :=
    close reps18_52 [x0,x11,x14,x60,x8,x42,x32,x2,x21,x30,x31,x5,x24,x39,x45,x7,x26,x41,x47] [946151871999683390547705184124992, 946151871999683390547705184124993, 946151799464134213669697003716667, 946151799464134213669697003716668, 946143133883891497779115376099388, 946143133883891497779115376099387, 946143206419440674657123556507713, 946143206419440674657123556507712] sub18_52 (by decide +kernel)
  private theorem end18_52_8x2 : Remainder graph18_52.1 u18_52_8x2 18 reps18_52 :=
    close reps18_52 [x60,x0,x11,x14,x8,x42,x33,x2,x21,x30,x31,x56,x25,x40,x46,x7,x26,x41,x1,x3,x22,x38] [946151799464134213669697003716670, 946151799464134213669697003716669, 946004557135557220407817514631192, 946004557135557220407817514631190, 946151799464134213669697003716671, 946004557135557220407817514631191, 946151871999683390547705184124995, 946151871999683390547705184124994, 946013222715799936298399142248469, 946013222715799936298399142248468] sub18_52 (by decide +kernel)
  theorem end18_52_8 : Remainder graph18_52.1 s18_52_8 18 reps18_52 := by
    apply split_at [x18]
    have h : ends graph18_52.1 s18_52_8 [x18] = [u18_52_8x0,u18_52_8x1,u18_52_8x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_8x0,List.forall_mem_cons.mpr ⟨end18_52_8x1,List.forall_mem_cons.mpr ⟨end18_52_8x2,(by simp)⟩⟩⟩
  private theorem end18_52_9x0 : Remainder graph18_52.1 u18_52_9x0 18 reps18_52 :=
    close reps18_52 [x14,x11,x15,x42,x48,x53,x2,x7,x1,x3,x4,x21,x30,x31,x32,x26,x41] [946004484600008043529809334222881, 946004484600008043529809334222882, 946004557135557220407817514631202, 946004557135557220407817514631201] sub18_52 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_52_9x1 : Remainder graph18_52.1 u18_52_9x1 18 reps18_52 :=
    close reps18_52 [x0,x11,x15,x8,x42,x53,x31,x2,x21,x30,x32,x47,x4,x23,x38,x7,x26,x41] [946151871999683390547705184124986, 946151871999683390547705184124985, 946143206419440674657123556507705, 946143206419440674657123556507706] sub18_52 (by decide +kernel)
  private theorem end18_52_9x2 : Remainder graph18_52.1 u18_52_9x2 18 reps18_52 :=
    close reps18_52 [x0,x11,x14,x8,x42,x48,x32,x2,x21,x30,x31,x52,x5,x24,x39,x7,x26,x41] [946151799464134213669697003716666, 946151799464134213669697003716665, 946143133883891497779115376099385, 946143133883891497779115376099386] sub18_52 (by decide +kernel)
  private theorem end18_52_9x3 : Remainder graph18_52.1 u18_52_9x3 18 reps18_52 :=
    close reps18_52 [x14,x0,x11,x8,x42,x48,x33,x2,x21,x30,x31,x56,x25,x40,x7,x26,x41] [946013222715799936298399142248482, 946013222715799936298399142248481, 946013150180250759420390961840161, 946013150180250759420390961840162] sub18_52 (by decide +kernel)
  theorem end18_52_9 : Remainder graph18_52.1 s18_52_9 18 reps18_52 := by
    apply split_at [x18]
    have h : ends graph18_52.1 s18_52_9 [x18] = [u18_52_9x0,u18_52_9x1,u18_52_9x2,u18_52_9x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_52_9x0,List.forall_mem_cons.mpr ⟨end18_52_9x1,List.forall_mem_cons.mpr ⟨end18_52_9x2,List.forall_mem_cons.mpr ⟨end18_52_9x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_52_0 : Remainder graph18_52.1 s18_52_10 18 reps18_52 := by
    apply branch18_52_0
    unfold kids18_52_0
    exact List.forall_mem_cons.mpr ⟨end18_52_0,List.forall_mem_cons.mpr ⟨end18_52_1,List.forall_mem_cons.mpr ⟨end18_52_2,List.forall_mem_cons.mpr ⟨end18_52_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_52_1 : Remainder graph18_52.1 s18_52_11 18 reps18_52 := by
    apply branch18_52_1
    unfold kids18_52_1
    exact List.forall_mem_cons.mpr ⟨end18_52_4,List.forall_mem_cons.mpr ⟨end18_52_5,(by simp)⟩⟩
  private theorem joined18_52_2 : Remainder graph18_52.1 s18_52_12 18 reps18_52 := by
    apply branch18_52_2
    unfold kids18_52_2
    exact List.forall_mem_cons.mpr ⟨end18_52_6,List.forall_mem_cons.mpr ⟨end18_52_7,List.forall_mem_cons.mpr ⟨end18_52_8,List.forall_mem_cons.mpr ⟨end18_52_9,(by simp)⟩⟩⟩⟩
  private theorem joined18_52_3 : Remainder graph18_52.1 s18_52_13 18 reps18_52 := by
    apply branch18_52_3
    unfold kids18_52_3
    exact List.forall_mem_cons.mpr ⟨joined18_52_0,List.forall_mem_cons.mpr ⟨joined18_52_1,List.forall_mem_cons.mpr ⟨joined18_52_2,(by simp)⟩⟩⟩
end
theorem checked18_52 : Pack.Checked graph18_52.1 18 reps18_52 :=
  Orchard.Stage.finish joined18_52_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_52LLL : passes 18 (((reps18_52.take 58).take 29).take 14) = true := by decide +kernel
  private theorem good18_52LLR : passes 18 (((reps18_52.take 58).take 29).drop 14) = true := by decide +kernel
  private theorem good18_52LL : passes 18 ((reps18_52.take 58).take 29) = true := divide 14 good18_52LLL good18_52LLR
  private theorem good18_52LRL : passes 18 (((reps18_52.take 58).drop 29).take 14) = true := by decide +kernel
  private theorem good18_52LRR : passes 18 (((reps18_52.take 58).drop 29).drop 14) = true := by decide +kernel
  private theorem good18_52LR : passes 18 ((reps18_52.take 58).drop 29) = true := divide 14 good18_52LRL good18_52LRR
  private theorem good18_52L : passes 18 (reps18_52.take 58) = true := divide 29 good18_52LL good18_52LR
  private theorem good18_52RLL : passes 18 (((reps18_52.drop 58).take 29).take 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_52RLR : passes 18 (((reps18_52.drop 58).take 29).drop 14) = true := by decide +kernel
  private theorem good18_52RL : passes 18 ((reps18_52.drop 58).take 29) = true := divide 14 good18_52RLL good18_52RLR
  private theorem good18_52RRL : passes 18 (((reps18_52.drop 58).drop 29).take 15) = true := by decide +kernel
  private theorem good18_52RRR : passes 18 (((reps18_52.drop 58).drop 29).drop 15) = true := by decide +kernel
  private theorem good18_52RR : passes 18 ((reps18_52.drop 58).drop 29) = true := divide 15 good18_52RRL good18_52RRR
  private theorem good18_52R : passes 18 (reps18_52.drop 58) = true := divide 29 good18_52RL good18_52RR
  private theorem good18_52 : passes 18 reps18_52 = true := divide 58 good18_52L good18_52R
end
theorem valid18_52 : ∀ k ∈ reps18_52, Packing (Keys.row 18 k) := sound good18_52
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_52 : List Nat := []
def set18_52_0 : List Pair := (Classify.Pack.Term.reps18_52.drop 0).zip [.s 0x50002012101080020040402040000050000100006016400000608023a000e0118,.s 0x20001002004080108020003200000000c00000100001a0000050a0058042c0606,.s 0x300030010000205090110020603240020002400040024016e002005020012043a038d,.s 0x300000100000201090002010602040020002000200020011000200008023a001e05cd,.s 0x5000300000001010200020022011000022100002201140018212001000008001a0095,.s 0x200000200010001010108012c0000000000000116010800000012001a003a0318,.s 0x10000010002000108020801080000000000000134020000000012001a003a0018,.a 0xb1324a123536072250686157479185f59400148914890 0x1000c0000 1 [0xe580312804e920424801da38061180098a001c40008348,0x2c2000169a,0x18000018ab]]
def set18_52_8 : List Pair := (Classify.Pack.Term.reps18_52.drop 8).zip [.s 0x30000000101000000000300020102000301800000001b002121210000011801180405,.s 0x5000300040004010000060064002100030601000100082121092803000001001c022b,.s 0x300010008010a02020304000000020004000401520000000200400126035a,.s 0x2020041000a0500004003020000000a05080220000400000100000a0310224a,.s 0x200010140050a010a020203420000010c05140106005200000002003a04382610,.s 0x30000030001000400010122000201240080030c00440106017e00800206000801660797,.s 0x50003000000000004004200220100000200080048002000082120010002020040029b,.s 0x30102020100080000000b02240002000201d80040060401120020051a0028013e01c3]
def set18_52_16 : List Pair := (Classify.Pack.Term.reps18_52.drop 16).zip [.s 0x3010202010000024100030120000a000201d802420016000e0020035400280110048d,.s 0x3010000080104030000080208000a000203c0004401100642002000120422033e0289,.s 0x200004000000022109000800000104012000000104020601640000201a0060002e0a0c,.s 0x12001100030001002b00040306014800060a0c0102031e000208000200014606c1,.s 0x1000100820010040001000504040400020008000a011c0014008000180458110442db,.s 0x2000200020103000300060106006201020022000201000100000a004800bc050f,.s 0x2000400000000309110200000003020028100409040222000c00000008014a00000c14,.s 0x500010002000a0023000203020122000603040004007601020002010200bc0bd1]
def set18_52_24 : List Pair := (Classify.Pack.Term.reps18_52.drop 24).zip [.s 0x100050082010005110304001d050503050008001102210081007d00000261000e0504,.s 0x861100014100020509110003020102090804080004100400a000480008030e431e,.a 0xb132aa193590645805235617271436f62400123412340 0xa0060000 7 [0xdc0000168a,0x9430180805010003789],.s 0x1010003000000010302000008018601000008001001300118002000200058000a06d5,.a 0xb132aa193690456806236712472534f45100123512350 0x80060000 7 [0x4060142000248b,0x50c01040241000358a,0x28204800002789],.s 0x200800200090300010103090401201046011000000002010a00a200100018015645da,.s 0x200040000000400910040000000300010208040c00021600240000000a014a052c0508,.a 0xb132aa1936908478263771625f6041451230123512350 0x80000129 11 [0x282000148b,0xc280710028604c20004569,0x182000158a]]
def set18_52_32 : List Pair := (Classify.Pack.Term.reps18_52.drop 32).zip [.a 0xb132aa193690845826377142560415f42300123512350 0x160020000 448 [0x1b44000983001ac201594100c280000548b,0x364200aa41000258a,0x20e8100c7800002679],.s 0x200000000000200000101000000040132010a000001020108000000120010002e021c,.s 0x100050004000400080100003d000103010200000002310201005d0210021005d000bb,.s 0x60000000100000104000b030a0022020021200000011a000221000000000a011c0681,.s 0x500030200010100020108022c000a0110210001040022002221280026030a01280919,.s 0x300030149002b00000503040e006200040020055200020020012e040a0132043020d9,.s 0x300010100020000020109010a012202060020004801320020011802120028015e088b,.a 0xb1423a132690617120566837478235f24500345834580 0xe0020000 2 [0x94502c840344301e8200f410005489,0x94200881000259a,0xdc1007c000028ab]]
def set18_52_40 : List Pair := (Classify.Pack.Term.reps18_52.drop 40).zip [.s 0x200090046010402000500000002340000000801080000000c0014051002080609,.s 0x5000001010001000a00120200000200022002000c0020012021200022020200b401cf,.s 0x2000301020002020201020006017c0000000801340000010000260002006a0b12,.a 0xb1423a192620145137567469590648f68300345834580 0x2002579b 1 [0x2080c00002278],.s 0x3010801030010000900000004050011460020004002000020001e001a0320012603d7,.s 0x4000102000002000300600002010600600112000003000002014c030a0070012a0696,.s 0x500030009004a031101e0020a0508058a0080052c042c0182000e0202008a0122035f,.s 0x100000100000300030002000200000008000201000002013a00080008000204d6]
def set18_52_48 : List Pair := (Classify.Pack.Term.reps18_52.drop 48).zip [.s 0x8000300000151000000010000054001040100010200040000007c0040040a000e234a,.s 0x8101000000021312030601110a001000800814000204020022417600040122001c104f,.s 0x1000b01090001030001030008010200c20110010404320080015a0052051a013824da,.s 0x200130901030301810316008005340104080c000403a2001c01060112013c10da,.s 0x300000002000300020002000200260004000200020002002c00020100012400dd,.s 0x4000100030006000600600006020201200306000200000300017a004403080b0c0043,.a 0xb1428a1926908478346760413f4520715230123512350 0x40040468 1 [0x14000013ab,0x618142000258a],.s 0x12010200030303018003160984017200020006000403a200660906010a0126149c]
def set18_52_56 : List Pair := (Classify.Pack.Term.reps18_52.drop 56).zip [.s 0x2000a0308004003030203001200c80418000a05040002008201120000003a010a2046,.s 0x10010000000100000060401100008050400040000000000020302003e051c,.s 0x10000000060000003000000a040024020a09000108000000000202030200380615,.s 0x10008018b004109000102090001000506001801140014002200a40150081810184706,.s 0x80003008000030903011109020166130a00080104010c0020018803141012117445cf,.a 0xb142aa135890817826477253660415f42300123512350 0x20020127 1 [0x820001459,0xc0000169a],.s 0x100020201010005000303200002010000100012020e00240002016400640130024802d2,.s 0x21024011040001000110040304000102010010100500030420086a0024021003dc135e]
def set18_52_64 : List Pair := (Classify.Pack.Term.reps18_52.drop 64).zip [.s 0x100010009002000000003000000000100000c002c05060000000c0408015200060303,.a 0xb142aa135990816827457153660425f42300123512350 0x20040000 2 [0x81000138b,0xc00001479],.s 0x70100000000120002023000060606005a000202020030010009480258040a00820102,.s 0x3000500000023000000230000000601120052060000360000050c04000100000a0107,.s 0x10001020000010300000401020142001200080004010201160002001a00ae08d1,.s 0x80060000a05820302050200060040050c00080080010404020300032c46cc,.s 0x3000201090009038203000440000c0102000e00020082007004080300010a400e,.s 0x10000100113000203030006040200400002000a00220100012e0412001001bc0117]
def set18_52_72 : List Pair := (Classify.Pack.Term.reps18_52.drop 72).zip [.s 0x8200020000110900821200000601041012000000000022010000000302011c0112,.a 0xb142aa153690416120377824642358f25600356835680 0x60040000 7 [0xc300c2028102000004579,0x82010100c0000389a],.s 0x2000100100100000201030006040600500100001204000100002800000078009c0104,.a 0xb142aa1936908458264760415f4230713250123512350 0x60000468 1 [0x2010200000238b,0x820081000258a,0x8401c302010003679],.s 0x900020002000200030006000204020102000200020402012a0002000000be00ca,.a 0xb1a23a253890817826577243660514f51300123412340 0x20060127 1 [0x3080c10002459,0x80000169a],.s 0x10082010106030001010c0020000000820500000a0110116400060110003c4647,.s 0x200000002030002000203002400260040010200020002010000220008006a019401c7]
def set18_52_80 : List Pair := (Classify.Pack.Term.reps18_52.drop 80).zip [.s 0x1000003020003000a010900040300011401220042014400200002000803620192071b,.s 0x80003005200130001060204060004000200020002010201b006000402017802cf,.s 0x30000000300020006000200080002000200000100019000000002000802c7,.a 0xb1a23a283690614803566712472534f35100124512450 0x20080000 1 [0x80000148b],.s 0x200020000000602030021001600200060030200020300000200000044030c030808dd,.s 0x20002030002030202000e002400400102000200020100002200080042019201d5,.s 0x2210082012007100021060203120006008205000808003a084c0c20013201144451,.s 0x20010000000200004050400000000000006040120000802020002003e031e]
def set18_52_88 : List Pair := (Classify.Pack.Term.reps18_52.drop 88).zip [.s 0x82000101010a030001010c0000002000840902000601101164000a0110003c4587,.a 0xb1a24a235890817826477253660415f41300123512350 0x20040127 1 [0xc1000138b,0xc302040800003459],.s 0x200020100000700060203012e001e03020008000400000046022a01520318032205c0,.s 0x6000000080032000300310602001400020908000206040122001002020102013e01db,.a 0xb1a24a235990617805277354661325f51400123412340 0x60060000 7 [0x820180000238b,0x14302c10002489],.a 0xb1a24a235990816827457153660425f41300123512350 0x20080000 1 [0xc0000168a],.s 0x2000102010100000203030128012a01020012000400060072016e01000078009207c0,.s 0x101000101020001030202030108010a01220002004400160042017a0048015800960719]
def set18_52_96 : List Pair := (Classify.Pack.Term.reps18_52.drop 96).zip [.s 0x2000001020902110011018003240144008001080302040a0470003401560122007e468e,.s 0x11010000010060011106810308240c0180010003400018242a04aa0404009200084594,.s 0x300110241001206a3061605020082001c030004040016000e000801300504445c,.s 0x300000001000203030002006001020100000400060060006201000002018a01d4,.s 0x1030008000300010200000004620100000200060004004801520148040001960109,.s 0x1010100020103001301a00204010401820102030600400042003e005000500096454b,.s 0x2010a0008024300030303040201720002000c00020148050001100042003a003404c3,.s 0x20003000200120083000e003600820002030001000002000c0304000a0162445c]
def set18_52_104 : List Pair := (Classify.Pack.Term.reps18_52.drop 104).zip [.s 0x12000001020804000000000800003c000000000102030000220016030a04200305,.s 0x8300010004010000210a02010000040184090201140004020c00020118017c4696,.s 0x1080200080045000100030002000410160108000200000132020601460414035201dc,.a 0xb1a28a2359906178035772436f3510614250124512450 0x60020000 14 [0x14100c0000234b,0x3800001489,0x100000168a],.s 0x10000110001000302030303000600060042000a00060906006a013a0842010001240401,.s 0x1060001020300050082000a00800230080803000106001a002a000a010c0914444a,.s 0x1100210001000300030002000201020000000208040030011608040010010401d6,.s 0x11000000021003000300030002000200140106000210040536001001020002003e01d6]
def set18_52_112 : List Pair := (Classify.Pack.Term.reps18_52.drop 112).zip [.s 0x10000000006010303210304000201020206004601000044010000420002002a13d6,.a 0xb1a28a2638906148045661374f4520715230123512350 0xa0000486 7 [0x402010040840000334b,0x91406440040c0b020020404c0000659a],.s 0x102050202040401080120002003010040002000410300001820690040003910c80031,.s 0x40d0400016201490001002103000401000100420003002002750448026110480310,.s 0x9000501020508000801240000000001000a20000003000479010a00020060000d0432]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_52_0 : good 18 openCases18_52 set18_52_0 = true := by decide +kernel
  private theorem pass18_52_8 : good 18 openCases18_52 set18_52_8 = true := by decide +kernel
  private theorem pass18_52_16 : good 18 openCases18_52 set18_52_16 = true := by decide +kernel
  private theorem pass18_52_24 : good 18 openCases18_52 set18_52_24 = true := by decide +kernel
  private theorem pass18_52_32 : good 18 openCases18_52 set18_52_32 = true := by decide +kernel
  private theorem pass18_52_40 : good 18 openCases18_52 set18_52_40 = true := by decide +kernel
  private theorem pass18_52_48 : good 18 openCases18_52 set18_52_48 = true := by decide +kernel
  private theorem pass18_52_56 : good 18 openCases18_52 set18_52_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_52_64 : good 18 openCases18_52 set18_52_64 = true := by decide +kernel
  private theorem pass18_52_72 : good 18 openCases18_52 set18_52_72 = true := by decide +kernel
  private theorem pass18_52_80 : good 18 openCases18_52 set18_52_80 = true := by decide +kernel
  private theorem pass18_52_88 : good 18 openCases18_52 set18_52_88 = true := by decide +kernel
  private theorem pass18_52_96 : good 18 openCases18_52 set18_52_96 = true := by decide +kernel
  private theorem pass18_52_104 : good 18 openCases18_52 set18_52_104 = true := by decide +kernel
  private theorem pass18_52_112 : good 18 openCases18_52 set18_52_112 = true := by decide +kernel
end
def table18_52 := set18_52_0 ++ set18_52_8 ++ set18_52_16 ++ set18_52_24 ++ set18_52_32 ++ set18_52_40 ++ set18_52_48 ++ set18_52_56 ++ set18_52_64 ++ set18_52_72 ++ set18_52_80 ++ set18_52_88 ++ set18_52_96 ++ set18_52_104 ++ set18_52_112
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_52 : Eliminate 18 Classify.Pack.Term.reps18_52 openCases18_52 := by
  exact Audit.Short.finish table18_52 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_52_0 pass18_52_8) pass18_52_16) pass18_52_24) pass18_52_32) pass18_52_40) pass18_52_48) pass18_52_56) pass18_52_64) pass18_52_72) pass18_52_80) pass18_52_88) pass18_52_96) pass18_52_104) pass18_52_112) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_52 : List Nat := []
theorem final18_52 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_52 retained18_52 :=
  finish18 _ _ _ screened18_52 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_53 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(2,9),(3,9),(4,11),(5,11),(6,11),(7,10),(7,11),(9,10)],[9,10,11,0,7,1,8,2,3,4,5,6],2517572,48)
end Orchard.Orbit
namespace Orchard.Stage
def s18_53_0 : List Triple := Classify.Keys.row 6 0x1ab23b89b069179459
def s18_53_1 : List Triple := Classify.Keys.row 6 0x1ab23b89b069159479
def s18_53_2 : List Triple := Classify.Keys.row 6 0x19b2ab38b089479569
def s18_53_3 : List Triple := Classify.Keys.row 6 0x19b2ab38b069489579
def s18_53_4 : List Triple := Classify.Keys.row 3 0x1ab23b89b
def s18_53_5 : List Triple := Classify.Keys.row 3 0x19b2ab38b
def s18_53_6 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_53_0 : List (List Triple) := [s18_53_0,s18_53_1]
private def maps18_53_0 : List Nat := [946143206419440674657123556507648,946143133883891497779115376099328,946143124816947850669122761637888,946151717861641389681937800757249,946151790397190566559704389255169,946151790397190566559704389255168,946151722395113213237054903943169,946151799464134213669697003716609,946151799464134213669697003716608,946151867466211566992829672849409,946143052263689799480594940674049,946151867448502692682068440383488]
def kids18_53_1 : List (List Triple) := [s18_53_2,s18_53_3]
private def maps18_53_1 : List Nat := [946143206419440674657123556507648,946151717861641389681937800757249,946151790397190566559704389255169,946143201885968851102248045232128,946151722395113213237054903943169,946151799464134213669697003716609,946143056814870497346473276325888,946151867466211566992829672849409,946143133883891497779115376099329,946151722395113213237054903943168,946151867466211566992829672849408,946151799464134213669697003716608]
def kids18_53_2 : List (List Triple) := [s18_53_4,s18_53_5]
private def maps18_53_2 : List Nat := [946013222698091061987637909782529,946013222715799936298399142248449,946013222715799936298399142248448,946151871981974516236943951659009,946143052281398673791356173139969,946143052263689799480594940674048]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_53_0 : allSteps graph18_53.1 kids18_53_0 (starPaths graph18_53.1 s18_53_4 0xba8765432109 8) maps18_53_0 = true := by decide +kernel
  theorem branch18_53_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_53_0, Remainder graph18_53.1 B m keys) :
      Remainder graph18_53.1 s18_53_4 m keys :=
    reduce 0xba8765432109 8 maps18_53_0 pass18_53_0 h
  private theorem pass18_53_1 : allSteps graph18_53.1 kids18_53_1 (starPaths graph18_53.1 s18_53_5 0xba8765432109 8) maps18_53_1 = true := by decide +kernel
  theorem branch18_53_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_53_1, Remainder graph18_53.1 B m keys) :
      Remainder graph18_53.1 s18_53_5 m keys :=
    reduce 0xba8765432109 8 maps18_53_1 pass18_53_1 h
  private theorem pass18_53_2 : allSteps graph18_53.1 kids18_53_2 (starPaths graph18_53.1 s18_53_6 0xa9876543210b 6) maps18_53_2 = true := by decide +kernel
  theorem branch18_53_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_53_2, Remainder graph18_53.1 B m keys) :
      Remainder graph18_53.1 s18_53_6 m keys :=
    reduce 0xa9876543210b 6 maps18_53_2 pass18_53_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_53 : List Nat := [0x8ab78946a45936835726725a24823b19b15614713a069058034012,0x8ab57948946736835a27825624a23b19b16a145137069058034012,0x8ab57948946736835a27826a24523b19b15614a137069058034012,0x8ab57947846936835a26725824a23b19b16a145137089056034012,0x8ab57946945837836a26825a24723b19b16714a135089056034012,0x67858948a4793ab35628b25a24623719b16a157134069045038012,0x67957848a4593ab36828b25a24623719b16a147135089056034012,0x78956748a4593ab36828b25a24623719b16a147135069058034012,0x67857948a4693ab35828b25a24723619b16a145137089056034012,0x58a5794784693ab36828b26a24523719b16714a135089056034012,0x67958a4684593ab37828b25724a23619b16a147135089056034012,0x58a5794784693ab36828b26724a23519b16a145137089056034012,0x68a5794694583ab37828b25a24723619b16714a135089056034012,0x68a5794894563ab37828b25a24723619b16714a135069058034012,0x68a5794894563ab37828b26724a23519b15a147136069058034012,0x78956a48a45938b3672ab26824723519b15714613a069058034012,0x78956a48a45938b3573462ab26824719b16713a125069058023014,0x67857948a46938b35a2ab25824723619b16a145137089056034012,0x58a57947846938b36a2ab26824523719b16714a135089056034012,0x68a57948945a38b3672ab27824623519b15614713a069058034012,0x78968a46745938b35a2ab25624823719b15714a136069058034012,0x68a57948946738b35a2ab27824523619b15614a137069058034012,0x89b68a47845936735a2ab25724623817915614a13b069058034012,0x89b67848a45936a3572ab25624723817915a14613b069058034012,0x89b57947846a38a3562ab26824523716715a14913b069058034012,0x89b57946845a37836a28a25624723b1ab167149135069058034012,0x89b57948a45637836a26825a24723b1ab167149135069058034012,0x89b57948a46736835a27826a24523b1ab156149137069058034012,0x89b67847945a38a35626a25724823b1ab159146137069058034012,0x89b56748a47936835a27826a24523b1ab159146137069058034012,0x89b56a47845938a36726825724a23b1ab179146135069058034012]
theorem sub18_53 : reps18_53 ⊆ reps18_53 := fun _ h => h
set_option maxHeartbeats 4000000 in
theorem end18_53_0 : Remainder graph18_53.1 s18_53_0 18 reps18_53 :=
  close reps18_53 [x0,x1,x2,x3,x4,x11,x12,x13,x14,x25,x33,x40,x46,x28,x36,x43,x49,x24,x32,x39,x45] [946004484582299169219048101756932, 946151871999683390547705184124958, 946151867466211566992829672849438, 946004475515355522109055487295492, 946151871981974516236943951659038, 946004484600008043529809334222852, 946151867448502692682068440383518, 946004475533064396419816719761412, 946013218164619238432762398507008, 946004484600008043529809334222851, 946004484582299169219048101756931, 946013218182328112743523630972928, 946013222698091061987637909782528, 946004475533064396419816719761411, 946004475515355522109055487295491, 946013222715799936298399142248448] sub18_53 (by decide +kernel)
private def u18_53_1x0 := Classify.Keys.row 7 0x1ab23b89b069159479012
private def u18_53_1x1 := Classify.Keys.row 7 0x1ab23b89b069159479013
private def u18_53_1x2 := Classify.Keys.row 7 0x1ab23b89b069159479014
private def u18_53_2x0 := Classify.Keys.row 7 0x19b2ab38b089479569278
private def u18_53_2x1 := Classify.Keys.row 7 0x19b2ab38b089479569578
private def u18_53_2x2 := Classify.Keys.row 7 0x19b2ab38b089479569678
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_53_1x0 : Remainder graph18_53.1 u18_53_1x0 18 reps18_53 :=
    close reps18_53 [x16,x2,x3,x4,x12,x13,x25,x28,x22,x23,x24,x33,x46,x51,x36,x43,x49,x54,x31,x32,x38,x39,x45] [946151871999683390547705184124956, 946151871999683390547705184124957, 946143052263689799480594940674076, 946151867466211566992829672849435, 946143124799238976358361529171995, 946143052263689799480594940674077, 946151867466211566992829672849434, 946151867466211566992829672849433, 946004475533064396419816719761410, 946004475533064396419816719761409] sub18_53 (by decide +kernel)
  private theorem end18_53_1x1 : Remainder graph18_53.1 u18_53_1x1 18 reps18_53 :=
    close reps18_53 [x16,x1,x3,x4,x11,x13,x33,x36,x30,x31,x32,x25,x46,x51,x28,x43,x49,x54,x23,x24,x38,x39,x45] [946151871981974516236943951659036, 946151871981974516236943951659037, 946143052281398673791356173139996, 946151867448502692682068440383515, 946143124816947850669122761637915, 946143052281398673791356173139997, 946151867448502692682068440383514, 946151867448502692682068440383513, 946004475515355522109055487295490, 946004475515355522109055487295489] sub18_53 (by decide +kernel)
  private theorem end18_53_1x2 : Remainder graph18_53.1 u18_53_1x2 18 reps18_53 :=
    close reps18_53 [x1,x2,x16,x11,x12,x43,x22,x30,x38,x39,x25,x33,x46,x51,x28,x36,x49,x54] [946143124816947850669122761637913, 946143124816947850669122761637914, 946013218164619238432762398507010, 946013218164619238432762398507009, 946013218182328112743523630972930, 946013218182328112743523630972929, 946143124799238976358361529171993, 946143124799238976358361529171994] sub18_53 (by decide +kernel)
  theorem end18_53_1 : Remainder graph18_53.1 s18_53_1 18 reps18_53 := by
    apply split_at [x0]
    have h : ends graph18_53.1 s18_53_1 [x0] = [u18_53_1x0,u18_53_1x1,u18_53_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_53_1x0,List.forall_mem_cons.mpr ⟨end18_53_1x1,List.forall_mem_cons.mpr ⟨end18_53_1x2,(by simp)⟩⟩⟩
  private theorem end18_53_2x0 : Remainder graph18_53.1 u18_53_2x0 18 reps18_53 :=
    close reps18_53 [x46,x16,x33,x61,x41,x47,x1,x0,x2,x3,x4,x11,x21,x22,x23,x19,x36] [946151722377404338926293671477260, 946004402997515219542050131263511, 946151790379481692248943156789258, 946004402997515219542050131263510, 946151717843932515371176568291338, 946004475533064396419816719761430, 946151867448502692682068440383500, 946004475533064396419816719761431] sub18_53 (by decide +kernel)
  private theorem end18_53_2x1 : Remainder graph18_53.1 u18_53_2x1 18 reps18_53 :=
    close reps18_53 [x61,x16,x25,x33,x26,x4,x0,x1,x2,x3,x49,x14,x23,x31,x19,x36,x11,x12,x13,x21,x30] [946143052281398673791356173139988, 946151867448502692682068440383499, 946151867448502692682068440383497, 946151867466211566992829672849426, 946143052281398673791356173139983, 946151722377404338926293671477256, 946151722395113213237054903943185, 946143052263689799480594940674055, 946143052281398673791356173139984, 946151717843932515371176568291334] sub18_53 (by decide +kernel)
  private theorem end18_53_2x2 : Remainder graph18_53.1 u18_53_2x2 18 reps18_53 :=
    close reps18_53 [x61,x16,x25,x33,x26,x5,x0,x1,x2,x3,x54,x15,x24,x32,x19,x36,x11,x12,x13,x21,x30] [946143124816947850669122761637908, 946151722377404338926293671477259, 946151722377404338926293671477257, 946151722395113213237054903943186, 946143124816947850669122761637903, 946151867448502692682068440383496, 946151867466211566992829672849425, 946143124799238976358361529171975, 946143124816947850669122761637904, 946151790379481692248943156789254] sub18_53 (by decide +kernel)
  theorem end18_53_2 : Remainder graph18_53.1 s18_53_2 18 reps18_53 := by
    apply split_at [x56]
    have h : ends graph18_53.1 s18_53_2 [x56] = [u18_53_2x0,u18_53_2x1,u18_53_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_53_2x0,List.forall_mem_cons.mpr ⟨end18_53_2x1,List.forall_mem_cons.mpr ⟨end18_53_2x2,(by simp)⟩⟩⟩
  theorem end18_53_3 : Remainder graph18_53.1 s18_53_3 18 reps18_53 :=
    close reps18_53 [x7,x0,x1,x2,x3,x56,x16,x25,x33,x40,x61,x19,x36,x43,x11,x14,x21,x22,x31,x38] [946143133883891497779115376099349, 946151867448502692682068440383493, 946143133883891497779115376099347, 946143133866182623468354143633422, 946143133866182623468354143633421, 946013222715799936298399142248472, 946151871999683390547705184124949, 946151871999683390547705184124947, 946151871981974516236943951659022, 946151871981974516236943951659021, 946143056797161623035712043859973, 946004484600008043529809334222872] sub18_53 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_53_0 : Remainder graph18_53.1 s18_53_4 18 reps18_53 := by
    apply branch18_53_0
    unfold kids18_53_0
    exact List.forall_mem_cons.mpr ⟨end18_53_0,List.forall_mem_cons.mpr ⟨end18_53_1,(by simp)⟩⟩
  private theorem joined18_53_1 : Remainder graph18_53.1 s18_53_5 18 reps18_53 := by
    apply branch18_53_1
    unfold kids18_53_1
    exact List.forall_mem_cons.mpr ⟨end18_53_2,List.forall_mem_cons.mpr ⟨end18_53_3,(by simp)⟩⟩
  private theorem joined18_53_2 : Remainder graph18_53.1 s18_53_6 18 reps18_53 := by
    apply branch18_53_2
    unfold kids18_53_2
    exact List.forall_mem_cons.mpr ⟨joined18_53_0,List.forall_mem_cons.mpr ⟨joined18_53_1,(by simp)⟩⟩
end
theorem checked18_53 : Pack.Checked graph18_53.1 18 reps18_53 :=
  Orchard.Stage.finish joined18_53_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_53L : passes 18 (reps18_53.take 15) = true := by decide +kernel
  private theorem good18_53R : passes 18 (reps18_53.drop 15) = true := by decide +kernel
  private theorem good18_53 : passes 18 reps18_53 = true := divide 15 good18_53L good18_53R
end
theorem valid18_53 : ∀ k ∈ reps18_53, Packing (Keys.row 18 k) := sound good18_53
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_53 : List Nat := []
def set18_53_0 : List Pair := (Classify.Pack.Term.reps18_53.drop 0).zip [.s 0x80000020a000b03060502000e000000000404010a010400000308014c0751,.s 0x300030111000205080003000e022400220020004000220120010405080320051a019c,.s 0x300120002040a000200020006003a00000000022001000104040003080548011a,.s 0x110000040000080500010001080000000003040014000a0000021004400342,.s 0x1020013010102060104010a000000000306010800520000005001580645,.s 0x10001000300420002020601420004000203000102017e000401480102079a,.s 0x100080080012005030202044200020110000201120080050801200582003a4164204e,.a 0xb1928a1625906458053662475f5130714230123412340 0x20000586 1 [0x20408000023ab,0x3040c00002789]]
def set18_53_8 : List Pair := (Classify.Pack.Term.reps18_53.drop 8).zip [.a 0xb1928a1625908468356760523f5140713240123412340 0x40020568 2 [0x308060810000033ab,0x10807080618181000448a],.s 0x300000002000300020002000200260004000200020002002c00020100012400dd,.s 0x1000001000003000300020002000000400002010000020172000800400002049e,.s 0x1002109110021000000010000050000080000000001040872001e0c00004200120041,.s 0x100000100000300030002000200000008000201000002013a00080008000204d6,.s 0x30008000801030000010300000002040201520000001000080114000a04120038004e,.s 0x30008000801020000020300000010000800120000000204020054000a0512013e004f,.s 0x200000000000200000101000000040132010a000001020108000000120010002e021c]
def set18_53_16 : List Pair := (Classify.Pack.Term.reps18_53.drop 16).zip [.s 0x2000000000002000001010001000000040038000001030000020800100011000c0123,.s 0x300100121000a00830302022200040144001005820124000405080120004645d9,.s 0x300000023025003820310068200200004020400020088012806820002003440cb,.s 0x9000a000000000003000000060022011000000022050600000100050001020104,.s 0x10009010001090009008303000404080000040006013208800078041802120052420d,.s 0x3010100100111000300000002050401120154000201340008003a041a010201320bdf,.s 0x30002001100230001000005060040000e060c0036010a00000200010201580317,.s 0x2000101000a03020000020601060042000c020001000000000a0042003c0003]
def set18_53_24 : List Pair := (Classify.Pack.Term.reps18_53.drop 24).zip [.s 0x10112000000000103000005040102010a051e00000004000000080010000a0116,.s 0xa000a000a00000600000c0066050400000000000404080102010205000422010f,.s 0x1000200020102000201060006000200000000001000020128000800180156040d,.s 0x1001200000409000a01000606011200000000000200040014000803180502090b,.s 0x201000000000002010000000a00080000000000020102012200100008000c0111,.s 0x3000101010303000b0208012003040062002000400126014600340008025201440fd7,.s 0x20010000000200004050400000000000006040120000802020002003e031e]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_53_0 : good 18 openCases18_53 set18_53_0 = true := by decide +kernel
  private theorem pass18_53_8 : good 18 openCases18_53 set18_53_8 = true := by decide +kernel
  private theorem pass18_53_16 : good 18 openCases18_53 set18_53_16 = true := by decide +kernel
  private theorem pass18_53_24 : good 18 openCases18_53 set18_53_24 = true := by decide +kernel
end
def table18_53 := set18_53_0 ++ set18_53_8 ++ set18_53_16 ++ set18_53_24
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_53 : Eliminate 18 Classify.Pack.Term.reps18_53 openCases18_53 := by
  exact Audit.Short.finish table18_53 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_53_0 pass18_53_8) pass18_53_16) pass18_53_24) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_53 : List Nat := []
theorem final18_53 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_53 retained18_53 :=
  finish18 _ _ _ screened18_53 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_54 : Certificate := ([(0,7),(1,8),(2,9),(2,10),(2,11),(3,9),(3,10),(3,11),(4,10),(5,11),(6,11),(9,11)],[4,9,10,11,2,3,5,6,0,7,1,8],3105876,32)
end Orchard.Orbit
namespace Orchard.Stage
def s18_54_0 : List Triple := Classify.Keys.row 6 0xab17b48b19a58a67a
def s18_54_1 : List Triple := Classify.Keys.row 6 0xab17b48b19a56a78a
def s18_54_2 : List Triple := Classify.Keys.row 6 0xab17b48b16a59a78a
def s18_54_3 : List Triple := Classify.Keys.row 6 0xab17b48b16a58a79a
def s18_54_4 : List Triple := Classify.Keys.row 6 0xab17b48b16a57a89a
def s18_54_5 : List Triple := Classify.Keys.row 3 0xab17b48b
def s18_54_6 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_54_0 : List (List Triple) := [s18_54_0,s18_54_1,s18_54_2,s18_54_3,s18_54_4]
private def maps18_54_0 : List Nat := [946151799464134213669697003716612,946151799464134213669697003716611,946151799464134213669697003716610,946151871981974516236943951659012,946151871981974516236943951659011,946151871981974516236943951659010,946151799446425339358935771250689,946151799464134213669697003716608,946151871981974516236943951659008]
def kids18_54_1 : List (List Triple) := [s18_54_5]
private def maps18_54_1 : List Nat := [945994653615141480699823428599808,946143206419440674657123556507648,945985988034898764347446919036928,946124637318782218134958078967808,946004557135557220407817514631168,946133302899024934487334588530688,946013222715799936298399142248448,946151799446425339358935771250688]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_54_0 : allSteps graph18_54.1 kids18_54_0 (starPaths graph18_54.1 s18_54_5 0xb9876543210a 8) maps18_54_0 = true := by decide +kernel
  theorem branch18_54_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_54_0, Remainder graph18_54.1 B m keys) :
      Remainder graph18_54.1 s18_54_5 m keys :=
    reduce 0xb9876543210a 8 maps18_54_0 pass18_54_0 h
  private theorem pass18_54_1 : allSteps graph18_54.1 kids18_54_1 (starPaths graph18_54.1 s18_54_6 0xa9876543210b 6) maps18_54_1 = true := by decide +kernel
  theorem branch18_54_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_54_1, Remainder graph18_54.1 B m keys) :
      Remainder graph18_54.1 s18_54_6 m keys :=
    reduce 0xa9876543210b 6 maps18_54_1 pass18_54_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_54 : List Nat := [0x78b67a59a4894563583472682571ab17913612408a06904b023015,0x7ab78958a56946734826824523719a15714b13608b06a049035012,0x7ab78958a56946834726724523819a15714b13608b06a049035012,0x7ab68958a47945637825724823619a16714b13508b06a059034012,0x7ab78958a46945736825624823719a16714b13508b06a059034012,0x7ab67958a48945736827824623519a15614b13708b06a059034012,0x7ab78958a46945736826724823519a15614b13708b06a059034012,0x7ab67958a48945736827824623516a15914b13709a08b056034012,0x7ab78958a46945736826724823516a15914b13709a08b056034012,0x7ab67958a48945736827825623416a15914b13709a08b046035012,0x7ab68958a46745937825724823617916a14b13509a08b056034012,0x7ab68958a47845936725724623817916a14b13509a08b056034012,0x7ab68a57856948934726724523817915a14b13609a08b046035012,0x89a7ab56747846935826824523717915a14b13608b06a059034012,0x89a7ab67846945735825624823717915a14b13608b06a059034012,0x89a7ab56847846935726724523817915a14b13608b06a059034012,0x89a7ab67846945835725624723817915a14b13608b06a059034012,0x89a7ab56747945836827824623516915a14b13708b06a059034012,0x89a7ab57847945636826724823516915a14b13708b06a059034012,0x89a7ab56747946835827824523616915a14b13708b06a059034012,0x89a7ab67847945635825724823616915a14b13708b06a059034012,0x89a7ab57847946835626724523816915a14b13708b06a059034012,0x89a7ab67847945835625724623816915a14b13708b06a059034012,0x89a7ab57856946734826824523717915a14b13608b06a049035012,0x89a7ab67856945734825824623717915a14b13608b06a049035012,0x89a7ab57856946834726724523817915a14b13608b06a049035012,0x89a7ab67856945834725724623817915a14b13608b06a049035012,0x78a68959a47b4563573482672581ab17913612408b06a049023015,0x89a67957a47b4583682782462351ab15614913708b06a059034012,0x89a67957a47b4683582782452361ab15614913708b06a059034012,0x89a67857a47b4693582562482371ab17914513608b06a059034012,0x79a68958a47b4563782572482361ab16714913508b06a059034012,0x79a58a56748947b3682782462351ab16914513708b06a059034012,0x79a67858a48947b3562572462381ab16914513708b06a059034012,0x78a68956a47b4593573482672581ab17913612409a08b046023015,0x78a57956a48947b3682672582341ab16914513709a08b046035012,0x78a67958956a47b3482682452371ab15714913609a08b046035012,0x67a58a57948947b3682782462351ab16914513709a08b056034012,0x67a58a57948947b3682782562341ab16914513709a08b046035012,0x68967a58a47b4593782572482361ab17914613509a08b056034012,0x78967a58a56947b3482682452371ab15714913609a08b046035012,0x79a78b58a46945736826724823516a15914b1370ab089056034012,0x78b69a58a56747934826824523717a15914b1360ab089046035012,0x78b67a58a56947934826824523719a15714b1360ab089046035012,0x78b68a59a47945836725724623817a16914b1350ab089056034012,0x78b68a58957a47934626724523819a15614b1370ab069048035012,0x89a78b67a46845935725624723817915a14b1360ab069058034012,0x89a78b67a56845934725724623817915a14b1360ab069048035012,0x89a78b67a56945734825824623717915a14b1360ab068049035012,0x89a78b67a56945834725724623817915a14b1360ab068049035012,0x89a78b57a47945636826724823516a15914b1370ab069058034012,0x89a78b57a47946835626724523816a15914b1370ab069058034012,0x89a78b57a47945636826725823416a15914b1370ab069048035012,0x89a78b57a56847934626724523816a15914b1370ab069048035012,0x89a78b57a46745936825624823717916a14b1350ab069058034012,0x89a78b57a46845936725624723817916a14b1350ab069058034012,0x89a78b67956a45734825824623717a15914b1360ab068049035012,0x89a78b67956a45834725724623817a15914b1360ab068049035012,0x89a78b56a47946835726724523817a15914b1360ab069058034012,0x89a67a57948b45637826824723517b15a1491360ab069058034012,0x79a68a56948b45737826725823417b15a1491360ab089046035012,0x78a69a57956848b34726724523817b15a1491360ab089046035012,0x79a68a57856948b34726724523817b15a1491360ab089046035012,0x78a67959a48b45736825824623717b16a1491350ab089056034012,0x78a67956a48b45935834726825719a17b1361240ab089046023015,0x68a67957a48b45937825824723619a17b1461350ab089056034012,0x68a57a56948b47937826725823419a17b1451360ab089046035012,0x78968a57a48b45936725624723819a17b1461350ab069058034012,0x67a58a56948b47937826825723419a17b1451360ab089046035012]
theorem sub18_54 : reps18_54 ⊆ reps18_54 := fun _ h => h
private def u18_54_0x0 := Classify.Keys.row 7 0x0ab17b48b19a58a67a278
private def u18_54_0x0x0 := Classify.Keys.row 8 0x0ab17b48b19a58a67a278479
private def u18_54_0x0x1 := Classify.Keys.row 8 0x0ab17b48b19a58a67a278579
private def u18_54_0x1 := Classify.Keys.row 7 0x0ab17b48b19a58a67a378
private def u18_54_0x1x0 := Classify.Keys.row 8 0x0ab17b48b19a58a67a378479
private def u18_54_0x1x1 := Classify.Keys.row 8 0x0ab17b48b19a58a67a378579
private def u18_54_0x2 := Classify.Keys.row 7 0x0ab17b48b19a58a67a789
private def u18_54_0x2x0 := Classify.Keys.row 8 0x0ab17b48b19a58a67a789237
private def u18_54_0x2x1 := Classify.Keys.row 8 0x0ab17b48b19a58a67a789247
private def u18_54_0x2x2 := Classify.Keys.row 8 0x0ab17b48b19a58a67a789257
private def u18_54_1x0 := Classify.Keys.row 7 0x0ab17b48b19a56a78a479
private def u18_54_1x1 := Classify.Keys.row 7 0x0ab17b48b19a56a78a579
private def u18_54_1x2 := Classify.Keys.row 7 0x0ab17b48b19a56a78a679
private def u18_54_3x0 := Classify.Keys.row 7 0x0ab17b48b16a58a79a089
private def u18_54_3x1 := Classify.Keys.row 7 0x0ab17b48b16a58a79a689
private def u18_54_4x0 := Classify.Keys.row 7 0x0ab17b48b16a57a89a479
private def u18_54_4x1 := Classify.Keys.row 7 0x0ab17b48b16a57a89a679
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_54_0x0x0 : Remainder graph18_54.1 u18_54_0x0x0 18 reps18_54 :=
    close reps18_54 [x33,x60,x7,x34,x8,x48,x11,x13,x0,x12,x14,x22,x1,x21,x23,x3,x30,x38] [946004557135557220407817514631194, 946004557135557220407817514631193, 946004557135557220407817514631192, 946151799446425339358935771250754, 946004557135557220407817514631191, 946151871981974516236943951659076, 946133230363475757609326408122405, 946133230363475757609326408122406, 946013150162541885109629729374261, 946013150162541885109629729374259, 946013150162541885109629729374260, 946013150162541885109629729374258] sub18_54 (by decide +kernel)
  private theorem end18_54_0x0x1 : Remainder graph18_54.1 u18_54_0x0x1 18 reps18_54 :=
    close reps18_54 [x33,x60,x7,x34,x8,x42,x11,x14,x0,x12,x13,x23,x1,x21,x22,x4,x31,x38] [946004557135557220407817514631184, 946004557135557220407817514631183, 946004557135557220407817514631182, 946133230345766883298565175656487, 946004557135557220407817514631181, 946151799446425339358935771250753, 946004557135557220407817514631187, 946004557135557220407817514631185, 946004557135557220407817514631189, 946004557135557220407817514631190, 946004557135557220407817514631186, 946004557135557220407817514631188] sub18_54 (by decide +kernel)
  private theorem end18_54_0x0 : Remainder graph18_54.1 u18_54_0x0 18 reps18_54 := by
    apply split_at [x57]
    have h : ends graph18_54.1 u18_54_0x0 [x57] = [u18_54_0x0x0,u18_54_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_54_0x0x0,List.forall_mem_cons.mpr ⟨end18_54_0x0x1,(by simp)⟩⟩
  private theorem end18_54_0x1x0 : Remainder graph18_54.1 u18_54_0x1x0 18 reps18_54 :=
    close reps18_54 [x25,x60,x7,x26,x8,x48,x12,x13,x0,x11,x14,x30,x2,x21,x31,x3,x22,x38] [946004557117848346097056282165274, 946004557117848346097056282165273, 946004557117848346097056282165272, 946151799464134213669697003716674, 946004557117848346097056282165271, 946151871999683390547705184124996, 946133230345766883298565175656485, 946133230345766883298565175656486, 946013150180250759420390961840181, 946013150180250759420390961840179, 946013150180250759420390961840180, 946013150180250759420390961840178] sub18_54 (by decide +kernel)
  private theorem end18_54_0x1x1 : Remainder graph18_54.1 u18_54_0x1x1 18 reps18_54 :=
    close reps18_54 [x25,x60,x7,x26,x8,x42,x12,x14,x0,x11,x13,x31,x2,x21,x30,x4,x23,x38] [946004557117848346097056282165264, 946004557117848346097056282165263, 946004557117848346097056282165262, 946133230363475757609326408122407, 946004557117848346097056282165261, 946151799464134213669697003716673, 946004557117848346097056282165267, 946004557117848346097056282165265, 946004557117848346097056282165269, 946004557117848346097056282165270, 946004557117848346097056282165266, 946004557117848346097056282165268] sub18_54 (by decide +kernel)
  private theorem end18_54_0x1 : Remainder graph18_54.1 u18_54_0x1 18 reps18_54 := by
    apply split_at [x57]
    have h : ends graph18_54.1 u18_54_0x1 [x57] = [u18_54_0x1x0,u18_54_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_54_0x1x0,List.forall_mem_cons.mpr ⟨end18_54_0x1x1,(by simp)⟩⟩
  private theorem end18_54_0x2x0 : Remainder graph18_54.1 u18_54_0x2x0 18 reps18_54 :=
    close reps18_54 [x40,x26,x34,x8,x42,x48,x11,x12,x0,x13,x14,x1,x22,x23,x2,x30,x31] [946013222715799936298399142248496, 946013150180250759420390961840182, 946013222698091061987637909782576, 946013150162541885109629729374262] sub18_54 (by decide +kernel)
  private theorem end18_54_0x2x1 : Remainder graph18_54.1 u18_54_0x2x1 18 reps18_54 :=
    close reps18_54 [x33,x26,x7,x34,x42,x8,x48,x11,x13,x0,x12,x14,x1,x21,x23,x3,x30] [946013222715799936298399142248494, 946013150180250759420390961840183, 946133230345766883298565175656488, 946151799464134213669697003716675, 946013222698091061987637909782577, 946013222698091061987637909782575] sub18_54 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_54_0x2x2 : Remainder graph18_54.1 u18_54_0x2x2 18 reps18_54 :=
    close reps18_54 [x33,x26,x7,x34,x48,x8,x42,x11,x14,x0,x12,x13,x1,x21,x22,x4,x31] [946013222715799936298399142248495, 946013222715799936298399142248497, 946151799446425339358935771250755, 946133230363475757609326408122408, 946013150162541885109629729374263, 946013222698091061987637909782574] sub18_54 (by decide +kernel)
  private theorem end18_54_0x2 : Remainder graph18_54.1 u18_54_0x2 18 reps18_54 := by
    apply split_at [x25]
    have h : ends graph18_54.1 u18_54_0x2 [x25] = [u18_54_0x2x0,u18_54_0x2x1,u18_54_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_54_0x2x0,List.forall_mem_cons.mpr ⟨end18_54_0x2x1,List.forall_mem_cons.mpr ⟨end18_54_0x2x2,(by simp)⟩⟩⟩
  theorem end18_54_0 : Remainder graph18_54.1 s18_54_0 18 reps18_54 := by
    apply split_at [x56]
    have h : ends graph18_54.1 s18_54_0 [x56] = [u18_54_0x0,u18_54_0x1,u18_54_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_54_0x0,List.forall_mem_cons.mpr ⟨end18_54_0x1,List.forall_mem_cons.mpr ⟨end18_54_0x2,(by simp)⟩⟩⟩
  private theorem end18_54_1x0 : Remainder graph18_54.1 u18_54_1x0 18 reps18_54 :=
    close reps18_54 [x46,x25,x33,x60,x8,x48,x13,x0,x11,x12,x14,x3,x22,x30,x38,x7,x26,x34] [946133302899024934487334588530723, 946013222698091061987637909782586, 946133230345766883298565175656483, 946013150180250759420390961840186, 946133302881316060176573356064803, 946013222715799936298399142248506, 946133230363475757609326408122403, 946013150162541885109629729374266] sub18_54 (by decide +kernel)
  private theorem end18_54_1x1 : Remainder graph18_54.1 u18_54_1x1 18 reps18_54 :=
    close reps18_54 [x60,x25,x33,x40,x8,x42,x14,x0,x11,x12,x13,x47,x4,x23,x31,x7,x26,x34,x1,x2] [946151799446425339358935771250752, 946133230345766883298565175656482, 946151799464134213669697003716672, 946133230363475757609326408122402, 946013150162541885109629729374264, 946013150180250759420390961840184, 946013150162541885109629729374265, 946133302881316060176573356064804, 946013150180250759420390961840185, 946133302899024934487334588530724] sub18_54 (by decide +kernel)
  private theorem end18_54_1x2 : Remainder graph18_54.1 u18_54_1x2 18 reps18_54 :=
    close reps18_54 [x60,x25,x33,x40,x8,x42,x15,x0,x11,x12,x13,x52,x5,x24,x32,x7,x26,x34,x1,x2] [946151871981974516236943951659072, 946133302881316060176573356064802, 946151871999683390547705184124992, 946133302899024934487334588530722, 946013222698091061987637909782584, 946013222715799936298399142248504, 946013222698091061987637909782585, 946133230345766883298565175656484, 946013222715799936298399142248505, 946133230363475757609326408122404] sub18_54 (by decide +kernel)
  theorem end18_54_1 : Remainder graph18_54.1 s18_54_1 18 reps18_54 := by
    apply split_at [x57]
    have h : ends graph18_54.1 s18_54_1 [x57] = [u18_54_1x0,u18_54_1x1,u18_54_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_54_1x0,List.forall_mem_cons.mpr ⟨end18_54_1x1,List.forall_mem_cons.mpr ⟨end18_54_1x2,(by simp)⟩⟩⟩
  theorem end18_54_2 : Remainder graph18_54.1 s18_54_2 18 reps18_54 :=
    close reps18_54 [x18,x0,x11,x12,x13,x57,x25,x33,x40,x46,x60,x7,x26,x34,x47,x1,x2,x3,x4,x22,x30,x38] [946013222715799936298399142248492, 946013222698091061987637909782572, 946013150162541885109629729374250, 945994653597432606389062196133888, 946013150180250759420390961840170, 945994653615141480699823428599808, 946151871999683390547705184124991, 946151799464134213669697003716669, 946151871981974516236943951659071, 946151799446425339358935771250749, 946133302881316060176573356064795, 946133302899024934487334588530715] sub18_54 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_54_3x0 : Remainder graph18_54.1 u18_54_3x0 18 reps18_54 :=
    close reps18_54 [x18,x56,x26,x34,x42,x48,x0,x1,x2,x3,x4,x11,x12,x25,x33,x40,x46,x21,x22,x23,x30,x31] [946151799446425339358935771250748, 946004557135557220407817514631180, 946151799464134213669697003716668, 946004557117848346097056282165260, 946151799464134213669697003716670, 946151799446425339358935771250750, 946004484600008043529809334222858, 946004484600008043529809334222859, 946004484582299169219048101756938, 946004484582299169219048101756939, 946133302899024934487334588530718, 946133302881316060176573356064798] sub18_54 (by decide +kernel)
  private theorem end18_54_3x1 : Remainder graph18_54.1 u18_54_3x1 18 reps18_54 :=
    close reps18_54 [x56,x7,x18,x8,x42,x0,x11,x12,x13,x51,x5,x24,x32,x39,x25,x33,x40,x1,x2,x21,x22,x30] [946004484600008043529809334222856, 946013150162541885109629729374249, 946004484600008043529809334222857, 946004484600008043529809334222855, 946133302899024934487334588530716, 946133302899024934487334588530717, 946013150180250759420390961840169, 946004484582299169219048101756936, 946004484582299169219048101756937, 946004484582299169219048101756935, 946133302881316060176573356064796, 946133302881316060176573356064797] sub18_54 (by decide +kernel)
  theorem end18_54_3 : Remainder graph18_54.1 s18_54_3 18 reps18_54 := by
    apply split_at [x60]
    have h : ends graph18_54.1 s18_54_3 [x60] = [u18_54_3x0,u18_54_3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_54_3x0,List.forall_mem_cons.mpr ⟨end18_54_3x1,(by simp)⟩⟩
  private theorem end18_54_4x0 : Remainder graph18_54.1 u18_54_4x0 18 reps18_54 :=
    close reps18_54 [x18,x56,x25,x33,x8,x48,x13,x0,x11,x12,x3,x22,x30,x38,x7,x26,x34,x47,x1,x2,x21,x23,x31] [946004484600008043529809334222849, 946004484600008043529809334222850, 946004484582299169219048101756929, 946004484582299169219048101756930, 946013150162541885109629729374251, 946013150180250759420390961840171, 946013222698091061987637909782573, 946133302899024934487334588530720, 946013222715799936298399142248493, 946133302881316060176573356064800, 946133302881316060176573356064801, 946133302899024934487334588530721] sub18_54 (by decide +kernel)
  private theorem end18_54_4x1 : Remainder graph18_54.1 u18_54_4x1 18 reps18_54 :=
    close reps18_54 [x56,x25,x33,x18,x8,x42,x0,x11,x12,x13,x52,x5,x24,x32,x39,x7,x26,x34,x1,x2,x21,x22,x30] [946004484600008043529809334222852, 946004484600008043529809334222854, 946004484600008043529809334222853, 946151799446425339358935771250747, 946133302881316060176573356064799, 946004484600008043529809334222851, 946004484582299169219048101756932, 946004484582299169219048101756934, 946151799464134213669697003716667, 946004484582299169219048101756933, 946133302899024934487334588530719, 946004484582299169219048101756931] sub18_54 (by decide +kernel)
  theorem end18_54_4 : Remainder graph18_54.1 s18_54_4 18 reps18_54 := by
    apply split_at [x57]
    have h : ends graph18_54.1 s18_54_4 [x57] = [u18_54_4x0,u18_54_4x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_54_4x0,List.forall_mem_cons.mpr ⟨end18_54_4x1,(by simp)⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_54_0 : Remainder graph18_54.1 s18_54_5 18 reps18_54 := by
    apply branch18_54_0
    unfold kids18_54_0
    exact List.forall_mem_cons.mpr ⟨end18_54_0,List.forall_mem_cons.mpr ⟨end18_54_1,List.forall_mem_cons.mpr ⟨end18_54_2,List.forall_mem_cons.mpr ⟨end18_54_3,List.forall_mem_cons.mpr ⟨end18_54_4,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_54_1 : Remainder graph18_54.1 s18_54_6 18 reps18_54 := by
    apply branch18_54_1
    unfold kids18_54_1
    exact List.forall_mem_cons.mpr ⟨joined18_54_0,(by simp)⟩
end
theorem checked18_54 : Pack.Checked graph18_54.1 18 reps18_54 :=
  Orchard.Stage.finish joined18_54_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_54LL : passes 18 ((reps18_54.take 34).take 17) = true := by decide +kernel
  private theorem good18_54LR : passes 18 ((reps18_54.take 34).drop 17) = true := by decide +kernel
  private theorem good18_54L : passes 18 (reps18_54.take 34) = true := divide 17 good18_54LL good18_54LR
  private theorem good18_54RL : passes 18 ((reps18_54.drop 34).take 17) = true := by decide +kernel
  private theorem good18_54RR : passes 18 ((reps18_54.drop 34).drop 17) = true := by decide +kernel
  private theorem good18_54R : passes 18 (reps18_54.drop 34) = true := divide 17 good18_54RL good18_54RR
  private theorem good18_54 : passes 18 reps18_54 = true := divide 34 good18_54L good18_54R
end
theorem valid18_54 : ∀ k ∈ reps18_54, Packing (Keys.row 18 k) := sound good18_54
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_54 : List Nat := []
def set18_54_0 : List Pair := (Classify.Pack.Term.reps18_54.drop 0).zip [.a 0xb041aa085990617826357253461345f41200152315230 0x120020000 99 [0xfc0c02cc2009e0402e000004489,0x2300802041000267a,0xfc04009c0000278b],.s 0x100492000000301001201010401240200200810560010001e002000341150001a0510,.s 0x300110241090600020024040e03120808013000000216000000040048010e0202,.s 0x102010008010200400102010404200018000001700010000800200418003a00320618,.s 0x3004900010003044200060100040200060000017200000508044201280006,.s 0x101060001040a011103220402003a0004000a0112000209ee00200018043011100212,.s 0x2432000020210020201002604280100200000020000011000000028007a0038000d,.s 0x40101040001030322000600120106002800000000090600480000012810120002]
def set18_54_8 : List Pair := (Classify.Pack.Term.reps18_54.drop 8).zip [.s 0x802412008000a10410001010400300100000804421000003820680022040a00800408,.s 0x20002000000020002000a006a000a010001000000000000060000006a00720600,.s 0x8000801090049000004000c000002001400400000000204080000003a01060006,.s 0x10002000102020012010004020022011a040000120010015000280020003a00100018,.s 0x100012000200020003090600280006000008000000010e00060000015001640401,.s 0x10102021200120003050400240114040800100010001c00200010011000080416,.a 0xb0814a06159051712036f034162578583742374837482 0x60000125 2 [0x14202010002469,0x140000189a],.s 0x1800080007025000230002040400260414000420001000040600220018210201ac0009]
def set18_54_16 : List Pair := (Classify.Pack.Term.reps18_54.drop 16).zip [.s 0x1020300000002022000020106011a0208001000100018002000100210001a0117,.s 0x10100010201090110030105040110010c002e002600800178001000b00430001e091c,.s 0x100100181010002000101010200800106002210200100013e092200380030018a0509,.s 0x1010001020103030001000002012a0016002e002600800168001000b00130000a011c,.s 0x5000000090008020803620002080601060020022000000108000000080602003e000b,.s 0x11001860001020302020004010c050e0004100600a00452083000880002012e011d,.s 0x12001840000000302210002000609020208000e00a009581030108002080000001a,.s 0x10202001208020002000404340012080400100010000000200010011000120017]
def set18_54_24 : List Pair := (Classify.Pack.Term.reps18_54.drop 24).zip [.s 0x300080103000b01440201016005140208002c052010000116002400100402023c010a,.s 0x1001100283012109070003000005020316000a301400a00230083000a0002800040113,.s 0x1020300000006022001060002031a020400100010001800200010021003080217,.s 0x8000b010001810008060518010428000804210143023104e000300094085802152122,.s 0x5000701010108009100620402002a000000420044012809ca04220218000a01a20115,.a 0xb081aa065790514713828354661523f52400123412340 0x60080346 2 [0x100000147b,0x1440001679,0x2c2000189a],.a 0xb081aa065790517723868243561325f51400123412340 0x20060127 1 [0x800001469],.s 0x8008901020042020100020c900100081000860800011009320488000a00a4001a]
def set18_54_32 : List Pair := (Classify.Pack.Term.reps18_54.drop 32).zip [.s 0x1000100141010100000900000000020400000000200022000c00000018103201200005,.s 0x201840083000310000002016408200906080001000132081c183000980118010e070e,.s 0x40002000c010000410245011401290209002001410409003d042000200439000d021a,.s 0xb0801020101200180010100480110000204020024097400d4006600a4005001700311,.s 0x801120210000101811000082401160208040c088600100108006200a00018016e010e,.s 0x1000000030001020200020032000400040104005401020008000201300188041d,.s 0x2000300000001000100000008004a000400040004005200020004000401480100001e,.s 0xa010001001000010020000000208001004000008420004000000a2100001840011]
def set18_54_40 : List Pair := (Classify.Pack.Term.reps18_54.drop 40).zip [.s 0x10000000430001000301020026000400040904014401120804000401580004071a,.s 0x800010009000a006800010502042000060008002000020198002001200102011a040e,.s 0x800010011014101061021090000260002080a01321000007a00240226016a0124060a,.a 0xb0a14a1958908478263460413f4520715230123512350 0x20040468 1 [0x800001569],.s 0x101000103020900200101046401000000013200640010004000200468001a000e0909,.s 0x801000102010001020103010601240006004201141000016c002400121178012e0704,.s 0x200080003050600020002000200000000012400000402000200320219,.s 0x20002000300020126000400020000000001220000010400020016011a]
def set18_54_48 : List Pair := (Classify.Pack.Term.reps18_54.drop 48).zip [.s 0x901050001000405120200000c00000000011600000102040002080116,.a 0xb0a14a156790417725344625880623f61300123512350 0x60040354 3 [0x1410200000278b,0x1410280000289a],.s 0x1110081000000230202000001080112000c040800a2008408080408119801120112,.a 0xb0a14a165790615713266358480523f52400123412340 0xc002012a 42 [0x12100a41000278b,0x20081600000289a],.s 0x100180080000800090302050a11080114002404201080010a08040002116200280613,.s 0x100180001200010100090001000004000600040080004e08200004001001020511,.s 0x2010000010104000401020002000000000036000000080102010e021f,.s 0x900010103014a002002230440010e0002023005320010004000200212001a003a051c]
def set18_54_56 : List Pair := (Classify.Pack.Term.reps18_54.drop 56).zip [.s 0x1010003010901440101000404320208040a000600300078003001860100020e001b,.s 0x100000400130003010600830844002a1202010008660200012800240016016a023a0816,.s 0x1000100040001000202430006010a000602200024001005000020000a0172003e0103,.s 0x89010801030042030301020c900100112c0482041001501008001a008a00300c10,.s 0x2000202080008009304020062000a080e04000000040000000024002205700022000c,.s 0x1010101120120010401830806012c0300022000160170015400640864005a000a0006,.s 0x100100020000101020802000601000004000200200152000408020158012c0009,.a 0xb0a17a165990814825367234560524f51300123412340 0xa0020000 11 [0xc2003040380000348b,0x31001030160809410004679]]
def set18_54_64 : List Pair := (Classify.Pack.Term.reps18_54.drop 64).zip [.s 0x20002010308000002410201000101400038040200000078020500000064043002190774,.s 0x10040100800030041000000040580000014040104007200060020000808780000091b,.s 0x110043010000210500090201200802080400200158010c0040054200000136070d,.s 0x10087040a11030040014300420486080a042401a410580900102000520012002e0808,.s 0x1000000040010100010301010808120002080000240120001000440046005a002e0513]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_54_0 : good 18 openCases18_54 set18_54_0 = true := by decide +kernel
  private theorem pass18_54_8 : good 18 openCases18_54 set18_54_8 = true := by decide +kernel
  private theorem pass18_54_16 : good 18 openCases18_54 set18_54_16 = true := by decide +kernel
  private theorem pass18_54_24 : good 18 openCases18_54 set18_54_24 = true := by decide +kernel
  private theorem pass18_54_32 : good 18 openCases18_54 set18_54_32 = true := by decide +kernel
  private theorem pass18_54_40 : good 18 openCases18_54 set18_54_40 = true := by decide +kernel
  private theorem pass18_54_48 : good 18 openCases18_54 set18_54_48 = true := by decide +kernel
  private theorem pass18_54_56 : good 18 openCases18_54 set18_54_56 = true := by decide +kernel
  private theorem pass18_54_64 : good 18 openCases18_54 set18_54_64 = true := by decide +kernel
end
def table18_54 := set18_54_0 ++ set18_54_8 ++ set18_54_16 ++ set18_54_24 ++ set18_54_32 ++ set18_54_40 ++ set18_54_48 ++ set18_54_56 ++ set18_54_64
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_54 : Eliminate 18 Classify.Pack.Term.reps18_54 openCases18_54 := by
  exact Audit.Short.finish table18_54 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_54_0 pass18_54_8) pass18_54_16) pass18_54_24) pass18_54_32) pass18_54_40) pass18_54_48) pass18_54_56) pass18_54_64) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_54 : List Nat := []
theorem final18_54 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_54 retained18_54 :=
  finish18 _ _ _ screened18_54 (by decide +kernel) K
end Audit.Short
namespace Classify.Site
open Classify.Twelve Classify.Pack.Term
theorem index18_24 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 0) : Pack.Match xs 18 reps18_24 :=
  by_index hp hu he Orchard.Stage.checked18_24 (by decide +kernel)
theorem index18_25 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 1) : Pack.Match xs 18 reps18_25 :=
  by_index hp hu he Orchard.Stage.checked18_25 (by decide +kernel)
theorem index18_26 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 2) : Pack.Match xs 18 reps18_26 :=
  by_index hp hu he Orchard.Stage.checked18_26 (by decide +kernel)
theorem index18_27 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 3) : Pack.Match xs 18 reps18_27 :=
  by_index hp hu he Orchard.Stage.checked18_27 (by decide +kernel)
theorem index18_28 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 4) : Pack.Match xs 18 reps18_28 :=
  by_index hp hu he Orchard.Stage.checked18_28 (by decide +kernel)
theorem index18_29 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 5) : Pack.Match xs 18 reps18_29 :=
  by_index hp hu he Orchard.Stage.checked18_29 (by decide +kernel)
theorem index18_30 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 6) : Pack.Match xs 18 reps18_30 :=
  by_index hp hu he Orchard.Stage.checked18_30 (by decide +kernel)
theorem index18_31 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 7) : Pack.Match xs 18 reps18_31 :=
  by_index hp hu he Orchard.Stage.checked18_31 (by decide +kernel)
theorem index18_50 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 8) : Pack.Match xs 18 reps18_50 :=
  by_index hp hu he Orchard.Stage.checked18_50 (by decide +kernel)
theorem index18_51 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 9) : Pack.Match xs 18 reps18_51 :=
  by_index hp hu he Orchard.Stage.checked18_51 (by decide +kernel)
theorem index18_52 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 10) : Pack.Match xs 18 reps18_52 :=
  by_index hp hu he Orchard.Stage.checked18_52 (by decide +kernel)
theorem index18_53 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 11) : Pack.Match xs 18 reps18_53 :=
  by_index hp hu he Orchard.Stage.checked18_53 (by decide +kernel)
theorem index18_54 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 12) : Pack.Match xs 18 reps18_54 :=
  by_index hp hu he Orchard.Stage.checked18_54 (by decide +kernel)
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem group18_B3 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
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
    (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 13 ∧
      ∀ i j : V, i < j → ((0x1360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c02020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e01010200000581638040408000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
    False := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he⟩ := code
  have h : Survives p 18 [] := by
    have range : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result np shape size (index18_24 hp hu he) valid18_24 (Audit.Short.final18_24 K) (by decide +kernel)
    · exact result np shape size (index18_25 hp hu he) valid18_25 (Audit.Short.final18_25 K) (by decide +kernel)
    · exact result np shape size (index18_26 hp hu he) valid18_26 (Audit.Short.final18_26 K) (by decide +kernel)
    · exact result np shape size (index18_27 hp hu he) valid18_27 (Audit.Short.final18_27 K) (by decide +kernel)
    · exact result np shape size (index18_28 hp hu he) valid18_28 (Audit.Short.final18_28 K) (by decide +kernel)
    · exact result np shape size (index18_29 hp hu he) valid18_29 (Audit.Short.final18_29 K) (by decide +kernel)
    · exact result np shape size (index18_30 hp hu he) valid18_30 (Audit.Short.final18_30 K) (by decide +kernel)
    · exact result np shape size (index18_31 hp hu he) valid18_31 (Audit.Short.final18_31 K) (by decide +kernel)
    · exact result np shape size (index18_50 hp hu he) valid18_50 (Audit.Short.final18_50 K) (by decide +kernel)
    · exact result np shape size (index18_51 hp hu he) valid18_51 (Audit.Short.final18_51 K) (by decide +kernel)
    · exact result np shape size (index18_52 hp hu he) valid18_52 (Audit.Short.final18_52 K) (by decide +kernel)
    · exact result np shape size (index18_53 hp hu he) valid18_53 (Audit.Short.final18_53 K) (by decide +kernel)
    · exact result np shape size (index18_54 hp hu he) valid18_54 (Audit.Short.final18_54 K) (by decide +kernel)
  obtain ⟨k,hk,_⟩ := h
  contradiction
end Classify.Site

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H2_R1.H3 :=
  Classify.Site.group18_B3 ℝ
