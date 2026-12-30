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
  -- Level 18, row 5801, extra triple (0, 7, 11)
  (0x7b,(0x89a69b4784563ab36835726725a24b17915b14a123058034029016,0xb1524a142590217231677358480536f56400163416340,0x20000000,1,[])),
  -- Level 18, row 6418, extra triple (0, 9, 11)
  (0x9b,(0x8ab79a57856a48936735934b27b24623816914712506804502a013,0xb2734916358062371436624a5f4501f51200132a132a0,0x101810000,1,[0x404181420806102050801402189410806489,0x80430e421070186110c5088624b820c0e184610850106081420552104150c0040401401180e08803043120211c411412578,0x2210a200c408861a2420c121840408208860820204a208aa0084100220a010c0c8ab])),
  -- Level 18, row 6471, extra triple (0, 9, 11)
  (0x9b,(0x8ab78959a56746837b35834927a24b23616914712506a045028013,0xb2437a0627916347145662384f4501512830132813280,0x40000000,2,[0x140000159a]))]

def keys : List Nat := cases.map (fun r => r.2.1)

set_option maxHeartbeats 6000000 in
theorem accepted : cases.all checked = true := by decide +kernel

theorem rejected {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (an : Aniso K)
    (k : Nat) (hk : k ∈ keys) (p : I → V K)
    (hf : Full p (Classify.Keys.row 18 k)) : False :=
  batch an accepted k hk p hf

end Audit.Forced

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
    (cov : R.all (fun k => (retained ++ Forced.keys).contains k) = true)
    (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 keys retained := by
  intro k hk p hp
  have hyp := hp.1
  have h₀ := h k hk K orderedSign p hyp
  have hh := List.contains_iff_mem.mp (List.all_eq_true.mp cov k h₀)
  rcases (List.mem_append.mp hh).symm with ht|hh
  · exact False.elim (Forced.rejected Audit.Short.aniso k ht p hp)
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
def graph18_37 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(1,10),(1,11),(2,8),(3,9),(4,9),(5,9),(6,10),(8,11)],[8,2,9,0,1,6,7,10,11,3,4,5],1406316,12)
end Orchard.Orbit
namespace Orchard.Stage
def s18_37_0 : List Triple := Classify.Keys.row 4 0x8938a478568
def s18_37_1 : List Triple := Classify.Keys.row 7 0x8938a458678016025034
def s18_37_2 : List Triple := Classify.Keys.row 7 0x8938a458678015026034
def s18_37_3 : List Triple := Classify.Keys.row 7 0x8938a458678015024036
def s18_37_4 : List Triple := Classify.Keys.row 7 0x8938a458678015023046
def s18_37_5 : List Triple := Classify.Keys.row 7 0x8938a458678013025046
def s18_37_6 : List Triple := Classify.Keys.row 7 0x8938a458678012035046
def s18_37_7 : List Triple := Classify.Keys.row 7 0x8936845878a016025034
def s18_37_8 : List Triple := Classify.Keys.row 7 0x8936845878a015026034
def s18_37_9 : List Triple := Classify.Keys.row 7 0x8936845878a015023046
def s18_37_10 : List Triple := Classify.Keys.row 7 0x8936845878a013025046
def s18_37_11 : List Triple := Classify.Keys.row 7 0x8936845878a012035046
def s18_37_12 : List Triple := Classify.Keys.row 7 0x6838a458789019025034
def s18_37_13 : List Triple := Classify.Keys.row 7 0x6838a458789015029034
def s18_37_14 : List Triple := Classify.Keys.row 4 0x5838a478689
def s18_37_15 : List Triple := Classify.Keys.row 4 0x8938a458678
def s18_37_16 : List Triple := Classify.Keys.row 4 0x8936845878a
def s18_37_17 : List Triple := Classify.Keys.row 4 0x6838a458789
def s18_37_18 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_37_0 : List (List Triple) := [s18_37_1,s18_37_2,s18_37_3,s18_37_4,s18_37_5,s18_37_6]
private def maps18_37_0 : List Nat := [946151867466211566992829672849413,946151871999683390547705184124933,946151867466211566992829672849412,946151871999683390547705184124932,946151867466211566992829672849411,946151867466211566992829672849410,946151867466211566992829672849409,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_37_1 : List (List Triple) := [s18_37_7,s18_37_8,s18_37_9,s18_37_10,s18_37_11]
private def maps18_37_1 : List Nat := [946151867466211566992829672849412,946151871999683390547705184124932,946151867466211566992829672849411,946151871999683390547705184124931,946151867466211566992829672849410,946151867466211566992829672849409,946151871999683390547705184124930,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_37_2 : List (List Triple) := [s18_37_12,s18_37_13]
private def maps18_37_2 : List Nat := [946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_37_3 : List (List Triple) := [s18_37_0,s18_37_15,s18_37_16,s18_37_17,s18_37_14]
private def maps18_37_3 : List Nat := [84148303276481491657202164727809,84148303276481491657202164727811,84148303276481491657202164727808,84148303276481491657202164727812,84148298743009668102326653452288,946151862366055765493594722664452,84148298743009668102326653452292,946151866899527589048455134445572,84148302993139502685022445273089,84148302993139502685022445273091,84148302993139502685022445273088,84148302993139502685022445273092,84148298176325690157952115048448,946151862649397754465789541613572,84148298176325690157952115048452,946151867466211566992829672849412,84148293926195855575286522216449,84148293926195855575286522216451,84148293926195855575286522216448,84148293926195855575286522216452,84148293642853866603091703267328,946151871716341401575525464670212,84148293642853866603091703267332,946151871999683390547705184124932,84148293926195855575286522216450,946151862649397754465789541613571,84148302993139502685022445273090,946151871716341401575525464670211,84148303276481491657202164727810,946151867466211566992829672849411,946151862649397754465789541613570,946151862649397754465789541613569,946151871716341401575525464670210,946151871716341401575525464670209,946151867466211566992829672849410,946151862366055765493594722664448,946151866899527589048455134445568,946151862649397754465789541613568,946151871716341401575525464670208,946151867466211566992829672849409,946151867466211566992829672849408,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_37_0 : allSteps graph18_37.1 kids18_37_0 (starPaths graph18_37.1 s18_37_15 0xba9876543210 8) maps18_37_0 = true := by decide +kernel
  theorem branch18_37_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_37_0, Remainder graph18_37.1 B m keys) :
      Remainder graph18_37.1 s18_37_15 m keys :=
    reduce 0xba9876543210 8 maps18_37_0 pass18_37_0 h
  private theorem pass18_37_1 : allSteps graph18_37.1 kids18_37_1 (starPaths graph18_37.1 s18_37_16 0xba9876543210 8) maps18_37_1 = true := by decide +kernel
  theorem branch18_37_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_37_1, Remainder graph18_37.1 B m keys) :
      Remainder graph18_37.1 s18_37_16 m keys :=
    reduce 0xba9876543210 8 maps18_37_1 pass18_37_1 h
  private theorem pass18_37_2 : allSteps graph18_37.1 kids18_37_2 (starPaths graph18_37.1 s18_37_17 0xba9876543210 8) maps18_37_2 = true := by decide +kernel
  theorem branch18_37_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_37_2, Remainder graph18_37.1 B m keys) :
      Remainder graph18_37.1 s18_37_17 m keys :=
    reduce 0xba9876543210 8 maps18_37_2 pass18_37_2 h
  private theorem pass18_37_3LL : allSteps graph18_37.1 kids18_37_3 (List.take 10 (List.take 21 (starPaths graph18_37.1 s18_37_18 0xba9765432108 8))) (List.take 10 (List.take 21 maps18_37_3)) = true := by decide +kernel
  private theorem pass18_37_3LR : allSteps graph18_37.1 kids18_37_3 (List.drop 10 (List.take 21 (starPaths graph18_37.1 s18_37_18 0xba9765432108 8))) (List.drop 10 (List.take 21 maps18_37_3)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_37_3L : allSteps graph18_37.1 kids18_37_3 (List.take 21 (starPaths graph18_37.1 s18_37_18 0xba9765432108 8)) (List.take 21 maps18_37_3) = true := divide 10 pass18_37_3LL pass18_37_3LR
  private theorem pass18_37_3RL : allSteps graph18_37.1 kids18_37_3 (List.take 10 (List.drop 21 (starPaths graph18_37.1 s18_37_18 0xba9765432108 8))) (List.take 10 (List.drop 21 maps18_37_3)) = true := by decide +kernel
  private theorem pass18_37_3RR : allSteps graph18_37.1 kids18_37_3 (List.drop 10 (List.drop 21 (starPaths graph18_37.1 s18_37_18 0xba9765432108 8))) (List.drop 10 (List.drop 21 maps18_37_3)) = true := by decide +kernel
  private theorem pass18_37_3R : allSteps graph18_37.1 kids18_37_3 (List.drop 21 (starPaths graph18_37.1 s18_37_18 0xba9765432108 8)) (List.drop 21 maps18_37_3) = true := divide 10 pass18_37_3RL pass18_37_3RR
  private theorem pass18_37_3 : allSteps graph18_37.1 kids18_37_3 (starPaths graph18_37.1 s18_37_18 0xba9765432108 8) maps18_37_3 = true := divide 21 pass18_37_3L pass18_37_3R
  theorem branch18_37_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_37_3, Remainder graph18_37.1 B m keys) :
      Remainder graph18_37.1 s18_37_18 m keys :=
    reduce 0xba9765432108 8 maps18_37_3 pass18_37_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_37 : List Nat := [0x9ab68957a47845b38a37b35627926b24a167134125058046023019,0x9ab78956b48a46737a35834b27b26925a157136124068045023019,0x9ab78957b48a46737a36b35826925a24b156134127068045023019,0x9ab78967b48a45736835a34b27a26925b156137124058046023019,0x9ab78956b48a45737a36834b27b26925a167135124058046023019,0x9ab78956b48a45737b36835a27a26924b167134125058046023019,0x9ab78958a47a46b36735b34827b25623a169157124068045029013,0x9ab78958a47a46b37b35634826725b23a169157124068045029013,0x9ab78956b48a46737a35834b27b25a236169157124068045029013,0x9ab78956b48a47b37a35834626725a23b169157124068045029013,0x9ab78956b48a47b37a36834526725a23b169157124058046029013,0x9ab78967b48a45b36835a34727a25623b169157124058046029013,0x9ab78956748a45b37b36835a27a26b234169147125058046029013,0x9ab78957a56b48a37b36834526724b23a169147125058046029013,0x9ab78956748a47b37a36835b26b25a234169145127058046029013,0x9ab78967b57a48a36835b34725624b23a169145127058046029013,0x9ab68967b47845a38a35734b27a25b236179156124058046029013,0x9ab68967b48a45737835a34b27a25b236179156124058046029013,0x9ab68957a48a47b37836b34526725b23a179156124058046029013,0x9ab78a68947b45a36b35734826725b23a179156124058046029013,0x9ab68957b47845a38a36734b27a26b235179156124058046029013,0x9ab78a68947b45a36735b34826b25723a179156124058046029013,0x9ab68967b57a47838a35634b25b24a237179145126058046029013,0x9ab68967b57a48a37835634b25b24723a179145126058046029013,0x9ab68957a56b47838a36734b27b24a235179145126058046029013,0x9ab78a68956b47b36735a34825724a23b179145126058046029013,0x9ab68956748a47b37836b35a27a25b234179145126058046029013,0x9ab78a68956747b36b35a34825b24a237179145126058046029013,0x9ab68956748a47b37836b35a27a25b246179145123058034029016,0x9ab68957b48a46737836b35a27a25624b179145123058034029016,0x9ab68957a47846b38a36735b27b25624a179145123058034029016,0x9ab68957a47846b38a37b35626725b24a179145123058034029016,0x89a7ab69b47845a36835734b26725b23a179156124058046029013,0x89a7ab69b47845b36835734a26725a23b179156124058046029013,0x89a7ab69b56747836835a34b25b24a237179145126058046029013,0x89a7ab69b56747836835b34a25a24b237179145126058046029013,0x9ab78957a48a46b36835b34727b25623a167145129069058024013,0x9ab78957b48a46b36835a34727a25623b167145129069058024013,0x9ab78956b48a47b37a36834526725a23b157146129069058024013,0x9ab78967b48a45b36835a34727a25623b157146129069058024013,0x9ab78957a48a46b37b36834526725b23a156147129069058024013,0x9ab78957b48a46b37a36834526725a23b156147129069058024013,0x9ab78956b47a46838a35734b27b25a236167145129069058024013,0x9ab78957b47a46838a35634b26b25a237167145129069058024013,0x9ab78957b46845a38a36734b27a26b235156147129069058024013,0x9ab78967b46845a38a35734b27a25b236156147129069058024013,0x89a79b5ab47846b36835734a27a25623b167145129069058024013,0x89a79b67846b45a3ab35734827a25b236156147129069058024013,0x89a67b57a47845b3ab36829b25624a237179146135069058034012,0x89a57a56b4ab47837b36829b26724523a179146135069058034012,0x89a67856b47b45a3ab35734829b27a236179146125069058024013,0x89a67856b4ab45737b35a34829b27a236179146125069058024013,0x89a7ab56b47845a36835734b29b26723a179146125069058024013,0x89a5ab56747846b37b36834a29b27a235179145126069058024013,0x89a5ab56747b46837836b34a29b27a235179145126069058024013,0x89a7ab56747846b36835b34a29b25a237179145126069058024013,0x9ab67958a47845b37b36834a27a26b235157146129089056024013,0x9ab78a67947b45836835b34a26b25a237157146129089056024013,0x9ab67958a56b47837a36834b27b24a235157146129089045026013,0x9ab67958a56b47837b36834a27a24b235157146129089045026013,0x9ab67956848a47b37836b35a27a25b234157146129089045026013,0x9ab78a67956847b36b35a34825b24a237157146129089045026013,0x9ab67958a47846b37a36835b27b25624a157134129089045023016,0x9ab67956848a47b37836b35a27a25b246157134129089045023016,0x79a69b5784ab46838a35b34727b25a236167145129089056024013,0x79a69b6784ab45838a35b34727b25a236157146129089056024013,0x79a69b67848a45b3ab35834727b25a236157146129089056024013,0x79a69b58a4ab47837b36834526725b23a157146129089056024013,0x9ab67857a46b45838a37b27925b24a236169147135089056034012,0x9ab67b57848a45b37a36827925a24623b169147135089056034012,0x9ab67857a48a45b37b35834627926b23a169147125089056024013,0x9ab78a57b46845a36735834b27926b23a169147125089056024013,0x9ab67858a47a46b37b35634827925b23a169157124089045026013,0x9ab67b58a47a46837835634b27925b23a169157124089045026013,0x9ab67856b48a47b37a35834627925a23b169157124089045026013,0x9ab78a56b47b46836735834a27925a23b169157124089045026013,0x79b67858a47a46b3ab35634829a25b237169157124089045026013,0x79b67857a48a46b3ab35834729a25b236169145127089056024013,0x79b67858a47a46b3ab35734829a25b236169145127089056024013,0x79b67857a48a45b3ab35834629a26b237169147125089056024013,0x79b78a5684ab46736b35a34829a25b237169157124089045026013,0x79b67857a4ab45838a36b29a25b246237169147135089056034012,0x79b67857a4ab45838a35b34629a26b237169147125089056024013,0x79b5ab57848a46b37a36829a26724523b169147135089056034012,0x79b5ab57848a46b37a36834529a26723b169147125089056024013,0x79b78a5ab46b45836835734a29a26723b169147125089056024013,0x79b5ab57848a46737a36834b29a26b235169145127089056024013,0x79b5ab57847a46838a36734b29a26b235169145127089056024013,0x79a5ab57848a46b37b36829b26724523a169147135089056034012,0x79a5ab57848a46b37b36834529b26723a169147125089056024013,0x79a58a57b4ab46837836b29b26724523a169147135089056034012,0x79a58a57b4ab46837836b34529b26723a169147125089056024013,0x79a6785ab46b45838a37b29b25724a236169147135089056034012,0x79a67b58a46845b3ab37829b25724a236169147135089056034012,0x79a67b5784ab46838a35b34729b25a236169145127089056024013,0x79a67857b4ab45838a36b29b25a246237169147135089056034012,0x79a67857b48a46b3ab35834729b25a236169145127089056024013,0x79a67b57848a45b3ab36829b25a246237169147135089056034012,0x9ab67b57848a45b37a36826925a24723b179146135089056034012,0x9ab67b58a47845b37a36826925724a23b179146135089056034012,0x9ab67857a47b45838a36b26925b24a237179146135089056034012,0x9ab67857b47a45838a36b26925a24b237179146135089056034012,0x9ab57856b47a46838a36734b27b26925a179135124089045023016,0x9ab57856b48a46737a36834b27b26925a179135124089045023016,0x9ab58a56747846b37b36834a27a26925b179135124089045023016,0x9ab58a56747b46837836b34a27a26925b179135124089045023016,0x9ab67857a48a45b36b35834727b26923a179146125089056024013,0x9ab67858a47a45b36b35734827b26923a179146125089056024013,0x9ab67b57848a45b36835a34727a26923b179146125089056024013,0x9ab67b58a47845b36835734a27a26923b179146125089056024013,0x78a69b5ab47b46836735834a29a25723b179145126089056024013,0x78a69b5ab47b46836735834a29a25723b179156124089045026013,0x69b6785ab48a47b37a35834629a25723b179145126089056024013,0x69b6785ab48a47b37a35834629a25723b179156124089045026013,0x69b58a57b4ab47837a36829a26724523b179146135089056034012,0x69b5ab57848a47b37a36829a26724523b179146135089056034012,0x69b58a57b4ab47837a36834529a26723b179146125089056024013,0x69b5ab57848a47b37a36834529a26723b179146125089056024013,0x78a69b57b4ab45836835a34729a26723b179146125089056024013,0x7ab69b57848a45b36835a34729a26723b179146125089056024013,0x78a69b5ab47b45836835734a29a26723b179146125089056024013,0x7ab69b58a47845b36835734a29a26723b179146125089056024013,0x69b6785ab47a45838a37b29a25724b236179146135089056034012,0x7ab69b57848a46736835a34b29a25b237179145126089056024013,0x7ab69b57848a46736835a34b29a25b237179156124089045026013,0x69b67857a48a47b3ab35834629a25b237179145126089056024013,0x69b67857a48a47b3ab35834629a25b237179156124089045026013,0x69b67857a4ab45838a37b29a25b247236179146135089056034012,0x69b6785ab48a45737a35834b29a27b236179146125089056024013,0x69b5ab57848a46737a36834b29a27b235179145126089056024013,0x69b5ab57848a46737a36834b29a27b235179156124089045026013,0x69b6785ab47a45838a35734b29a27b236179146125089056024013,0x69b5ab57847a46838a36734b29a27b235179145126089056024013,0x69b5ab57847a46838a36734b29a27b235179156124089045026013,0x69b67858a4ab45737a35b34829a27b236179146125089056024013,0x69b67857a4ab45838a35b34729a27b236179146125089056024013,0x69b67858a47a45b3ab35734829a27b236179146125089056024013,0x69b67857a48a45b3ab35834729a27b236179146125089056024013]
theorem sub18_37 : reps18_37 ⊆ reps18_37 := fun _ h => h
private def u18_37_0x0 := Classify.Keys.row 5 0x08938a47856829a
private def u18_37_0x0x0 := Classify.Keys.row 6 0x08938a47856829a169
private def u18_37_0x0x1 := Classify.Keys.row 6 0x08938a47856829a179
private def u18_37_0x0x1x0 := Classify.Keys.row 7 0x08938a47856829a17969b
private def u18_37_0x1 := Classify.Keys.row 5 0x08938a47856879a
private def u18_37_0x1x0 := Classify.Keys.row 6 0x08938a47856879a129
private def u18_37_0x1x1 := Classify.Keys.row 6 0x08938a47856879a169
private def u18_37_0x2 := Classify.Keys.row 5 0x08938a4785689ab
private def u18_37_0x2x0 := Classify.Keys.row 6 0x08938a4785689ab24a
private def u18_37_0x2x1 := Classify.Keys.row 6 0x08938a4785689ab45a
private def u18_37_14x0 := Classify.Keys.row 5 0x05838a478689019
private def u18_37_14x0x0 := Classify.Keys.row 6 0x05838a478689019023
private def u18_37_14x0x1 := Classify.Keys.row 6 0x05838a478689019034
private def u18_37_14x0x2 := Classify.Keys.row 6 0x05838a478689019036
private def u18_37_14x1 := Classify.Keys.row 5 0x05838a478689029
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_37_0x0x0 : Remainder graph18_37.1 u18_37_0x0x0 18 reps18_37 :=
    close reps18_37 [x57,x43,x49,x58,x0,x5,x1,x2,x3,x11,x12,x13,x14,x24,x32,x39,x51,x21,x22,x23,x30,x31] [946151862649397754465789541613651, 946151867466211566992829672849495, 946151862649397754465789541613652, 946151862649397754465789541613654] sub18_37 (by decide +kernel)
  private theorem end18_37_0x0x1x0 : Remainder graph18_37.1 u18_37_0x0x1x0 18 reps18_37 :=
    close reps18_37 [x58,x65,x43,x0,x5,x1,x2,x3,x15,x11,x12,x13,x51,x24,x32,x59,x25,x33,x29,x37,x21,x22,x30] [946151862366055765493594722664562, 946151862649397754465789541613683, 946151867466211566992829672849541, 946151867466211566992829672849540, 946151862649397754465789541613698, 946151862366055765493594722664564, 946151862649397754465789541613697, 946151862649397754465789541613685, 84148298176325690157952115048481, 84148298176325690157952115048483, 84148298176325690157952115048480, 84148298176325690157952115048482, 946151862649397754465789541613692, 946151862366055765493594722664569, 946151862649397754465789541613691, 946151862649397754465789541613687] sub18_37 (by decide +kernel)
  private theorem end18_37_0x0x1 : Remainder graph18_37.1 u18_37_0x0x1 18 reps18_37 := by
    apply split_at [x53]
    have h : ends graph18_37.1 u18_37_0x0x1 [x53] = [u18_37_0x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_37_0x0x1x0,(by simp)⟩
  private theorem end18_37_0x0 : Remainder graph18_37.1 u18_37_0x0 18 reps18_37 := by
    apply split_at [x18]
    have h : ends graph18_37.1 u18_37_0x0 [x18] = [u18_37_0x0x0,u18_37_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_37_0x0x0,List.forall_mem_cons.mpr ⟨end18_37_0x0x1,(by simp)⟩⟩
  private theorem end18_37_0x1x0 : Remainder graph18_37.1 u18_37_0x1x0 18 reps18_37 :=
    close reps18_37 [x53,x28,x43,x49,x0,x1,x2,x3,x4,x16,x12,x13,x14,x25,x33,x46,x51,x21,x22,x23,x24,x30,x31] [946151867466211566992829672849472, 84148293642853866603091703267382, 84148298176325690157952115048501, 946151862366055765493594722664515, 84148298176325690157952115048503, 84148298176325690157952115048500, 84148298176325690157952115048496, 84148298176325690157952115048497] sub18_37 (by decide +kernel)
  private theorem end18_37_0x1x1 : Remainder graph18_37.1 u18_37_0x1x1 18 reps18_37 :=
    close reps18_37 [x64,x43,x49,x65,x0,x5,x2,x3,x4,x16,x12,x13,x14,x51,x32,x39,x55,x33,x46,x59,x30,x31] [946151866899527589048455134445658, 946151862649397754465789541613665, 946151867466211566992829672849502, 946151866899527589048455134445659, 946151866899527589048455134445661, 946151862649397754465789541613656, 84148298176325690157952115048494, 946151862649397754465789541613657] sub18_37 (by decide +kernel)
  private theorem end18_37_0x1 : Remainder graph18_37.1 u18_37_0x1 18 reps18_37 := by
    apply split_at [x18]
    have h : ends graph18_37.1 u18_37_0x1 [x18] = [u18_37_0x1x0,u18_37_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_37_0x1x0,List.forall_mem_cons.mpr ⟨end18_37_0x1x1,(by simp)⟩⟩
  private theorem end18_37_0x2x0 : Remainder graph18_37.1 u18_37_0x2x0 18 reps18_37 :=
    close reps18_37 [x49,x18,x27,x53,x3,x0,x1,x2,x4,x44,x13,x30,x38,x29,x37,x50,x55,x11,x12,x14,x15,x21,x32] [946151862366055765493594722664506, 946151862366055765493594722664510, 946151866899527589048455134445641, 946151862649397754465789541613637, 946151862649397754465789541613671, 946151862366055765493594722664547, 946151867466211566992829672849510, 946151862649397754465789541613666] sub18_37 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_37_0x2x1 : Remainder graph18_37.1 u18_37_0x2x1 18 reps18_37 :=
    close reps18_37 [x58,x18,x53,x57,x3,x4,x0,x2,x5,x44,x13,x30,x39,x50,x14,x31,x46,x37,x55,x59,x12,x32] [946151871716341401575525464670268, 946151862366055765493594722664504, 946151871716341401575525464670271, 946151862366055765493594722664507, 946151862366055765493594722664557, 946151866899527589048455134445673, 946151862366055765493594722664552, 946151862649397754465789541613676] sub18_37 (by decide +kernel)
  private theorem end18_37_0x2 : Remainder graph18_37.1 u18_37_0x2 18 reps18_37 := by
    apply split_at [x43]
    have h : ends graph18_37.1 u18_37_0x2 [x43] = [u18_37_0x2x0,u18_37_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_37_0x2x0,List.forall_mem_cons.mpr ⟨end18_37_0x2x1,(by simp)⟩⟩
  theorem end18_37_0 : Remainder graph18_37.1 s18_37_0 18 reps18_37 := by
    apply split_at [x63]
    have h : ends graph18_37.1 s18_37_0 [x63] = [u18_37_0x0,u18_37_0x1,u18_37_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_37_0x0,List.forall_mem_cons.mpr ⟨end18_37_0x1,List.forall_mem_cons.mpr ⟨end18_37_0x2,(by simp)⟩⟩⟩
  theorem end18_37_1 : Remainder graph18_37.1 s18_37_1 18 reps18_37 :=
    close reps18_37 [x13,x12,x14,x18,x32,x21,x33,x39,x43,x45] [] sub18_37 (by decide +kernel)
  theorem end18_37_2 : Remainder graph18_37.1 s18_37_2 18 reps18_37 :=
    close reps18_37 [x39,x12,x13,x15,x18,x31,x32,x21,x33,x43,x22,x40,x45,x49,x23,x46,x53,x63,x27,x57] [946151862649397754465789541613694, 946151862649397754465789541613681, 84148293642853866603091703267378, 84148298176325690157952115048499, 946151862649397754465789541613642, 84148293642853866603091703267375, 946151862366055765493594722664520, 946151862366055765493594722664524] sub18_37 (by decide +kernel)
  theorem end18_37_3 : Remainder graph18_37.1 s18_37_3 18 reps18_37 :=
    close reps18_37 [x39,x12,x13,x15,x18,x11,x30,x31,x21,x33,x43,x45,x49,x53,x63,x57,x25] [946151862366055765493594722664582, 946151862366055765493594722664584, 946151862366055765493594722664555, 946151862366055765493594722664526] sub18_37 (by decide +kernel)
  theorem end18_37_4 : Remainder graph18_37.1 s18_37_4 18 reps18_37 :=
    close reps18_37 [x12,x13,x15,x18,x11,x30,x31,x32,x33,x43,x22,x40,x45,x49,x23,x46,x53,x24,x63,x27,x57,x25] [946151862649397754465789541613693, 946151862649397754465789541613680, 946151862649397754465789541613664, 946151862649397754465789541613645, 946151862649397754465789541613696, 946151862649397754465789541613705, 946151862649397754465789541613674, 946151862649397754465789541613634, 946151862649397754465789541613638, 946151862649397754465789541613647] sub18_37 (by decide +kernel)
  theorem end18_37_5 : Remainder graph18_37.1 s18_37_5 18 reps18_37 :=
    close reps18_37 [x13,x14,x15,x18,x30,x31,x32,x21,x43,x45,x49,x53,x24,x63,x57,x25] [946151867466211566992829672849539, 946151867466211566992829672849543, 946151867466211566992829672849490, 946151867466211566992829672849473] sub18_37 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_37_6 : Remainder graph18_37.1 s18_37_6 18 reps18_37 :=
    close reps18_37 [x13,x12,x14,x15,x18,x32,x21,x33,x43,x22,x40,x45,x49,x23,x46,x53,x63,x27,x57] [946151867466211566992829672849535, 946151867466211566992829672849530, 946151867466211566992829672849509, 946151867466211566992829672849508, 946151867466211566992829672849476, 946151867466211566992829672849500, 946151867466211566992829672849503, 946151867466211566992829672849489] sub18_37 (by decide +kernel)
  theorem end18_37_7 : Remainder graph18_37.1 s18_37_7 18 reps18_37 :=
    close reps18_37 [x13,x12,x14,x18,x36,x21,x33,x39,x43,x45,x49] [] sub18_37 (by decide +kernel)
  theorem end18_37_8 : Remainder graph18_37.1 s18_37_8 18 reps18_37 :=
    close reps18_37 [x12,x13,x15,x18,x31,x36,x21,x33,x39,x43,x22,x40,x45,x49,x23,x53,x63,x27,x57] [946151862649397754465789541613679, 946151862649397754465789541613643, 946151862366055765493594722664528, 946151862366055765493594722664509] sub18_37 (by decide +kernel)
  theorem end18_37_9 : Remainder graph18_37.1 s18_37_9 18 reps18_37 :=
    close reps18_37 [x12,x13,x15,x18,x11,x30,x31,x36,x33,x43,x22,x40,x45,x49,x23,x46,x53,x24,x63,x27] [946151862649397754465789541613678, 946151862649397754465789541613639] sub18_37 (by decide +kernel)
  theorem end18_37_10 : Remainder graph18_37.1 s18_37_10 18 reps18_37 :=
    close reps18_37 [x13,x14,x15,x18,x30,x31,x36,x21,x33,x43,x22,x40,x45,x49,x46,x53,x24,x51,x63,x57] [946151867466211566992829672849528, 946151867466211566992829672849526, 946151867466211566992829672849493, 946151867466211566992829672849465] sub18_37 (by decide +kernel)
  theorem end18_37_11 : Remainder graph18_37.1 s18_37_11 18 reps18_37 :=
    close reps18_37 [x12,x13,x14,x15,x18,x36,x21,x33,x43,x22,x40,x45,x49] [] sub18_37 (by decide +kernel)
  theorem end18_37_12 : Remainder graph18_37.1 s18_37_12 18 reps18_37 :=
    close reps18_37 [x63,x27,x53,x12,x13,x14,x11,x15,x31,x21,x32,x33,x43,x22,x39,x40,x49,x45,x24,x25] [84148293642853866603091703267347, 84148298176325690157952115048475, 84148293642853866603091703267349, 84148298176325690157952115048473, 946151862649397754465789541613569, 946151862649397754465789541613570] sub18_37 (by decide +kernel)
  theorem end18_37_13 : Remainder graph18_37.1 s18_37_13 18 reps18_37 :=
    close reps18_37 [x18,x63,x12,x13,x31,x21,x32,x33,x43,x39,x49,x23,x45,x46,x24,x25] [946151862649397754465789541613577, 946151862649397754465789541613576, 946151862366055765493594722664455, 946151862366055765493594722664454] sub18_37 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_37_14x0x0 : Remainder graph18_37.1 u18_37_14x0x0 18 reps18_37 :=
    close reps18_37 [x3,x63,x27,x57,x12,x11,x13,x14,x15,x30,x31,x32,x33,x28,x43,x49,x58,x22,x23,x24,x38,x45,x46,x51] [84148298176325690157952115048462, 84148298176325690157952115048458, 84148298176325690157952115048489, 84148293642853866603091703267371, 84148298176325690157952115048486, 84148293642853866603091703267370, 946151871999683390547705184124928, 84148298176325690157952115048452] sub18_37 (by decide +kernel)
  private theorem end18_37_14x0x1 : Remainder graph18_37.1 u18_37_14x0x1 18 reps18_37 :=
    close reps18_37 [x5,x63,x57,x64,x12,x13,x14,x15,x16,x31,x32,x33,x37,x43,x38,x39,x44,x49,x58,x65,x45,x46,x50,x51] [84148298176325690157952115048459, 84148298176325690157952115048460, 84148293642853866603091703267373, 84148298176325690157952115048487, 84148298176325690157952115048485, 84148293642853866603091703267372, 84148298176325690157952115048451, 84148298176325690157952115048453] sub18_37 (by decide +kernel)
  private theorem end18_37_14x0x2 : Remainder graph18_37.1 u18_37_14x0x2 18 reps18_37 :=
    close reps18_37 [x3,x63,x57,x64,x12,x15,x13,x14,x16,x30,x31,x33,x37,x39,x45,x51,x55,x43,x49] [84148298176325690157952115048463, 84148298176325690157952115048461, 84148298176325690157952115048488, 84148298176325690157952115048484] sub18_37 (by decide +kernel)
  private theorem end18_37_14x0 : Remainder graph18_37.1 u18_37_14x0 18 reps18_37 := by
    apply split_at [x2]
    have h : ends graph18_37.1 u18_37_14x0 [x2] = [u18_37_14x0x0,u18_37_14x0x1,u18_37_14x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_37_14x0x0,List.forall_mem_cons.mpr ⟨end18_37_14x0x1,List.forall_mem_cons.mpr ⟨end18_37_14x0x2,(by simp)⟩⟩⟩
  private theorem end18_37_14x1 : Remainder graph18_37.1 u18_37_14x1 18 reps18_37 :=
    close reps18_37 [x18,x0,x2,x3,x63,x28,x43,x49,x11,x12,x13,x14,x21,x22,x23,x24,x25,x30,x31,x32,x33,x38,x39,x45,x46,x51] [946151871999683390547705184124952, 946151871999683390547705184124950, 946151871999683390547705184124948, 946151871999683390547705184124944, 946151871716341401575525464670226, 946151871716341401575525464670231, 946151871716341401575525464670225, 946151871716341401575525464670234, 946151871999683390547705184124958, 946151871999683390547705184124959, 946151871716341401575525464670236, 946151871716341401575525464670237] sub18_37 (by decide +kernel)
  theorem end18_37_14 : Remainder graph18_37.1 s18_37_14 18 reps18_37 := by
    apply split_at [x8]
    have h : ends graph18_37.1 s18_37_14 [x8] = [u18_37_14x0,u18_37_14x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_37_14x0,List.forall_mem_cons.mpr ⟨end18_37_14x1,(by simp)⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_37_0 : Remainder graph18_37.1 s18_37_15 18 reps18_37 := by
    apply branch18_37_0
    unfold kids18_37_0
    exact List.forall_mem_cons.mpr ⟨end18_37_1,List.forall_mem_cons.mpr ⟨end18_37_2,List.forall_mem_cons.mpr ⟨end18_37_3,List.forall_mem_cons.mpr ⟨end18_37_4,List.forall_mem_cons.mpr ⟨end18_37_5,List.forall_mem_cons.mpr ⟨end18_37_6,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_37_1 : Remainder graph18_37.1 s18_37_16 18 reps18_37 := by
    apply branch18_37_1
    unfold kids18_37_1
    exact List.forall_mem_cons.mpr ⟨end18_37_7,List.forall_mem_cons.mpr ⟨end18_37_8,List.forall_mem_cons.mpr ⟨end18_37_9,List.forall_mem_cons.mpr ⟨end18_37_10,List.forall_mem_cons.mpr ⟨end18_37_11,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_37_2 : Remainder graph18_37.1 s18_37_17 18 reps18_37 := by
    apply branch18_37_2
    unfold kids18_37_2
    exact List.forall_mem_cons.mpr ⟨end18_37_12,List.forall_mem_cons.mpr ⟨end18_37_13,(by simp)⟩⟩
  private theorem joined18_37_3 : Remainder graph18_37.1 s18_37_18 18 reps18_37 := by
    apply branch18_37_3
    unfold kids18_37_3
    exact List.forall_mem_cons.mpr ⟨end18_37_0,List.forall_mem_cons.mpr ⟨joined18_37_0,List.forall_mem_cons.mpr ⟨joined18_37_1,List.forall_mem_cons.mpr ⟨joined18_37_2,List.forall_mem_cons.mpr ⟨end18_37_14,(by simp)⟩⟩⟩⟩⟩
end
theorem checked18_37 : Pack.Checked graph18_37.1 18 reps18_37 :=
  Orchard.Stage.finish joined18_37_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_37LLL : passes 18 (((reps18_37.take 69).take 34).take 17) = true := by decide +kernel
  private theorem good18_37LLR : passes 18 (((reps18_37.take 69).take 34).drop 17) = true := by decide +kernel
  private theorem good18_37LL : passes 18 ((reps18_37.take 69).take 34) = true := divide 17 good18_37LLL good18_37LLR
  private theorem good18_37LRL : passes 18 (((reps18_37.take 69).drop 34).take 17) = true := by decide +kernel
  private theorem good18_37LRR : passes 18 (((reps18_37.take 69).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_37LR : passes 18 ((reps18_37.take 69).drop 34) = true := divide 17 good18_37LRL good18_37LRR
  private theorem good18_37L : passes 18 (reps18_37.take 69) = true := divide 34 good18_37LL good18_37LR
  private theorem good18_37RLL : passes 18 (((reps18_37.drop 69).take 34).take 17) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_37RLR : passes 18 (((reps18_37.drop 69).take 34).drop 17) = true := by decide +kernel
  private theorem good18_37RL : passes 18 ((reps18_37.drop 69).take 34) = true := divide 17 good18_37RLL good18_37RLR
  private theorem good18_37RRL : passes 18 (((reps18_37.drop 69).drop 34).take 17) = true := by decide +kernel
  private theorem good18_37RRR : passes 18 (((reps18_37.drop 69).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_37RR : passes 18 ((reps18_37.drop 69).drop 34) = true := divide 17 good18_37RRL good18_37RRR
  private theorem good18_37R : passes 18 (reps18_37.drop 69) = true := divide 34 good18_37RL good18_37RR
  private theorem good18_37 : passes 18 reps18_37 = true := divide 69 good18_37L good18_37R
end
theorem valid18_37 : ∀ k ∈ reps18_37, Packing (Keys.row 18 k) := sound good18_37
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_37 : List Nat := []
def set18_37_0 : List Pair := (Classify.Pack.Term.reps18_37.drop 0).zip [.s 0x20200010202000102000009008800300200002103030080004a0054008014100028,.s 0xc08040005004400100044001541540301000000000280041400810401000908970030,.a 0xa25379012680635023455617bb2436f67401273427341 0x80040000 7 [0xa040681000248a,0xa0201c00002789,0x886064200029ab],.s 0x20100050205004402050405000c05210021030000830a5918510040001006061030,.s 0xc08040109004400100044001545510301000000000280029000810401068d08970030,.s 0x3010c020a00430308010801100625001104100191000d00470641049c00da1000,.s 0x200010005000a000600080003021300050000020000ce0304025c00000214,.s 0x400040004000c00040004000002000600000002000100000400d900000217]
def set18_37_8 : List Pair := (Classify.Pack.Term.reps18_37.drop 8).zip [.s 0x200040005000c0004010000090200020500000300018e000402c500000316,.s 0x300040300000c00040108030a0200001400000388080e0004024100000317,.s 0x40000f00030424410044120254005a001a02020004000903b1010c0240021110c00213,.s 0x1000000000c00000104050000460300000100000020025101040415021100200418,.s 0x1c0804020c004b41430350001a44500302021302dc000015c107820601058c00f00817,.s 0x401070005001100000944031000020a1403014401002403a104cc0001010011f00d17,.s 0x40010d040600214101440a0118030a020b03020800002100d004a00205009c00f00607,.s 0x1400300006004502031002414e00060207030a4422100101d0090c1040001401080210]
def set18_37_16 : List Pair := (Classify.Pack.Term.reps18_37.drop 16).zip [.s 0x1012303031104001400060606000605020310009510e901a8090c0005080408f80000,.s 0x20000000c0044000e00140000060000000010000100000800060400110808001a,.s 0x1010003040205030401020100009801000310063100e0009919580251009900e00c15,.s 0xc000000010014010a050010100103030312000000028801880004008d00000414,.s 0x100050309000c000500140364040003010110000c02c801b800460400028400d00c0c,.a 0xa234590217805340134635b67b2647f72501245624561 0xa0060000 19 [0x101005020290c08c1000478a,0x110c0a0203504088000049ab],.s 0xc0521000400001105004400104048000042000a0110200010012802000a8902100004,.s 0xc092100040000004411040004404800000201420010200200002a000410880110091f]
def set18_37_24 : List Pair := (Classify.Pack.Term.reps18_37.drop 24).zip [.s 0x1010002000301030200010003000006002200d800210090042c0151000800280514,.s 0x1000f010100050305000c0014101400171210061000e1018000260305020100e80002,.s 0x101110025000303030102000a03120308031000d308e101d001240815001100f00a10,.s 0x120000000200060006110600060006030006560000014105021200020400000203,.s 0x200210002040800010311060900050005000000500ac10212088800000105,.s 0x8090a00060051007305000008031006080214400404200051080b010208d90ad01207,.s 0x1000403040403000002090230001103010009003102c000181cdb0252080900d00039,.s 0x500010001000800080001000003000100000000d90202020000d900000303]
def set18_37_32 : List Pair := (Classify.Pack.Term.reps18_37.drop 32).zip [.s 0x60000000c0005000c050a0012030a001212110000010800460600020400000203,.s 0x3000c0300000c0506000000030000000c000902a002060600020508000003,.s 0xa0010002100000000000610060a00120002c20800000004040000008000180009,.a 0xb2435a253490217261377845680536f51400134613460 0x160040000 43 [0x16543017582000269b,0x2c00200ee4301d0c100037ab,0x5b010070c0000289a],.s 0x100020200000501020306000a000a010300240211028400100010005811120310,.s 0x1d08110041004400450108424411080009030842010310028d01d8040912380182001b,.s 0x5000403040006000400040000000206100084000400000000000109d80017,.s 0x1d082300060244424010084044110400210309480d0315000411d81018026812920319]
def set18_37_40 : List Pair := (Classify.Pack.Term.reps18_37.drop 40).zip [.s 0x60004000503060004010a0000001206040004008000000000000100520915,.s 0x300040300000600040004000b0002000c0385020500000000000104580317,.s 0x410008000542050015000c02020114420103110600040402d410c0001102110996000b,.a 0xa25389061280546013242376bb3457f35601456745671 0x20040000 1 [0x80000147a,0x2040c00002789],.s 0x4100154109000d000400140172050a4201030300040581049910d802111411015c0500,.s 0x3000900050021060a0044080603220302000100850a5910100001060001820103,.s 0x3000300150301040c000601000008020b001c058402d110100001020904de0007,.s 0x21000211050005000c0044000203000300021d01840ac000181000000800000115]
def set18_37_48 : List Pair := (Classify.Pack.Term.reps18_37.drop 48).zip [.s 0x30e000603010121030200130160000600802060086c0564003201c20208007800ca0807,.s 0x30003000200020001000100000000009e01060000010000dc0000010000dc0101,.s 0x1004d00480010000a004001000c0306020420040004192186091100092856010f,.s 0x1004d000800410048001201000a01060204200200041920840911000908d40905,.s 0xa01480004001000040502150008100080001000010681210e0980000100da021f,.s 0x30000000400050006000401000000000200c1000000c100020000000100580115,.s 0x1204410044040000100806001204000a0000c9040000080104009000082104001c,.s 0xa000702110014040a000610000000000206d400000218050400000218094a0107]
def set18_37_56 : List Pair := (Classify.Pack.Term.reps18_37.drop 56).zip [.s 0x100000a040c00010012001604000002030202550405028d00100020010801ce0117,.s 0x1d00030902004c0100000244444042000141010258045108080cd00008002800ce001d,.s 0x1000201010001000601020112030202000058018100980008000100d901b80511,.s 0x1d04150042044304040350003642420005401304da0985020802c80a20019004a20912,.a 0xa27359081283756715b4b2536f5041461230132613260 0x20020138 2 [0xc3000148a,0x800001679,0xc100019ab],.s 0x21002b0045100100064006010010020007100308540954020900c80001015100ba031e,.s 0x10000010110001003010400010005000000011000d204490010002000d1084b091b,.s 0x102000400200001040800090100050002000009024008890810002100d902130924]
def set18_37_64 : List Pair := (Classify.Pack.Term.reps18_37.drop 64).zip [.s 0x12000a00230015006106060306010200081132008d010102dd18000c00010901ce0208,.a 0xb2735a2538908128456771534f5601614230132413240 0x80020567 9 [0x40000014ab,0x908020200c0000369b],.s 0x12200200143100c0180060005060100110800930010009510101050006900b0009c0301,.s 0x300000a030020034505060302108e00180302003403d0021010100001030109de0f17,.s 0x12010200480003000100020303080641560442003a0100059801800028003000520709,.a 0xa25379081683657714b6b234560524f51300123412340 0xa002012b 11 [0x110c03410080802800004279,0x110c020202d040280000448a],.s 0x600401209120c0001034204021106031000524271000404a1094800010a19108a0912,.s 0x110001000d110101081404000a0001020300010001045800ca00010688015c0418]
def set18_37_72 : List Pair := (Classify.Pack.Term.reps18_37.drop 72).zip [.s 0x144120311000014050c1008000e010003000024000800f8010a00200201000c0814,.s 0xc00000005034104000100001440440402020044110000005000400021008100120809,.s 0x400060000000500000004001c0001000006050001000001880001000104180017,.a 0x90816130240264523b5ab47567368af684034a584a583 0x60020132 1 [0x18800ca014603c70109038501430007157,0xc3010200c00003279,0xc6010500c300039ab],.s 0xd04400015008406060104084c080900820a0400210109014808410059011c0214,.s 0x9000304510085060c01440800040203800024012002d5040c0449012120de0303,.s 0x2000005000001000a014600020003030200350101028409460008013901860319,.s 0x40120914000480060c0040108600110280004001010400084a00080ab9018c0014]
def set18_37_80 : List Pair := (Classify.Pack.Term.reps18_37.drop 80).zip [.s 0xa04480424001401e100060000104e2000000012800c000009000e28410211011e0000,.s 0x6000a060a000200100081000005840014080c00000400018600000100401a0202,.s 0x30045110506010004104400820006021100800ca0012500e8004002490a3941d20002,.s 0x30003000200020001000100000000005e01060000010000dc0000010000dc0101,.a 0xb2346a2937908168365771426f6051512340132413240 0x80040000 12 [0x2820180000248a,0x8080582064000035ab,0x2840301000279b],.s 0x5000c000c0005000c001405140000000006000000005001020000060001020102,.s 0x30001001501400506040401000001000200c5000100d4014c0001011900d80911,.s 0x30001001500610444040601000202000200c0040000d101060648002800cc0105]
def set18_37_88 : List Pair := (Classify.Pack.Term.reps18_37.drop 88).zip [.s 0x30003000200020001000100000000009e01060000010000dc0000010000dc0101,.s 0xa2400400a10008109060406508a0000010306a10000008940000000001910500807,.s 0x30003000200020001000100000000009e01060000010000dc0000010000dc0101,.s 0xa2100800a1400410906040650080000010300a10000001910500000008940000807,.s 0x22004a00030000010a12030003000a01200036103c1100090801da0000051a0100070a,.s 0x60008060a002a020800020061000a0124043600220500080010080600008a00cc0603,.s 0x300080002612000064060a02000004000012a202051400020400080c0001894106010f,.s 0x21201000040000000410400010009001442010400440080001800060060018810042106]
def set18_37_96 : List Pair := (Classify.Pack.Term.reps18_37.drop 96).zip [.s 0x110002004600000100000a00020006090a12030034018002050960000801b801060112,.a 0xb293aa2548908168365760524f5130714230123412340 0xa000012a 5 [0x5440170c03c2005040200000545b,0x803018080241000367b,0x54300f080181000379a],.s 0x4002a060a01000011006003040524052409000904012000ca0a00008a10060e24,.s 0x4000a062801000002003003080436040609000504002201860600018809520c25,.s 0x50247110a030900031240014203220400042409b601c400b8010e0320088a01400c1b,.s 0x3000103080308010100010100000c0542054201c600c00198005c00000198005c0202,.a 0xa253890817846577b236b345650413f41200162316230 0x40020167 1 [0x4181020002269,0xc0000147a],.s 0x3040100030004040003050015001103180098015001c008d90001002100500012050b]
def set18_37_104 : List Pair := (Classify.Pack.Term.reps18_37.drop 104).zip [.s 0x10021040406000010001501010001080100080801005004400021005100d80521,.s 0xc00110440064008200021005141510a0106010110060104d00c4a060104890cd3001b,.s 0x604040000000400000042000800120012029142400101000000040029023000500010,.a 0xa234790817834677b235b364560514f51200132413240 0x200c0137 2 [0x840001269,0xc000019ab],.a 0xa27359081783657734b6b234560514f51200132413240 0x20060137 1 [0xc00001269],.s 0xc000d0000010c0506040600020101000000050231010c00090231015c0707,.s 0x30389120103110024040a020401001102025100d100e102c10180040942a908520017,.s 0xf0089120100100030000a02101012110001530080006942a00100040000d921a00211]
def set18_37_112 : List Pair := (Classify.Pack.Term.reps18_37.drop 112).zip [.s 0x24000304450001000c01440018040803200004110002d900081441001020da0302,.s 0x22400040440000400000240001a040001110600100100082000146100d909180015,.s 0x30003000200020001000100000000005801060000000201d80000000201d80003,.s 0x30003000200020001000100000000005801060000000201d80000000201d80003,.a 0xb234aa29379081783647f726060514512340132413240 0x40040000 8 [0xa08100000258a,0x80000169b],.s 0x30005002004400005001400440042040102210609090502a100c80c41000820540100,.s 0x110385030d1209100400241400000a110202000cd100e140800980020900a841140010,.s 0x110302000804081000000c1422000601020103004800c502290104004802a801460102]
def set18_37_120 : List Pair := (Classify.Pack.Term.reps18_37.drop 120).zip [.s 0x50385120d030900010128041e0414110202010cd100e1009040c6020940b808520417,.s 0x5030100480028010500000406041209020121124105c0008821800c0900a900520003,.s 0x21022300030008034104431201020a053401140812010401b800d81260000011cc0a2b,.s 0x90300002100550040040403061000050a0040022009c1025020200c010010219e0319,.s 0xa00010000001401410404000610000000010202c1000800a8010a0001028000ba0018,.s 0x26011051441000000000142100005000000041110410051080c142108182014020b,.s 0x40110410040004000c00001000010002000601004108000100004100c8001e0001,.s 0xa10021004812010041044012011a0c018404a00820090440b8008a124800b010cc0a27]
def set18_37_128 : List Pair := (Classify.Pack.Term.reps18_37.drop 128).zip [.s 0x904040540050c004004000101000100010040000100ca0040000100ca0813,.s 0x22045405410556044200000702000000190a41000901080c41001120500004,.s 0x4002000030040010509000122011805000a010811004000192088060100c001ba0d17,.s 0x1000905040441040c014004000101000100010040001900ca0040001900ca0219,.s 0x5002200020c50044404120460001804000a0300d10601080100a00040001920060814,.s 0x22055504400456054200000703000000190c41000920480a41001101100400,.a 0xb2735a29379081783467f745056012614230132413240 0x20000000 2 [0x80000169b],.s 0x22000006080440044e058201000222008300191100000901801241001140d80301]
def set18_37_136 : List Pair := (Classify.Pack.Term.reps18_37.drop 136).zip [.a 0xb273aa29479081783467f735056012614230132413240 0x20020000 8 [0x80000145b,0x80000158a],.s 0x2204020009000c00000006040205900003120008b01001000801480020001100000114]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_37_0 : good 18 openCases18_37 set18_37_0 = true := by decide +kernel
  private theorem pass18_37_8 : good 18 openCases18_37 set18_37_8 = true := by decide +kernel
  private theorem pass18_37_16 : good 18 openCases18_37 set18_37_16 = true := by decide +kernel
  private theorem pass18_37_24 : good 18 openCases18_37 set18_37_24 = true := by decide +kernel
  private theorem pass18_37_32 : good 18 openCases18_37 set18_37_32 = true := by decide +kernel
  private theorem pass18_37_40 : good 18 openCases18_37 set18_37_40 = true := by decide +kernel
  private theorem pass18_37_48 : good 18 openCases18_37 set18_37_48 = true := by decide +kernel
  private theorem pass18_37_56 : good 18 openCases18_37 set18_37_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_37_64 : good 18 openCases18_37 set18_37_64 = true := by decide +kernel
  private theorem pass18_37_72 : good 18 openCases18_37 set18_37_72 = true := by decide +kernel
  private theorem pass18_37_80 : good 18 openCases18_37 set18_37_80 = true := by decide +kernel
  private theorem pass18_37_88 : good 18 openCases18_37 set18_37_88 = true := by decide +kernel
  private theorem pass18_37_96 : good 18 openCases18_37 set18_37_96 = true := by decide +kernel
  private theorem pass18_37_104 : good 18 openCases18_37 set18_37_104 = true := by decide +kernel
  private theorem pass18_37_112 : good 18 openCases18_37 set18_37_112 = true := by decide +kernel
  private theorem pass18_37_120 : good 18 openCases18_37 set18_37_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_37_128 : good 18 openCases18_37 set18_37_128 = true := by decide +kernel
  private theorem pass18_37_136 : good 18 openCases18_37 set18_37_136 = true := by decide +kernel
end
def table18_37 := set18_37_0 ++ set18_37_8 ++ set18_37_16 ++ set18_37_24 ++ set18_37_32 ++ set18_37_40 ++ set18_37_48 ++ set18_37_56 ++ set18_37_64 ++ set18_37_72 ++ set18_37_80 ++ set18_37_88 ++ set18_37_96 ++ set18_37_104 ++ set18_37_112 ++ set18_37_120 ++ set18_37_128 ++ set18_37_136
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_37 : Eliminate 18 Classify.Pack.Term.reps18_37 openCases18_37 := by
  exact Audit.Short.finish table18_37 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_37_0 pass18_37_8) pass18_37_16) pass18_37_24) pass18_37_32) pass18_37_40) pass18_37_48) pass18_37_56) pass18_37_64) pass18_37_72) pass18_37_80) pass18_37_88) pass18_37_96) pass18_37_104) pass18_37_112) pass18_37_120) pass18_37_128) pass18_37_136) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_37 : List Nat := []
theorem final18_37 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_37 retained18_37 :=
  finish18 _ _ _ screened18_37 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_38 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(2,8),(3,9),(3,10),(3,11),(4,9),(5,9),(6,10),(8,11)],[0,3,6,7,8,9,10,11,1,2,4,5],1124556,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_38_0 : List Triple := Classify.Keys.row 7 0x19026038045137235346
def s18_38_1 : List Triple := Classify.Keys.row 7 0x19026038045136235347
def s18_38_2 : List Triple := Classify.Keys.row 7 0x19026038045135237346
def s18_38_3 : List Triple := Classify.Keys.row 7 0x19026038045135234367
def s18_38_4 : List Triple := Classify.Keys.row 7 0x19026038045123347356
def s18_38_5 : List Triple := Classify.Keys.row 4 0x19026035048
def s18_38_6 : List Triple := Classify.Keys.row 4 0x19025038046
def s18_38_7 : List Triple := Classify.Keys.row 4 0x19025036048
def s18_38_8 : List Triple := Classify.Keys.row 4 0x19025034068
def s18_38_9 : List Triple := Classify.Keys.row 4 0x19023048056
def s18_38_10 : List Triple := Classify.Keys.row 7 0x19023045068137348356
def s18_38_11 : List Triple := Classify.Keys.row 7 0x19023045068136348357
def s18_38_12 : List Triple := Classify.Keys.row 7 0x19023045068135348367
def s18_38_13 : List Triple := Classify.Keys.row 7 0x19023045068135346378
def s18_38_14 : List Triple := Classify.Keys.row 4 0x16025034089
def s18_38_15 : List Triple := Classify.Keys.row 7 0x16023045089137348356
def s18_38_16 : List Triple := Classify.Keys.row 7 0x16023045089135348367
def s18_38_17 : List Triple := Classify.Keys.row 7 0x16023045089135347368
def s18_38_18 : List Triple := Classify.Keys.row 7 0x16023045089135346378
def s18_38_19 : List Triple := Classify.Keys.row 7 0x15024038069137236345
def s18_38_20 : List Triple := Classify.Keys.row 7 0x15024038069137235346
def s18_38_21 : List Triple := Classify.Keys.row 7 0x15024038069136235347
def s18_38_22 : List Triple := Classify.Keys.row 7 0x15024038069134235367
def s18_38_23 : List Triple := Classify.Keys.row 7 0x15024038069123347356
def s18_38_24 : List Triple := Classify.Keys.row 7 0x15024038069123345367
def s18_38_25 : List Triple := Classify.Keys.row 7 0x15024036089137235348
def s18_38_26 : List Triple := Classify.Keys.row 7 0x15024036089134235378
def s18_38_27 : List Triple := Classify.Keys.row 7 0x15024036089123348357
def s18_38_28 : List Triple := Classify.Keys.row 7 0x15024036089123345378
def s18_38_29 : List Triple := Classify.Keys.row 4 0x15023048069
def s18_38_30 : List Triple := Classify.Keys.row 4 0x15023046089
def s18_38_31 : List Triple := Classify.Keys.row 7 0x12038045069137235346
def s18_38_32 : List Triple := Classify.Keys.row 7 0x12038045069136235347
def s18_38_33 : List Triple := Classify.Keys.row 7 0x12038045069135234367
def s18_38_34 : List Triple := Classify.Keys.row 7 0x12036045089137235348
def s18_38_35 : List Triple := Classify.Keys.row 7 0x12036045089135234378
def s18_38_36 : List Triple := Classify.Keys.row 7 0x12035048069137234368
def s18_38_37 : List Triple := Classify.Keys.row 7 0x12035048069136234378
def s18_38_38 : List Triple := Classify.Keys.row 7 0x12035046089137236348
def s18_38_39 : List Triple := Classify.Keys.row 7 0x12035046089137234368
def s18_38_40 : List Triple := Classify.Keys.row 7 0x12035046089136234378
def s18_38_41 : List Triple := Classify.Keys.row 4 0x19026038045
def s18_38_42 : List Triple := Classify.Keys.row 4 0x19023045068
def s18_38_43 : List Triple := Classify.Keys.row 4 0x16023045089
def s18_38_44 : List Triple := Classify.Keys.row 4 0x15024038069
def s18_38_45 : List Triple := Classify.Keys.row 4 0x15024036089
def s18_38_46 : List Triple := Classify.Keys.row 4 0x12038045069
def s18_38_47 : List Triple := Classify.Keys.row 4 0x12036045089
def s18_38_48 : List Triple := Classify.Keys.row 4 0x12035048069
def s18_38_49 : List Triple := Classify.Keys.row 4 0x12035046089
def s18_38_50 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_38_0 : List (List Triple) := [s18_38_0,s18_38_1,s18_38_2,s18_38_3,s18_38_4]
private def maps18_38_0 : List Nat := [946151867466211566992829672849412,946151871999683390547705184124932,946151867466211566992829672849411,946151867466211566992829672849410,946151871999683390547705184124931,946151871999683390547705184124930,946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_38_1 : List (List Triple) := [s18_38_10,s18_38_11,s18_38_12,s18_38_13]
private def maps18_38_1 : List Nat := [946151867466211566992829672849411,946151867466211566992829672849410,946151871999683390547705184124931,946151871999683390547705184124930,946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_38_2 : List (List Triple) := [s18_38_15,s18_38_16,s18_38_17,s18_38_18]
private def maps18_38_2 : List Nat := [946151867466211566992829672849411,946151867466211566992829672849410,946151867466211566992829672849409,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_38_3 : List (List Triple) := [s18_38_19,s18_38_20,s18_38_21,s18_38_22,s18_38_23,s18_38_24]
private def maps18_38_3 : List Nat := [946151867465104762348407095820293,946151867465104762348407095820292,946151871999683390547705184124932,946151867465104762348407095820291,946151867465104762348407095820290,946151867465104762348407095820289,946151871999683390547705184124930,946151867465104762348407095820288,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_38_4 : List (List Triple) := [s18_38_25,s18_38_26,s18_38_27,s18_38_28]
private def maps18_38_4 : List Nat := [946151867465104762348407095820291,946151867465104762348407095820290,946151871999683390547705184124930,946151867465104762348407095820289,946151867465104762348407095820288,946151871999683390547705184124928]
def kids18_38_5 : List (List Triple) := [s18_38_31,s18_38_32,s18_38_33]
private def maps18_38_5 : List Nat := [946151867466211566992829672849410,946151867465104762348407095820289,946151867465104762348407095820288,946151867465104762348407095820290,946151871998576585903282607095809,946151871998576585903282607095808,946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_38_6 : List (List Triple) := [s18_38_34,s18_38_35]
private def maps18_38_6 : List Nat := [946151867466211566992829672849409,946151867465104762348407095820288,946151867465104762348407095820289,946151871998576585903282607095808,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_38_7 : List (List Triple) := [s18_38_36,s18_38_37]
private def maps18_38_7 : List Nat := [946151871998576585903282607095809,946151871998576585903282607095808,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_38_8 : List (List Triple) := [s18_38_38,s18_38_39,s18_38_40]
private def maps18_38_8 : List Nat := [946151871998576585903282607095810,946151871998576585903282607095809,946151871999683390547705184124930,946151871998576585903282607095808,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_38_9 : List (List Triple) := [s18_38_41,s18_38_5,s18_38_6,s18_38_7,s18_38_8,s18_38_9,s18_38_42,s18_38_14,s18_38_43,s18_38_44,s18_38_45,s18_38_29,s18_38_30,s18_38_46,s18_38_47,s18_38_48,s18_38_49]
private def maps18_38_9 : List Nat := [946151867466211566992829672849424,946151867466211566992829672849423,946151871998576585903282607095824,946151871998576585903282607095823,946151867465104762348407095820302,946151867465104762348407095820301,946151867465104762348407095820300,946151867465104762348407095820299,946151871998576585903282607095820,946151871998576585903282607095819,946151871998576585903282607095816,946151871998576585903282607095814,946151867465104762348407095820293,946151871998576585903282607095813,946151867466211566992829672849420,946151867466211566992829672849419,946151867466211566992829672849418,946151867466211566992829672849417,946151867465104762348407095820295,946151867465104762348407095820292,946151867465104762348407095820291,946151867465104762348407095820290,946151871999683390547705184124940,946151871999683390547705184124939,946151867465104762348407095820298,946151867465104762348407095820297,946151871998576585903282607095815,946151871998576585903282607095812,946151871998576585903282607095811,946151871998576585903282607095810,946151867466211566992829672849416,946151867466211566992829672849415,946151871999683390547705184124935,946151867465104762348407095820289,946151871998576585903282607095809,946151871998576585903282607095808,946151867466211566992829672849414,946151867466211566992829672849413,946151871999683390547705184124933,946151867466211566992829672849412,946151867466211566992829672849411,946151867466211566992829672849410,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_38_0 : allSteps graph18_38.1 kids18_38_0 (starPaths graph18_38.1 s18_38_41 0xba9876542103 8) maps18_38_0 = true := by decide +kernel
  theorem branch18_38_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_0, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_41 m keys :=
    reduce 0xba9876542103 8 maps18_38_0 pass18_38_0 h
  private theorem pass18_38_1 : allSteps graph18_38.1 kids18_38_1 (starPaths graph18_38.1 s18_38_42 0xba9876542103 8) maps18_38_1 = true := by decide +kernel
  theorem branch18_38_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_1, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_42 m keys :=
    reduce 0xba9876542103 8 maps18_38_1 pass18_38_1 h
  private theorem pass18_38_2 : allSteps graph18_38.1 kids18_38_2 (starPaths graph18_38.1 s18_38_43 0xba9876542103 8) maps18_38_2 = true := by decide +kernel
  theorem branch18_38_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_2, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_43 m keys :=
    reduce 0xba9876542103 8 maps18_38_2 pass18_38_2 h
  private theorem pass18_38_3 : allSteps graph18_38.1 kids18_38_3 (starPaths graph18_38.1 s18_38_44 0xba9876542103 8) maps18_38_3 = true := by decide +kernel
  theorem branch18_38_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_3, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_44 m keys :=
    reduce 0xba9876542103 8 maps18_38_3 pass18_38_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_38_4 : allSteps graph18_38.1 kids18_38_4 (starPaths graph18_38.1 s18_38_45 0xba9876542103 8) maps18_38_4 = true := by decide +kernel
  theorem branch18_38_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_4, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_45 m keys :=
    reduce 0xba9876542103 8 maps18_38_4 pass18_38_4 h
  private theorem pass18_38_5 : allSteps graph18_38.1 kids18_38_5 (starPaths graph18_38.1 s18_38_46 0xba9876542103 8) maps18_38_5 = true := by decide +kernel
  theorem branch18_38_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_5, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_46 m keys :=
    reduce 0xba9876542103 8 maps18_38_5 pass18_38_5 h
  private theorem pass18_38_6 : allSteps graph18_38.1 kids18_38_6 (starPaths graph18_38.1 s18_38_47 0xba9876542103 8) maps18_38_6 = true := by decide +kernel
  theorem branch18_38_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_6, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_47 m keys :=
    reduce 0xba9876542103 8 maps18_38_6 pass18_38_6 h
  private theorem pass18_38_7 : allSteps graph18_38.1 kids18_38_7 (starPaths graph18_38.1 s18_38_48 0xba9876542103 8) maps18_38_7 = true := by decide +kernel
  theorem branch18_38_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_7, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_48 m keys :=
    reduce 0xba9876542103 8 maps18_38_7 pass18_38_7 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_38_8 : allSteps graph18_38.1 kids18_38_8 (starPaths graph18_38.1 s18_38_49 0xba9876542103 8) maps18_38_8 = true := by decide +kernel
  theorem branch18_38_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_8, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_49 m keys :=
    reduce 0xba9876542103 8 maps18_38_8 pass18_38_8 h
  private theorem pass18_38_9LL : allSteps graph18_38.1 kids18_38_9 (List.take 12 (List.take 24 (starPaths graph18_38.1 s18_38_50 0xba9876543210 8))) (List.take 12 (List.take 24 maps18_38_9)) = true := by decide +kernel
  private theorem pass18_38_9LR : allSteps graph18_38.1 kids18_38_9 (List.drop 12 (List.take 24 (starPaths graph18_38.1 s18_38_50 0xba9876543210 8))) (List.drop 12 (List.take 24 maps18_38_9)) = true := by decide +kernel
  private theorem pass18_38_9L : allSteps graph18_38.1 kids18_38_9 (List.take 24 (starPaths graph18_38.1 s18_38_50 0xba9876543210 8)) (List.take 24 maps18_38_9) = true := divide 12 pass18_38_9LL pass18_38_9LR
  private theorem pass18_38_9RL : allSteps graph18_38.1 kids18_38_9 (List.take 12 (List.drop 24 (starPaths graph18_38.1 s18_38_50 0xba9876543210 8))) (List.take 12 (List.drop 24 maps18_38_9)) = true := by decide +kernel
  private theorem pass18_38_9RR : allSteps graph18_38.1 kids18_38_9 (List.drop 12 (List.drop 24 (starPaths graph18_38.1 s18_38_50 0xba9876543210 8))) (List.drop 12 (List.drop 24 maps18_38_9)) = true := by decide +kernel
  private theorem pass18_38_9R : allSteps graph18_38.1 kids18_38_9 (List.drop 24 (starPaths graph18_38.1 s18_38_50 0xba9876543210 8)) (List.drop 24 maps18_38_9) = true := divide 12 pass18_38_9RL pass18_38_9RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_38_9 : allSteps graph18_38.1 kids18_38_9 (starPaths graph18_38.1 s18_38_50 0xba9876543210 8) maps18_38_9 = true := divide 24 pass18_38_9L pass18_38_9R
  theorem branch18_38_9 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_38_9, Remainder graph18_38.1 B m keys) :
      Remainder graph18_38.1 s18_38_50 m keys :=
    reduce 0xba9876543210 8 maps18_38_9 pass18_38_9 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_38 : List Nat := [0x9ab68957848a47b36734527a25b24617916b15a123056038029014,0x9ab78a68967b45735634825a24b23717915b14a126058046029013,0x9ab78a68956b45736734827b24a23517915a14b126058046029013,0x9ab78a68967b45735634825b24a23717915a14b126058046029013,0x9ab78a68967b45b35734825a24723617915614a12b058046029013,0x9ab68957a48a47b37835626725b23417916b14512a058046029013,0x79b68957a48a45b3783562ab26723419a16b147125058046029013,0x79a68967b48a45b3783562ab25723419b15a147126058046029013,0x79b6895ab48a45737835627a26b23419a16714b125058046029013,0x9ab68967b48a45737835627a25b23417915a14b126058046029013,0x79a68956b48a47b3783452ab25723619b16715a124058046029013,0x9ab68956748a47b37834527a25b23617916b15a124058046029013,0x79b6895ab56748a37834527a24b23619a16b147125058046029013,0x79b68957a56b48a3783452ab24723619a16714b125058046029013,0x9ab68967b57a48a37834525b24723617915614b12a058046029013,0x79b68957a48a46b3783452ab25624719a16715b123058036029014,0x9ab68956748a47b37834527a25b24617916b15a123058036029014,0x9ab68957b48a46737834527a25624b17916b15a123058036029014,0x79b68957a48a46745b3782ab25623419a16b135127058036029014,0x9ab68957a48a46745b37827b25623417916b13512a058036029014,0x9ab68957a48a47b45637826725b23417916b13512a058036029014,0x79b68957a48a46b3783562ab26724519a15b147123058034029016,0x9ab68957a56b48a46737827b24523617914b13512a058034029016,0x9ab68967b57a48a45637825b24723617914b13512a058034029016,0x9ab78956748a46b35834727a25b23617b16915a124068045029013,0x9ab78956748a46b35834727b25a23617a16915b124068045029013,0x9ab78956748a47b35834626b25a23717a16915b124068045029013,0x9ab78957a48a46b36735827b25623416915b14712a068045029013,0x9ab78967b57a48a35834625624b23716915b14712a068045029013,0x9ab78957b48a46b36735827a25623416915a14712b068045029013,0x9ab78957a56b48a36834726724b23517b16914512a058046029013,0x9ab78967b57a48a36834525624b23716915b14712a058046029013,0x9ab78956748a45b36834727a26b23517b16915a124058046029013,0x9ab78967b48a45b36835727a25623416915a14712b058046029013,0x9ab78956748a47b36834526b25a23717a16915b124058046029013,0x9ab78956b48a47b36835726725a23417a16914512b058046029013,0x9ab78958a46b45736734827b25624a17a16915b123068035029014,0x9ab78958a47b45636734826b25724a17a16915b123068035029014,0x9ab78958a56747a46b34827b24523616915b13712a068035029014,0x9ab78967b58a47a45634825724b23616915b13712a068035029014,0x9ab78958a47a46845b36726b25723417b16913512a056038029014,0x9ab78967b58a47a46834525724b23616915b13712a056038029014,0x9ab78958a47b46836734526b25724a17a16915b123056038029014,0x7ab78969b56748a36834525a24b23719a15b147126058046029013,0x78969b57a48a45b3683472ab26723519a17b156124058046029013,0x7ab78969b48a45b36835726725a23419a15614712b058046029013,0x78969b57a48a47b3683452ab25623719a16715b124058046029013,0x78969b57a48a47b4563682ab26723519a15b137124058034029016,0x78969b57a48a47b3673582ab25623419a15b146127068045029013,0x78969b5ab48a47b36735827a25623419a15714612b068045029013,0x7ab78969b56748a35834725a24b23619a15b146127068045029013,0x78969b57a48a47b3583462ab25623719a16715b124068045029013,0x7ab78969b56748a35834625a24b23719a15b147126068045029013,0x78969b58a47a46845b3672ab25723419a17b135126056038029014,0x78969b58a47a46845b3572ab26723419a17b136125056038029014,0x78969b58a4ab46735734827a25b23619a17b156124068045029013,0x78969b58a47a45b3673482ab25724619a17b156123068035029014,0x78969b58a56747a45b3482ab24623719a17b136125068035029014,0x7ab78969b58a46745b34825624a23719a15713612b068035029014,0x7ab78969b58a46745b34825724a23619a15613712b068035029014,0x89a79b57a47846b3673582ab25623416915b14a127068045029013,0x89a79b67856b47a35734825a24b2361ab169145127058046029013,0x89a79b67856b47a3573482ab24523616915a14b127058046029013,0x89a79b67847a45b35634826b25a2371ab169157124058046029013,0x89a79b67857a45b35634826b24a2371ab169147125058046029013,0x89a7ab69b57846735634825a24b23717915b14a126068045029013,0x89a7ab69b56747835834625a24b23717915b14a126068045029013,0x89a69b67857a47b35634825b24a2371ab179145126058046029013,0x89a69b67857b47a35634825a24b2371ab179145126058046029013,0x89a69b67857a47b3563482ab24523717915b14a126058046029013,0x89a7ab69b67845735634825a24b23717915b14a126058046029013,0x89a69b67857b47a3563482ab24523717915a14b126058046029013,0x89a7ab69b67845735634825b24a23717915a14b126058046029013,0x89a7ab69b56747836834525a24b23717915b14a126058046029013,0x89a7ab69b56747836834525b24a23717915a14b126058046029013,0x89a69b67847a45b35734827b25a2361ab179156124058046029013,0x89a7ab69b67845b35734825a24723617915614a12b058046029013,0x89a7ab69b47845b36835726725a23417915614a12b058046029013,0x89a7ab67947845b36835726b25a23419b15614a127058046029013,0x89a7ab67957846b35634825b24a23719b15a147126068045029013,0x89a7ab67956b47836834525a24b23719b15714a126058046029013,0x7ab78956848a46b35729b25a24723619a16715b134069045038012,0x7ab78956848a46b35729a25b24723619b16715a134069045038012,0x7ab78956748a45b36829b25a24623719a16b147135069058034012,0x7ab78956b48a45736829b25a24623719a16714b135069058034012,0x7895ab56748a47b36829a26b24523719b17a146135069058034012,0x78967b5ab48a45736829a25624b23719b17a146135069058034012,0x7895ab56748a46b36834729a27b23519b17a145126069058024013,0x7895ab56748a46b36834729b27a23519a17b145126069058024013,0x7ab78956748a45b36834729a26b23519b15a146127069058024013,0x9ab78956748a45b36834727a26b23517b15a146129069058024013,0x78967b5ab48a45636834729b27a23519a15714b126069058024013,0x9ab78957b48a45636834727a26b23516715a14b129069058024013,0x7895ab56748a47b36834529a26b23719b17a146125069058024013,0x9ab78956748a47b36834526b25a23717a15b146129069058024013,0x7ab78956748a46b36834529a25b23719b15a147126069058024013,0x7ab78956748a46b36834529b25a23719a15b147126069058024013,0x7ab78956b48a46736834529b25a23719a15714b126069058024013,0x9ab78957b48a46736834526b25a23717a15614b129069058024013,0x78958a57b4ab46836729a26b24723519b17a156134069045038012,0x78967b58a4ab46835729a25b24723619b17a156134069045038012,0x9ab78958a56746845b34727b24a23617a16b135129069038025014,0x9ab78958a56747b46834526b24a23717a15b136129069038025014,0x7ab78958a46845b35634729b26724a19a16b157123069038025014,0x7ab78958a56746845b34729b24a23619a16b135127069038025014,0x89a5ab57847b46836727926b24a23519b17a156134069045038012,0x89a7ab56847846b35727925b24a23619b16715a134069045038012,0x89a79b57a56847845b34626b24a2371ab167135129069038025014,0x89a67857a56b47b45834629b24a2371ab179135126069038025014,0x89a67b57a56847845b34629b24a2371ab179135126069038025014,0x89a67b57a47845b36829b25624a2371ab179146135069058034012,0x89a5ab56747b46837829b27a24523617916b14a135069058034012,0x89a7ab56746845b37829b25a24723617916b14a135069058034012,0x89a7ab56747845b36829b25a24623717916b14a135069058034012,0x89a57a56b47b4683782ab27924523619b16714a135069058034012,0x89a7ab56b46845737827925a24b23619b16714a135069058034012,0x89a79b56b47a4683783452ab25723616715a14b129069058024013,0x89a79b57a47846b3683452ab25623716715b14a129069058024013,0x89a79b67847a45b35634826b25a2371ab157146129069058024013,0x89a67857b47a46b35634829b25a2371ab179145126069058024013,0x89a7ab56747846b36834529b25a23717915b14a126069058024013,0x89a7ab67846b45735634829b25a23717915b14a126069058024013,0x89a67b57a4ab47836834529b25623717915b14612a069058024013,0x89a67b5ab47a46837834529b25723617915614b12a069058024013,0x89a57a56b47b4683783452ab27923619b16714a125069058024013,0x89a67b57a4ab46837834527925b23619b15614712a069058024013,0x69b67857a48a47b35834629a25b2371ab179145126089056024013,0x9ab67857a48a47b35834626925b23717916b14512a089056024013,0x79b67857a48a45b35834629a26b2371ab169147125089056024013,0x79b67857a48a45b3583462ab26923719a16b147125089056024013,0x79b6785ab48a45735834629a26b23717a16914b125089056024013,0x7ab69b67848a45735834629a25b23717915a14b126089056024013,0x79a67856b48a47b35834629b25a2371ab169157124089045026013,0x69b67857a48a47b35834629a25b2371ab179156124089045026013,0x69b67857a48a47b35829a25b2462371ab179145136089056034012,0x7ab69b67848a45735829a25b24623717915a14b136089056034012,0x79a67857b48a46b3582ab26924523719b15a147136089056034012,0x79b67857a48a46b3582ab26924523719a15b147136089056034012,0x79a67856b48a47b35829b25a2462371ab169157134089045036012,0x69b67857a48a47b35829a25b2462371ab179156134089045036012,0x79a67857b48a46b35834729b25a2361ab169145127089056024013,0x79b67857a48a46b35834729a25b2361ab169145127089056024013,0x79a6785ab48a46b35834729b25723617b16914512a089056024013,0x9ab67857a48a46b35834727925b23617b16914512a089056024013,0x79b6785ab48a46b35834729a25723617a16914512b089056024013,0x9ab67857b48a46b35834727925a23617a16914512b089056024013,0x69b67857a48a45b35834729a27b2361ab179146125089056024013,0x69b67857a48a45b3583472ab27923619a17b146125089056024013,0x79a69b67848a45b35834727b25a2361ab157146129089056024013,0x7ab69b67848a45b35834727925a23619a15714612b089056024013,0x79a69b67848a45b3583472ab25723617b15a146129089056024013,0x7ab69b67848a45b35834729a25723617915a14612b089056024013,0x69b67857a48a45b35834729a27b2461ab179156123089036025014,0x9ab67857b48a45635834727a26924b17916b15a123089036025014,0x9ab67957848a47b45636827a25b23416b15a137129089035026014,0x79a69b57848a46745b36827b25a2341ab156137129089035026014,0x7ab69b57848a46745b36827925a23419a15613712b089035026014,0x6795ab57848a47b36834529a26b23719b17a146125089056024013,0x9ab67957848a47b36834526b25a23717a15b146129089056024013,0x7ab67957848a46b36834529a25b23719b15a147126089056024013,0x7ab67957848a46b36834529b25a23719a15b147126089056024013,0x79b5ab57848a46736834529a26b23717a16914b125089056024013,0x7ab69b57848a46736834529a25b23717915a14b126089056024013,0x6795ab57848a47b36829a26b24523719b17a146135089056034012,0x79b5ab57848a46736829a26b24523717a16914b135089056034012,0x79a67b57848a45b36829b25a2462371ab169147135089056034012,0x7ab67957848a45b36829b25a24623719a16b147135089056034012,0x6795ab57848a46b36834729a27b23519b17a145126089056024013,0x6795ab57848a46b36834729b27a23519a17b145126089056024013,0x79a5ab57848a46b36834727b26923519b16714512a089056024013,0x79b5ab57848a46b36834727a26923519a16714512b089056024013,0x79a5ab57848a46b36834729b26723517b16914512a089056024013,0x79b5ab57848a46b36834729a26723517a16914512b089056024013,0x79a67b57848a45b3683472ab26923519b15a146127089056024013,0x7ab67957848a45b36834729a26b23519b15a146127089056024013,0x79a69b57848a45b3683472ab26723517b15a146129089056024013,0x9ab67957848a45b36834727a26b23517b15a146129089056024013,0x7ab69b57848a45b36834729a26723517915a14612b089056024013,0x9ab67b57848a45b36834727a26923517915a14612b089056024013,0x6795ab57848a46b36834729a27b23519b17a156124089045026013,0x6795ab57848a46b36834729b27a23519a17b156124089045026013,0x7ab67957856b48a36834729a24b23519b15a146127089045026013,0x9ab67957856b48a36834727a24b23517b15a146129089045026013,0x7ab69b57848a45636834727925a24b19a16715b123089035026014,0x9ab67b57848a45636834727925a24b17a16915b123089035026014,0x69b57a56848a46745b37829a27b2341ab179135126089036025014,0x79b57a56848a46745b37829a26b2341ab169135127089036025014,0x9ab57a56848a46745b37827926b23417b16913512a089036025014,0x9ab57b56848a46737834527a26924b17916b15a123089036025014,0x79a67b56848a45b37834629b25a2471ab169157123089035026014,0x7ab67956848a45b37834629b25a24719a16b157123089035026014,0x69b57a56848a47b3783462ab27924519a16715b123089035026014,0x7ab69b56848a45737834627925a24b19a16715b123089035026014,0x9ab67b56848a45737834627925a24b17a16915b123089035026014,0x7ab67956848a46b45737829a25b23419b15a136127089035026014,0x9ab67956848a46b45737827a25b23417b15a136129089035026014,0x7ab67956848a46b45737829b25a23419a15b136127089035026014,0x9ab67956848a46b45737827b25a23417a15b136129089035026014,0x69b57a56848a46745b37829a27b2341ab179136125089035026014,0x69b57a56848a46745b3782ab27923419a17b136125089035026014,0x79a69b56848a46745b37827b25a2341ab157136129089035026014,0x7ab69b56848a46745b37827925a23419a15713612b089035026014,0x79a69b56848a46745b3782ab25723417b15a136129089035026014,0x7ab69b56848a46745b37829a25723417915a13612b089035026014,0x79b5ab56848a46737827a26924b23519a16b157134089045036012,0x9ab57b56848a46737827a26924b23517916b15a134089045036012,0x69b57a56848a47b3783462ab27923519a16715b124089045026013,0x6795ab56848a47b37834629b27a23519a16b157124089045026013,0x9ab67957b56848a37834627a24b23516b15a147129089045026013,0x9ab67b57a56848a37834627924b23516915b14712a089045026013,0x79b67858a47a46b35634829a25b2371ab169157124089045026013,0x79a69b67858a47b35634825b24a2371ab157146129089045026013,0x79a69b67858a47b45634825b24a2371ab157136129089035026014,0x69b67858a57b47a45634829a24b2371ab179136125089035026014,0x69b67858a57b47a45634829a24b2371ab179135126089036025014,0x9ab67858a57b47a45634826924b23717916b13512a089036025014,0x69b67858a47a45b35734829a27b2361ab179146125089056024013,0x69b67858a47a45b3573482ab27923619a17b146125089056024013,0x79b67858a47a46b35734829a25b2361ab169145127089056024013,0x9ab67858a47a46b35734827925b23617b16914512a089056024013,0x69b67858a47a45b35734829a27b2461ab179156123089036025014,0x79a58a57b47846b3683452ab26923719b16714a125089056024013,0x67958a57b4ab47836834529a26b23719b17a146125089056024013,0x7ab67958a47846b36834529a25b23719b15714a126089056024013,0x79a67b58a4ab47836834526925b23719b15714612a089056024013,0x79a58a57b47846b3682ab26924523719b16714a135089056034012,0x67958a57b4ab47836829a26b24523719b17a146135089056034012,0x69b58a56747a46845b37829a27b2341ab179135126089036025014,0x79b58a56747a46845b37829a26b2341ab169135127089036025014,0x9ab58a56747a46845b37827926b23417b16913512a089036025014,0x69b58a56747a46845b37829a27b2341ab179136125089035026014,0x69b58a56747a46845b3782ab27923419a17b136125089035026014,0x69b58a57b47a46837834529a26724b1ab179156123089036025014,0x79a58a56b47b46837834529b26724a1ab169157123089036025014,0x79b58a56b47a46837834529a26724b1ab169157123089036025014,0x67958a57b4ab46837834529b27a23619a16b147125089056024013,0x79a67b58a4ab46837834529b25723616915b14712a089056024013,0x9ab67958a47b46837834527a25b23616b15714a129089056024013,0x79a69b58a47b4683783452ab25723616715b14a129089056024013,0x69b58a57b47a4683783452ab27923619a16714b125089056024013,0x9ab67b58a47a46837834527925b23616915714b12a089056024013,0x79a67b58a46845b37829b25724a2361ab169147135089056034012,0x67958a57b4ab46837829b27a24523619a16b147135089056034012,0x7ab67958a46845b37829b25724a23619a16b147135089056034012,0x69b58a57b47a4683782ab27924523619a16714b135089056034012,0x7ab69b58a46845737827925b24a23619a16714b135089056034012,0x9ab67b58a46845737827925b24a23617a16914b135089056034012,0x69b58a57b47a46837829a26724b2351ab179156134089045036012,0x67958a57b4ab46837829a26b24723519b17a156134089045036012,0x79a58a56b47b46837829b26724a2351ab169157134089045036012,0x79b58a56b47a46837829a26724b2351ab169157134089045036012,0x79a67b58a4ab46837835629b25723416915b14712a089045026013,0x79a69b58a47b4683783562ab25723416715b14a129089045026013,0x9ab78a57b56846b36734827924a23516915a14712b089045026013,0x9ab78a56846745b35734827926b24a17b16915a123089036025014,0x78a69b57b4ab46835834727925a23619a16714512b089056024013,0x78a6795ab47b46835829b25624a23719a16b157134089045036012,0x78a67957b4ab46835834729b25a23619a16b145127089056024013,0x78a6795ab47b46835829a26b24523719b15714a136089056034012,0x78a67957b4ab46835829a26b24523719b15a147136089056034012,0x9ab78a67946845b35834727b25a23616b15714a129089056024013,0x9ab78a56746845b35834727926b24a17b16915a123089036025014,0x9ab78a67b46845b35834727925a23616915714a12b089056024013,0x9ab78a56747b46835826925b24a23717916b15a134089045036012,0x9ab78a67b46845735826925a24b23717915b14a136089056034012,0x9ab78a67b46845735826925b24a23717915a14b136089056034012,0x9ab78a57b46745836826925a24b23717916b14a135089056034012,0x78a6795ab46b45836834729a27b23519b15714a126089056024013,0x79b78a5ab46b45836834729a26723516915714a12b089056024013,0x78a67957b4ab45836834729a26b23519b15a146127089056024013,0x78a69b57b4ab45836834729a26723517915a14612b089056024013,0x78a67957b4ab45836829b25a24623719a16b147135089056034012]
theorem sub18_38 : reps18_38 ⊆ reps18_38 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_38_0 : Remainder graph18_38.1 s18_38_0 18 reps18_38 :=
    close reps18_38 [x15,x11,x13,x14,x19,x22,x27,x25,x28,x41,x40,x43,x45,x47,x46,x49,x52,x53,x51,x60,x57] [246110454703131909026506939465755, 246110459236603732581366348546191] sub18_38 (by decide +kernel)
  theorem end18_38_1 : Remainder graph18_38.1 s18_38_1 18 reps18_38 :=
    close reps18_38 [x39,x11,x13,x14,x16,x19,x22,x27,x25,x28,x41,x43,x45,x47,x46,x49,x53,x60,x58] [246110459236603732581366348546175, 246110459236603732581366348546053, 246110459236603732581366348546068, 246110459235496927936927669321943] sub18_38 (by decide +kernel)
  theorem end18_38_2 : Remainder graph18_38.1 s18_38_2 18 reps18_38 :=
    close reps18_38 [x15,x11,x13,x16,x19,x22,x23,x27,x41,x40,x43,x45,x47,x46,x52,x53,x60,x57] [246110454702025104382068260241446, 246110454703131909026506939465750, 246110459235496927936927669321947, 246110459236603732581366348546078] sub18_38 (by decide +kernel)
  theorem end18_38_3 : Remainder graph18_38.1 s18_38_3 18 reps18_38 :=
    close reps18_38 [x15,x11,x13,x16,x19,x23,x27,x39,x41,x40,x43,x45,x47,x46,x49,x52,x53,x60,x57,x63] [246110454702025104382068260241447, 246110454703131909026506939465751, 246110459236603732581366348546076, 246110459236603732581366348546257, 246110459236603732581366348546079, 246110454703131909026506939465742, 246110459235496927936927669321968, 246110454702025104382068260241449] sub18_38 (by decide +kernel)
  theorem end18_38_4 : Remainder graph18_38.1 s18_38_4 18 reps18_38 :=
    close reps18_38 [x22,x13,x14,x15,x16,x19,x23,x27,x39,x41,x47,x52,x53,x51,x60,x63,x58] [246110454703131909026506939465915, 246110454702025104382068260241448, 246110459236603732581366348546067, 246110454702025104382068260241637] sub18_38 (by decide +kernel)
end
private def u18_38_5x0 := Classify.Keys.row 5 0x019026035048368
private def u18_38_5x1 := Classify.Keys.row 5 0x019026035048378
private def u18_38_5x1x0 := Classify.Keys.row 6 0x019026035048378123
private def u18_38_5x1x0x0 := Classify.Keys.row 7 0x019026035048378123346
private def u18_38_5x1x0x0x0 := Classify.Keys.row 8 0x019026035048378123346568
private def u18_38_5x1x0x0x1 := Classify.Keys.row 8 0x019026035048378123346689
private def u18_38_5x1x1 := Classify.Keys.row 6 0x019026035048378234
private def u18_38_5x1x1x0 := Classify.Keys.row 7 0x019026035048378234136
private def u18_38_5x1x1x0x0 := Classify.Keys.row 8 0x019026035048378234136568
private def u18_38_5x1x1x0x1 := Classify.Keys.row 8 0x019026035048378234136689
private def u18_38_6x0 := Classify.Keys.row 5 0x019025038046689
private def u18_38_6x0x0 := Classify.Keys.row 6 0x019025038046689458
private def u18_38_6x0x1 := Classify.Keys.row 6 0x019025038046689478
private def u18_38_6x0x2 := Classify.Keys.row 6 0x01902503804668948a
private def u18_38_6x1 := Classify.Keys.row 5 0x019025038046789
private def u18_38_6x2 := Classify.Keys.row 5 0x01902503804689a
private def u18_38_6x2x0 := Classify.Keys.row 6 0x01902503804689a458
private def u18_38_6x2x1 := Classify.Keys.row 6 0x01902503804689a478
private def u18_38_7x0 := Classify.Keys.row 5 0x019025036048358
private def u18_38_7x0x0 := Classify.Keys.row 6 0x019025036048358678
private def u18_38_7x0x1 := Classify.Keys.row 6 0x019025036048358689
private def u18_38_7x1 := Classify.Keys.row 5 0x019025036048378
private def u18_38_7x1x0 := Classify.Keys.row 6 0x019025036048378123
private def u18_38_7x1x0x0 := Classify.Keys.row 7 0x019025036048378123345
private def u18_38_7x1x0x0x0 := Classify.Keys.row 8 0x019025036048378123345568
private def u18_38_7x1x0x0x1 := Classify.Keys.row 8 0x01902503604837812334558a
private def u18_38_7x1x1 := Classify.Keys.row 6 0x019025036048378234
private def u18_38_7x1x1x0 := Classify.Keys.row 7 0x019025036048378234135
private def u18_38_8x0 := Classify.Keys.row 5 0x019025034068358
private def u18_38_8x0x0 := Classify.Keys.row 6 0x019025034068358789
private def u18_38_8x0x1 := Classify.Keys.row 6 0x01902503406835889a
private def u18_38_8x1 := Classify.Keys.row 5 0x019025034068378
private def u18_38_9x0 := Classify.Keys.row 5 0x019023048056358
private def u18_38_9x0x0 := Classify.Keys.row 6 0x019023048056358678
private def u18_38_9x0x0x0 := Classify.Keys.row 7 0x01902304805635867889a
private def u18_38_9x0x0x0x0 := Classify.Keys.row 8 0x01902304805635867889a136
private def u18_38_9x0x0x0x1 := Classify.Keys.row 8 0x01902304805635867889a346
private def u18_38_9x0x1 := Classify.Keys.row 6 0x019023048056358689
private def u18_38_9x1 := Classify.Keys.row 5 0x019023048056368
private def u18_38_9x1x0 := Classify.Keys.row 6 0x019023048056368789
private def u18_38_9x1x1 := Classify.Keys.row 6 0x01902304805636889a
private def u18_38_9x2 := Classify.Keys.row 5 0x019023048056378
private def u18_38_14x0 := Classify.Keys.row 5 0x016025034089358
private def u18_38_14x1 := Classify.Keys.row 5 0x016025034089368
private def u18_38_14x1x0 := Classify.Keys.row 6 0x016025034089368123
private def u18_38_14x1x1 := Classify.Keys.row 6 0x016025034089368237
private def u18_38_14x2 := Classify.Keys.row 5 0x016025034089378
private def u18_38_14x2x0 := Classify.Keys.row 6 0x016025034089378123
private def u18_38_14x2x1 := Classify.Keys.row 6 0x016025034089378135
private def u18_38_26x0 := Classify.Keys.row 8 0x015024036089134235378468
private def u18_38_26x1 := Classify.Keys.row 8 0x015024036089134235378568
private def u18_38_28x0 := Classify.Keys.row 8 0x015024036089123345378468
private def u18_38_28x1 := Classify.Keys.row 8 0x01502403608912334537848a
private def u18_38_29x0 := Classify.Keys.row 5 0x015023048069789
private def u18_38_29x1 := Classify.Keys.row 5 0x01502304806989a
private def u18_38_29x1x0 := Classify.Keys.row 6 0x01502304806989a358
private def u18_38_29x1x1 := Classify.Keys.row 6 0x01502304806989a368
private def u18_38_29x1x2 := Classify.Keys.row 6 0x01502304806989a378
private def u18_38_30x0 := Classify.Keys.row 5 0x015023046089134
private def u18_38_30x0x0 := Classify.Keys.row 6 0x015023046089134358
private def u18_38_30x0x1 := Classify.Keys.row 6 0x015023046089134368
private def u18_38_30x0x1x0 := Classify.Keys.row 7 0x015023046089134368357
private def u18_38_30x0x2 := Classify.Keys.row 6 0x015023046089134378
private def u18_38_30x1 := Classify.Keys.row 5 0x015023046089136
private def u18_38_30x1x0 := Classify.Keys.row 6 0x015023046089136568
private def u18_38_30x1x0x0 := Classify.Keys.row 7 0x015023046089136568348
private def u18_38_30x1x0x1 := Classify.Keys.row 7 0x015023046089136568378
private def u18_38_30x1x1 := Classify.Keys.row 6 0x015023046089136678
private def u18_38_30x2 := Classify.Keys.row 5 0x015023046089137
private def u18_38_30x2x0 := Classify.Keys.row 6 0x015023046089137345
private def u18_38_30x2x1 := Classify.Keys.row 6 0x015023046089137348
private def u18_38_35x0 := Classify.Keys.row 8 0x012036045089135234378468
private def u18_38_35x1 := Classify.Keys.row 8 0x01203604508913523437848a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_38_5x0 : Remainder graph18_38.1 u18_38_5x0 18 reps18_38 :=
    close reps18_38 [x60,x12,x21,x30,x47,x53,x15,x39,x45,x27,x11,x13,x14,x19,x20,x22,x23,x28,x29,x38,x43,x44,x49,x50,x65] [246110459236603732581366348546054, 246110459236603732581366348546066, 246110459236603732581366348546061, 946151867465104762348407095820335, 246110459236603732581366348546069, 246110459236603732581366348546063, 246110459236603732581366348546177, 246110454703131909026506939465856, 246110454702025104382068260241636, 246110454703131909026506939465914, 246110454702025104382068260241618, 246110454702025104382068260241626, 246110459236603732581366348546185, 246110454703131909026506939465869, 246110454702025104382068260241658, 246110454702025104382068260241642] sub18_38 (by decide +kernel)
  private theorem end18_38_5x1x0x0x0 : Remainder graph18_38.1 u18_38_5x1x0x0x0 18 reps18_38 :=
    close reps18_38 [x60,x15,x53,x13,x14,x16,x19,x22,x23,x27,x25,x28,x38,x40,x43,x46,x49,x58] [246110459235496927936927669321959, 246110454702025104382068260241638, 246110459236603732581366348546247, 246110454702025104382068260241635, 246110454703131909026506939465926, 246110454703131909026506939465913, 246110459235496927936927669321945, 246110454702025104382068260241624, 246110459236603732581366348546195, 246110454703131909026506939465880, 246110454703131909026506939465874, 246110454702025104382068260241628] sub18_38 (by decide +kernel)
  private theorem end18_38_5x1x0x0x1 : Remainder graph18_38.1 u18_38_5x1x0x0x1 18 reps18_38 :=
    close reps18_38 [x47,x15,x45,x51,x27,x57,x63,x13,x14,x16,x19,x22,x23,x25,x28,x38,x40,x43] [246110459235496927936927669321781, 246110459235496927936927669321784, 946151867465104762348407095820309, 246110459235496927936927669321785, 246110459235496927936927669321782, 246110459236603732581366348546092] sub18_38 (by decide +kernel)
  private theorem end18_38_5x1x0x0 : Remainder graph18_38.1 u18_38_5x1x0x0 18 reps18_38 := by
    apply split_at [x52]
    have h : ends graph18_38.1 u18_38_5x1x0x0 [x52] = [u18_38_5x1x0x0x0,u18_38_5x1x0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_5x1x0x0x0,List.forall_mem_cons.mpr ⟨end18_38_5x1x0x0x1,(by simp)⟩⟩
  private theorem end18_38_5x1x0 : Remainder graph18_38.1 u18_38_5x1x0 18 reps18_38 := by
    apply split_at [x30]
    have h : ends graph18_38.1 u18_38_5x1x0 [x30] = [u18_38_5x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_5x1x0x0,(by simp)⟩
  private theorem end18_38_5x1x1x0x0 : Remainder graph18_38.1 u18_38_5x1x1x0x0 18 reps18_38 :=
    close reps18_38 [x60,x39,x53,x11,x13,x14,x16,x19,x23,x27,x25,x28,x38,x40,x43,x46,x49,x58] [246110459236603732581366348546239, 246110459235496927936927669321972, 246110459236603732581366348546254, 246110454702025104382068260241655, 246110459235496927936927669321967, 246110454702025104382068260241640, 246110454703131909026506939465862, 246110454703131909026506939465854, 246110454702025104382068260241621, 246110454702025104382068260241622, 246110454703131909026506939465861, 246110454703131909026506939465867] sub18_38 (by decide +kernel)
  private theorem end18_38_5x1x1x0x1 : Remainder graph18_38.1 u18_38_5x1x1x0x1 18 reps18_38 :=
    close reps18_38 [x47,x39,x45,x51,x27,x57,x63,x11,x13,x14,x16,x19,x23,x25,x28,x40,x43] [946151867465104762348407095820311, 246110459236603732581366348546096, 246110459236603732581366348546094, 246110459236603732581366348546099, 946151867465104762348407095820310, 246110459236603732581366348546095] sub18_38 (by decide +kernel)
  private theorem end18_38_5x1x1x0 : Remainder graph18_38.1 u18_38_5x1x1x0 18 reps18_38 := by
    apply split_at [x52]
    have h : ends graph18_38.1 u18_38_5x1x1x0 [x52] = [u18_38_5x1x1x0x0,u18_38_5x1x1x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_5x1x1x0x0,List.forall_mem_cons.mpr ⟨end18_38_5x1x1x0x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_38_5x1x1 : Remainder graph18_38.1 u18_38_5x1x1 18 reps18_38 := by
    apply split_at [x12]
    have h : ends graph18_38.1 u18_38_5x1x1 [x12] = [u18_38_5x1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_5x1x1x0,(by simp)⟩
  private theorem end18_38_5x1 : Remainder graph18_38.1 u18_38_5x1 18 reps18_38 := by
    apply split_at [x21]
    have h : ends graph18_38.1 u18_38_5x1 [x21] = [u18_38_5x1x0,u18_38_5x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_5x1x0,List.forall_mem_cons.mpr ⟨end18_38_5x1x1,(by simp)⟩⟩
  theorem end18_38_5 : Remainder graph18_38.1 s18_38_5 18 reps18_38 := by
    apply split_at [x34]
    have h : ends graph18_38.1 s18_38_5 [x34] = [u18_38_5x0,u18_38_5x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_5x0,List.forall_mem_cons.mpr ⟨end18_38_5x1,(by simp)⟩⟩
  private theorem end18_38_6x0x0 : Remainder graph18_38.1 u18_38_6x0x0 18 reps18_38 :=
    close reps18_38 [x61,x27,x63,x64,x30,x31,x32,x12,x21,x13,x22,x43,x44,x45,x14,x49,x50,x15,x24,x11] [246110459235496927936927669321830, 246110459235496927936927669321829, 246110459236603732581366348546146, 246110459236603732581366348546142, 246110454703131909026506939465820, 246110454703131909026506939465818] sub18_38 (by decide +kernel)
  private theorem end18_38_6x0x1 : Remainder graph18_38.1 u18_38_6x0x1 18 reps18_38 :=
    close reps18_38 [x47,x27,x57,x63,x30,x32,x12,x21,x31,x13,x22,x38,x43,x15,x24,x45,x51,x11,x14,x16,x19,x46] [246110459235496927936927669321770, 946151867465104762348407095820288, 246110459236603732581366348546082, 246110459236603732581366348546083, 246110459235496927936927669321765, 246110459235496927936927669321764, 246110459236603732581366348546074, 246110459236603732581366348546073] sub18_38 (by decide +kernel)
  private theorem end18_38_6x0x2 : Remainder graph18_38.1 u18_38_6x0x2 18 reps18_38 :=
    close reps18_38 [x47,x63,x27,x64,x30,x32,x12,x21,x31,x13,x22,x38,x44,x15,x24,x45,x55,x19,x49] [246110454703131909026506939465761, 246110454703131909026506939465760, 246110454703131909026506939465752, 246110454703131909026506939465757] sub18_38 (by decide +kernel)
  private theorem end18_38_6x0 : Remainder graph18_38.1 u18_38_6x0 18 reps18_38 := by
    apply split_at [x41]
    have h : ends graph18_38.1 u18_38_6x0 [x41] = [u18_38_6x0x0,u18_38_6x0x1,u18_38_6x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_6x0x0,List.forall_mem_cons.mpr ⟨end18_38_6x0x1,List.forall_mem_cons.mpr ⟨end18_38_6x0x2,(by simp)⟩⟩⟩
  private theorem end18_38_6x1 : Remainder graph18_38.1 u18_38_6x1 18 reps18_38 :=
    close reps18_38 [x52,x41,x27,x53,x63,x12,x21,x30,x31,x32,x11,x13,x14,x15,x16,x19,x22,x24,x25,x28,x38,x40,x46,x49,x51,x58] [946151867465104762348407095820330, 946151867465104762348407095820328, 246110454703131909026506939465728, 946151867465104762348407095820329, 246110454703131909026506939465745, 946151867465104762348407095820341, 246110454703131909026506939465737, 946151867465104762348407095820342, 246110454703131909026506939465739, 246110454703131909026506939465744] sub18_38 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_38_6x2x0 : Remainder graph18_38.1 u18_38_6x2x0 18 reps18_38 :=
    close reps18_38 [x52,x27,x53,x64,x30,x31,x12,x21,x32,x43,x13,x22,x44,x49,x14,x45,x50,x19,x28,x65,x11,x15,x20] [246110454703131909026506939465910, 246110454703131909026506939465882, 246110459236603732581366348546206, 246110454703131909026506939465904, 246110454702025104382068260241645, 246110454703131909026506939465936, 246110459236603732581366348546245, 246110454703131909026506939465923] sub18_38 (by decide +kernel)
  private theorem end18_38_6x2x1 : Remainder graph18_38.1 u18_38_6x2x1 18 reps18_38 :=
    close reps18_38 [x47,x27,x53,x57,x30,x12,x21,x31,x32,x43,x13,x22,x38,x19,x28,x49,x58,x11,x14,x15,x16,x46] [246110459236603732581366348546232, 246110454703131909026506939465906, 246110454703131909026506939465916, 246110454703131909026506939465933, 246110459236603732581366348546241, 246110459235496927936927669321974, 246110454703131909026506939465881, 246110459236603732581366348546193] sub18_38 (by decide +kernel)
  private theorem end18_38_6x2 : Remainder graph18_38.1 u18_38_6x2 18 reps18_38 := by
    apply split_at [x41]
    have h : ends graph18_38.1 u18_38_6x2 [x41] = [u18_38_6x2x0,u18_38_6x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_6x2x0,List.forall_mem_cons.mpr ⟨end18_38_6x2x1,(by simp)⟩⟩
  theorem end18_38_6 : Remainder graph18_38.1 s18_38_6 18 reps18_38 := by
    apply split_at [x60]
    have h : ends graph18_38.1 s18_38_6 [x60] = [u18_38_6x0,u18_38_6x1,u18_38_6x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_6x0,List.forall_mem_cons.mpr ⟨end18_38_6x1,List.forall_mem_cons.mpr ⟨end18_38_6x2,(by simp)⟩⟩⟩
  private theorem end18_38_7x0x0 : Remainder graph18_38.1 u18_38_7x0x0 18 reps18_38 :=
    close reps18_38 [x60,x12,x21,x30,x45,x14,x38,x46,x49,x53,x15,x24,x39,x27,x57,x11,x13,x16,x19,x22,x25,x28,x40,x43] [246110459235496927936927669321971, 246110459236603732581366348546238, 246110454703131909026506939465902, 246110459236603732581366348546214, 246110454702025104382068260241631, 246110454703131909026506939465909, 246110454703131909026506939465887, 246110454703131909026506939465922, 246110459236603732581366348546244, 246110459236603732581366348546208] sub18_38 (by decide +kernel)
  private theorem end18_38_7x0x1 : Remainder graph18_38.1 u18_38_7x0x1 18 reps18_38 :=
    close reps18_38 [x61,x12,x21,x30,x27,x63,x64,x45,x14,x38,x49,x50,x15,x24,x39,x55,x11,x13,x19,x20,x22,x43,x44] [246110459235496927936927669321832, 246110459235496927936927669321831, 246110454703131909026506939465817, 246110459236603732581366348546131, 246110459236603732581366348546132, 246110459236603732581366348546145, 246110459236603732581366348546129, 246110454703131909026506939465810, 246110454703131909026506939465823, 246110459236603732581366348546144] sub18_38 (by decide +kernel)
  private theorem end18_38_7x0 : Remainder graph18_38.1 u18_38_7x0 18 reps18_38 := by
    apply split_at [x52]
    have h : ends graph18_38.1 u18_38_7x0 [x52] = [u18_38_7x0x0,u18_38_7x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_7x0x0,List.forall_mem_cons.mpr ⟨end18_38_7x0x1,(by simp)⟩⟩
  private theorem end18_38_7x1x0x0x0 : Remainder graph18_38.1 u18_38_7x1x0x0x0 18 reps18_38 :=
    close reps18_38 [x60,x14,x46,x49,x13,x15,x16,x19,x22,x24,x27,x25,x28,x39,x40,x43,x53,x57] [246110454703131909026506939465879, 246110454703131909026506939465905, 246110459236603732581366348546197, 246110454703131909026506939465931, 246110459236603732581366348546249, 246110459236603732581366348546204] sub18_38 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_38_7x1x0x0x1 : Remainder graph18_38.1 u18_38_7x1x0x0x1 18 reps18_38 :=
    close reps18_38 [x60,x14,x45,x46,x13,x19,x15,x16,x22,x27,x28,x24,x25,x43,x39,x40,x63,x57] [246110459235496927936927669321787, 946151867465104762348407095820304, 246110459235496927936927669321786, 946151867465104762348407095820303, 246110459236603732581366348546093, 946151867465104762348407095820305] sub18_38 (by decide +kernel)
  private theorem end18_38_7x1x0x0 : Remainder graph18_38.1 u18_38_7x1x0x0 18 reps18_38 := by
    apply split_at [x47]
    have h : ends graph18_38.1 u18_38_7x1x0x0 [x47] = [u18_38_7x1x0x0x0,u18_38_7x1x0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_7x1x0x0x0,List.forall_mem_cons.mpr ⟨end18_38_7x1x0x0x1,(by simp)⟩⟩
  private theorem end18_38_7x1x0 : Remainder graph18_38.1 u18_38_7x1x0 18 reps18_38 := by
    apply split_at [x30]
    have h : ends graph18_38.1 u18_38_7x1x0 [x30] = [u18_38_7x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_7x1x0x0,(by simp)⟩
  private theorem end18_38_7x1x1x0 : Remainder graph18_38.1 u18_38_7x1x1x0 18 reps18_38 :=
    close reps18_38 [x47,x60,x11,x13,x15,x16,x19,x27,x24,x25,x28,x38,x39,x40,x43,x45,x46,x49,x53,x57,x63] [246110454703131909026506939465863, 246110459236603732581366348546240, 246110454703131909026506939465859, 246110459235496927936927669321973, 246110459236603732581366348546231, 246110454703131909026506939465890, 946151867465104762348407095820306, 946151867465104762348407095820307, 246110459236603732581366348546100, 246110459236603732581366348546098, 946151867465104762348407095820308, 246110459236603732581366348546091] sub18_38 (by decide +kernel)
  private theorem end18_38_7x1x1 : Remainder graph18_38.1 u18_38_7x1x1 18 reps18_38 := by
    apply split_at [x12]
    have h : ends graph18_38.1 u18_38_7x1x1 [x12] = [u18_38_7x1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_7x1x1x0,(by simp)⟩
  private theorem end18_38_7x1 : Remainder graph18_38.1 u18_38_7x1 18 reps18_38 := by
    apply split_at [x21]
    have h : ends graph18_38.1 u18_38_7x1 [x21] = [u18_38_7x1x0,u18_38_7x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_7x1x0,List.forall_mem_cons.mpr ⟨end18_38_7x1x1,(by simp)⟩⟩
  theorem end18_38_7 : Remainder graph18_38.1 s18_38_7 18 reps18_38 := by
    apply split_at [x34]
    have h : ends graph18_38.1 s18_38_7 [x34] = [u18_38_7x0,u18_38_7x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_7x0,List.forall_mem_cons.mpr ⟨end18_38_7x1,(by simp)⟩⟩
  private theorem end18_38_8x0x0 : Remainder graph18_38.1 u18_38_8x0x0 18 reps18_38 :=
    close reps18_38 [x41,x12,x21,x32,x27,x53,x63,x14,x38,x45,x46,x49,x11,x13,x15,x16,x19,x22,x24,x25,x28,x39,x40,x51,x58] [946151867465104762348407095820325, 946151867465104762348407095820324, 246110454703131909026506939465735, 946151867465104762348407095820344, 946151867465104762348407095820326, 946151867465104762348407095820327, 246110454703131909026506939465738, 946151867465104762348407095820347, 946151867465104762348407095820345, 946151867465104762348407095820346] sub18_38 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_38_8x0x1 : Remainder graph18_38.1 u18_38_8x0x1 18 reps18_38 :=
    close reps18_38 [x41,x12,x21,x32,x27,x53,x64,x49,x14,x38,x45,x50,x19,x28,x43,x65,x11,x13,x15,x20,x22,x39] [246110459236603732581366348546213, 246110454703131909026506939465901, 246110459235496927936927669321969, 246110459236603732581366348546237, 246110454702025104382068260241633, 246110454702025104382068260241629, 246110459236603732581366348546186, 246110459236603732581366348546180, 246110459235496927936927669321961, 246110459235496927936927669321977, 246110459236603732581366348546188, 246110454703131909026506939465864] sub18_38 (by decide +kernel)
  private theorem end18_38_8x0 : Remainder graph18_38.1 u18_38_8x0 18 reps18_38 := by
    apply split_at [x60]
    have h : ends graph18_38.1 u18_38_8x0 [x60] = [u18_38_8x0x0,u18_38_8x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_8x0x0,List.forall_mem_cons.mpr ⟨end18_38_8x0x1,(by simp)⟩⟩
  private theorem end18_38_8x1 : Remainder graph18_38.1 u18_38_8x1 18 reps18_38 :=
    close reps18_38 [x60,x12,x21,x31,x41,x27,x53,x57,x11,x13,x14,x15,x16,x19,x22,x24,x25,x28,x39,x40,x43,x45,x46,x49] [246110454703131909026506939465903, 246110459236603732581366348546203, 246110459236603732581366348546248, 246110454703131909026506939465930, 246110459236603732581366348546196, 246110454703131909026506939465878, 246110454702025104382068260241660, 246110454702025104382068260241646, 246110459235496927936927669321940, 246110459235496927936927669321939] sub18_38 (by decide +kernel)
  theorem end18_38_8 : Remainder graph18_38.1 s18_38_8 18 reps18_38 := by
    apply split_at [x34]
    have h : ends graph18_38.1 s18_38_8 [x34] = [u18_38_8x0,u18_38_8x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_8x0,List.forall_mem_cons.mpr ⟨end18_38_8x1,(by simp)⟩⟩
  private theorem end18_38_9x0x0x0x0 : Remainder graph18_38.1 u18_38_9x0x0x0x0 18 reps18_38 :=
    close reps18_38 [x30,x53,x24,x39,x27,x57,x14,x19,x11,x13,x16,x49,x23,x38,x46,x28,x43,x58] [246110454702025104382068260241630, 946151867465104762348407095820350, 246110454703131909026506939465885, 246110454703131909026506939465891, 946151867465104762348407095820349, 246110454702025104382068260241634, 946151867465104762348407095820363, 246110459235496927936927669321970, 246110459236603732581366348546255, 246110459235496927936927669321963, 246110454702025104382068260241656, 946151867465104762348407095820364] sub18_38 (by decide +kernel)
  private theorem end18_38_9x0x0x0x1 : Remainder graph18_38.1 u18_38_9x0x0x0x1 18 reps18_38 :=
    close reps18_38 [x12,x53,x15,x27,x57,x38,x43,x13,x22,x40,x49,x14,x23,x46,x19,x28,x58] [246110454703131909026506939465907, 246110459236603732581366348546228, 246110454703131909026506939465895, 246110459236603732581366348546216, 946151867465104762348407095820351, 946151867465104762348407095820352, 946151867465104762348407095820359, 946151867465104762348407095820357, 946151867465104762348407095820356, 946151867465104762348407095820355, 946151867465104762348407095820358, 946151867465104762348407095820360] sub18_38 (by decide +kernel)
  private theorem end18_38_9x0x0x0 : Remainder graph18_38.1 u18_38_9x0x0x0 18 reps18_38 := by
    apply split_at [x32]
    have h : ends graph18_38.1 u18_38_9x0x0x0 [x32] = [u18_38_9x0x0x0x0,u18_38_9x0x0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_9x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_38_9x0x0x0x1,(by simp)⟩⟩
  private theorem end18_38_9x0x0 : Remainder graph18_38.1 u18_38_9x0x0 18 reps18_38 := by
    apply split_at [x60]
    have h : ends graph18_38.1 u18_38_9x0x0 [x60] = [u18_38_9x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_9x0x0x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_38_9x0x1 : Remainder graph18_38.1 u18_38_9x0x1 18 reps18_38 :=
    close reps18_38 [x61,x32,x12,x30,x27,x63,x64,x14,x23,x38,x49,x50,x15,x24,x39,x55,x11,x13,x19,x20,x22,x43,x44] [946151867465104762348407095820292, 246110454702025104382068260241507, 246110454703131909026506939465821, 246110454703131909026506939465813, 946151867465104762348407095820291, 946151867465104762348407095820289, 246110454703131909026506939465815, 246110459236603732581366348546136, 246110454702025104382068260241508, 946151867465104762348407095820290, 246110454703131909026506939465814, 246110459236603732581366348546139] sub18_38 (by decide +kernel)
  private theorem end18_38_9x0 : Remainder graph18_38.1 u18_38_9x0 18 reps18_38 := by
    apply split_at [x52]
    have h : ends graph18_38.1 u18_38_9x0 [x52] = [u18_38_9x0x0,u18_38_9x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_9x0x0,List.forall_mem_cons.mpr ⟨end18_38_9x0x1,(by simp)⟩⟩
  private theorem end18_38_9x1x0 : Remainder graph18_38.1 u18_38_9x1x0 18 reps18_38 :=
    close reps18_38 [x47,x12,x30,x31,x53,x27,x63,x15,x24,x39,x51,x11,x13,x14,x16,x19,x22,x23,x25,x38,x40,x43,x46,x58] [946151867465104762348407095820318, 946151867465104762348407095820320, 246110459236603732581366348546056, 946151867465104762348407095820332, 946151867465104762348407095820321, 946151867465104762348407095820323, 246110459236603732581366348546060, 946151867465104762348407095820333, 946151867465104762348407095820319, 946151867465104762348407095820322, 946151867465104762348407095820331, 946151867465104762348407095820334] sub18_38 (by decide +kernel)
  private theorem end18_38_9x1x1 : Remainder graph18_38.1 u18_38_9x1x1 18 reps18_38 :=
    close reps18_38 [x47,x12,x30,x31,x53,x27,x64,x15,x24,x39,x55,x19,x28,x43,x49,x65,x11,x13,x14,x20,x22,x23,x38,x44] [246110454703131909026506939465889, 246110454703131909026506939465892, 246110454703131909026506939465858, 946151867465104762348407095820366, 246110459236603732581366348546252, 946151867465104762348407095820365, 246110454703131909026506939465900, 246110459236603732581366348546218, 946151867465104762348407095820368, 246110454703131909026506939465872, 946151867465104762348407095820361, 946151867465104762348407095820362] sub18_38 (by decide +kernel)
  private theorem end18_38_9x1 : Remainder graph18_38.1 u18_38_9x1 18 reps18_38 := by
    apply split_at [x60]
    have h : ends graph18_38.1 u18_38_9x1 [x60] = [u18_38_9x1x0,u18_38_9x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_9x1x0,List.forall_mem_cons.mpr ⟨end18_38_9x1x1,(by simp)⟩⟩
  private theorem end18_38_9x2 : Remainder graph18_38.1 u18_38_9x2 18 reps18_38 :=
    close reps18_38 [x47,x12,x30,x31,x60,x27,x57,x63,x11,x13,x14,x15,x16,x19,x22,x23,x24,x25,x28,x38,x39,x40,x43,x46,x51] [946151867465104762348407095820297, 946151867465104762348407095820293, 946151867465104762348407095820294, 946151867465104762348407095820296, 946151867465104762348407095820295, 246110459235496927936927669321783, 946151867465104762348407095820299, 946151867465104762348407095820302, 946151867465104762348407095820301, 946151867465104762348407095820300, 946151867465104762348407095820298, 246110459236603732581366348546097] sub18_38 (by decide +kernel)
  theorem end18_38_9 : Remainder graph18_38.1 s18_38_9 18 reps18_38 := by
    apply split_at [x34]
    have h : ends graph18_38.1 s18_38_9 [x34] = [u18_38_9x0,u18_38_9x1,u18_38_9x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_9x0,List.forall_mem_cons.mpr ⟨end18_38_9x1,List.forall_mem_cons.mpr ⟨end18_38_9x2,(by simp)⟩⟩⟩
  theorem end18_38_10 : Remainder graph18_38.1 s18_38_10 18 reps18_38 :=
    close reps18_38 [x47,x60,x13,x14,x15,x11,x19,x39,x22,x40,x43,x23,x46,x49,x53,x24,x51,x27,x57,x63,x25,x58] [246110459236603732581366348546217, 246110454703131909026506939465870, 246110454703131909026506939465899, 946151867465104762348407095820354, 946151871998576585903282607095887, 946151871998576585903282607095873, 946151867465104762348407095820339, 946151867465104762348407095820316, 946151867465104762348407095820314, 946151867465104762348407095820340] sub18_38 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_38_11 : Remainder graph18_38.1 s18_38_11 18 reps18_38 :=
    close reps18_38 [x47,x60,x13,x14,x11,x16,x19,x39,x22,x40,x43,x45,x53,x27,x63,x25,x58] [946151871998576585903282607095863, 946151867465104762348407095820313, 946151867465104762348407095820338, 946151867465104762348407095820312] sub18_38 (by decide +kernel)
  theorem end18_38_12 : Remainder graph18_38.1 s18_38_12 18 reps18_38 :=
    close reps18_38 [x47,x60,x13,x15,x11,x16,x19,x39,x22,x40,x43,x45,x23,x46,x49,x53,x27,x57,x63] [946151867465104762348407095820348, 246110454702025104382068260241659, 246110459235496927936927669321952, 246110454702025104382068260241644, 946151867465104762348407095820336, 946151867465104762348407095820315, 946151867465104762348407095820337, 946151867465104762348407095820317] sub18_38 (by decide +kernel)
  theorem end18_38_13 : Remainder graph18_38.1 s18_38_13 18 reps18_38 :=
    close reps18_38 [x41,x47] [] sub18_38 (by decide +kernel)
  private theorem end18_38_14x0 : Remainder graph18_38.1 u18_38_14x0 18 reps18_38 :=
    close reps18_38 [x12,x21,x32,x41,x52,x61,x14,x38,x45,x49,x50,x18,x27,x53,x63,x64,x11,x13,x22,x28,x29,x43,x44] [246110459235496927936927669321838, 246110459235496927936927669321837, 246110454702025104382068260241532, 246110459235496927936927669321836, 246110459236603732581366348546167, 246110454702025104382068260241522, 946151867465104762348407095820500, 946151867465104762348407095820501] sub18_38 (by decide +kernel)
  private theorem end18_38_14x1x0 : Remainder graph18_38.1 u18_38_14x1x0 18 reps18_38 :=
    close reps18_38 [x31,x41,x47,x61,x18,x13,x14,x19,x20,x24,x27,x22,x28,x29,x53,x39,x45,x55,x63,x43,x65] [246110459235496927936927669321835, 246110459236603732581366348546166, 946151867465104762348407095820471, 946151867465104762348407095820472, 246110459235496927936927669321792, 246110459236603732581366348546111] sub18_38 (by decide +kernel)
  private theorem end18_38_14x1x1 : Remainder graph18_38.1 u18_38_14x1x1 18 reps18_38 :=
    close reps18_38 [x12,x41,x47,x56,x24,x27,x11,x22,x28,x53,x39,x45,x51,x18,x57,x63,x13,x16,x38,x40,x43,x46,x49,x58] [246110454703131909026506939465844, 246110454702025104382068260241525, 946151867465104762348407095820443, 946151867465104762348407095820444, 946151867465104762348407095820442, 246110459236603732581366348546109, 246110454702025104382068260241468, 246110454703131909026506939465790] sub18_38 (by decide +kernel)
  private theorem end18_38_14x1 : Remainder graph18_38.1 u18_38_14x1 18 reps18_38 := by
    apply split_at [x21]
    have h : ends graph18_38.1 u18_38_14x1 [x21] = [u18_38_14x1x0,u18_38_14x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_14x1x0,List.forall_mem_cons.mpr ⟨end18_38_14x1x1,(by simp)⟩⟩
  private theorem end18_38_14x2x0 : Remainder graph18_38.1 u18_38_14x2x0 18 reps18_38 :=
    close reps18_38 [x31,x41,x47,x52,x18,x13,x14,x16,x19,x27,x22,x24,x25,x28,x53,x57,x63,x38,x40,x43,x46,x51,x58] [946151867465104762348407095820479, 946151867465104762348407095820481, 946151867465104762348407095820480, 246110459236603732581366348546123, 946151867465104762348407095820477, 946151867465104762348407095820478] sub18_38 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_38_14x2x1 : Remainder graph18_38.1 u18_38_14x2x1 18 reps18_38 :=
    close reps18_38 [x21,x47,x41,x52,x18,x11,x13,x16,x19,x38,x45,x46,x49,x27,x53,x57,x63,x22,x25,x28,x39,x40,x43,x58] [946151867465104762348407095820519, 246110454702025104382068260241477, 946151867465104762348407095820518, 246110454703131909026506939465799, 946151867465104762348407095820490, 946151867465104762348407095820485, 946151867465104762348407095820488, 946151867465104762348407095820483, 946151867465104762348407095820487, 946151867465104762348407095820489, 246110459235496927936927669321795, 946151867465104762348407095820486, 946151867465104762348407095820482, 946151867465104762348407095820491, 246110459236603732581366348546116, 946151867465104762348407095820484] sub18_38 (by decide +kernel)
  private theorem end18_38_14x2 : Remainder graph18_38.1 u18_38_14x2 18 reps18_38 := by
    apply split_at [x12]
    have h : ends graph18_38.1 u18_38_14x2 [x12] = [u18_38_14x2x0,u18_38_14x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_14x2x0,List.forall_mem_cons.mpr ⟨end18_38_14x2x1,(by simp)⟩⟩
  theorem end18_38_14 : Remainder graph18_38.1 s18_38_14 18 reps18_38 := by
    apply split_at [x34]
    have h : ends graph18_38.1 s18_38_14 [x34] = [u18_38_14x0,u18_38_14x1,u18_38_14x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_14x0,List.forall_mem_cons.mpr ⟨end18_38_14x1,List.forall_mem_cons.mpr ⟨end18_38_14x2,(by simp)⟩⟩⟩
  theorem end18_38_15 : Remainder graph18_38.1 s18_38_15 18 reps18_38 :=
    close reps18_38 [x52,x47,x13,x14,x18,x39,x22,x40,x23,x46,x53,x27,x57,x28] [946151871998576585903282607096018, 946151867465104762348407095820420, 946151871998576585903282607096019, 946151867465104762348407095820421] sub18_38 (by decide +kernel)
  theorem end18_38_16 : Remainder graph18_38.1 s18_38_16 18 reps18_38 :=
    close reps18_38 [x52,x56,x13,x18,x11,x16,x19,x39,x22,x40,x43,x23,x46,x49,x53,x27,x57,x63] [246110459235496927936927669321853, 246110454702025104382068260241530, 246110454703131909026506939465851, 946151871998576585903282607096061] sub18_38 (by decide +kernel)
  theorem end18_38_17 : Remainder graph18_38.1 s18_38_17 18 reps18_38 :=
    close reps18_38 [x41,x47,x13,x18,x11,x16,x19,x39,x45,x23,x49,x53,x27,x63,x25,x58] [946151871998576585903282607095987, 946151871998576585903282607095988, 946151871998576585903282607095990, 946151871998576585903282607095989] sub18_38 (by decide +kernel)
  theorem end18_38_18 : Remainder graph18_38.1 s18_38_18 18 reps18_38 :=
    close reps18_38 [x41,x47,x13,x18,x11,x16,x19,x22,x40,x23,x46,x49,x53,x24,x51,x27,x57,x63] [946151871998576585903282607096014, 946151871998576585903282607096015, 946151867465104762348407095820540, 946151867465104762348407095820539, 946151871998576585903282607096016, 946151871998576585903282607096017] sub18_38 (by decide +kernel)
  theorem end18_38_19 : Remainder graph18_38.1 s18_38_19 18 reps18_38 :=
    close reps18_38 [x15,x11,x13,x18,x19,x23,x27,x25,x28,x39,x41,x40,x43,x45,x47,x46,x52,x51,x60,x63] [246110459236603732581366348546301, 946151871998576585903282607095910] sub18_38 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_38_20 : Remainder graph18_38.1 s18_38_20 18 reps18_38 :=
    close reps18_38 [x13,x11,x15,x18,x24,x27,x25,x28,x38,x41,x40,x45,x47,x46,x49,x52,x51,x60,x57] [946151871998576585903282607095916, 946151871998576585903282607095917, 946151871998576585903282607095915, 246110454702025104382068260241410] sub18_38 (by decide +kernel)
  theorem end18_38_21 : Remainder graph18_38.1 s18_38_21 18 reps18_38 :=
    close reps18_38 [x13,x11,x18,x16,x24,x27,x25,x28,x38,x39,x41,x45,x47,x49,x52,x60,x57,x63,x58] [946151871998576585903282607095912, 946151871998576585903282607095909, 246110459235496927936927669321994, 246110459236603732581366348546311] sub18_38 (by decide +kernel)
  theorem end18_38_22 : Remainder graph18_38.1 s18_38_22 18 reps18_38 :=
    close reps18_38 [x15,x11,x18,x16,x19,x24,x27,x25,x28,x38,x39,x41,x40,x43,x45,x47,x46,x49,x60] [246110459236603732581366348546313, 246110454703131909026506939465992, 246110459235496927936927669321729, 246110454702025104382068260241411, 246110459235496927936927669321992, 246110454702025104382068260241673, 246110459236603732581366348546051, 246110454703131909026506939465729] sub18_38 (by decide +kernel)
  theorem end18_38_23 : Remainder graph18_38.1 s18_38_23 18 reps18_38 :=
    close reps18_38 [x24,x13,x15,x18,x16,x19,x23,x27,x38,x39,x41,x43,x47,x46,x49,x52,x60,x58] [246110454702025104382068260241662, 246110459235496927936927669321988, 946151871998576585903282607095911, 246110454702025104382068260241669] sub18_38 (by decide +kernel)
  theorem end18_38_24 : Remainder graph18_38.1 s18_38_24 18 reps18_38 :=
    close reps18_38 [x15,x13,x18,x16,x19,x23,x24,x27,x25,x28,x39,x41,x40,x43,x45,x47,x46,x49,x60] [246110454703131909026506939465732, 246110459235496927936927669321990, 246110459235496927936927669321732, 246110454703131909026506939465990] sub18_38 (by decide +kernel)
  theorem end18_38_25 : Remainder graph18_38.1 s18_38_25 18 reps18_38 :=
    close reps18_38 [x52,x47,x56,x11,x13,x18,x15,x19,x27,x24,x25,x28,x38,x39,x40,x43,x45,x46,x49,x53,x57,x63] [246110454703131909026506939465849, 246110459235496927936927669321843, 246110459236603732581366348546154, 246110454703131909026506939465848, 946151871998576585903282607096022, 246110459236603732581366348546127, 946151871998576585903282607096023, 246110459235496927936927669321808] sub18_38 (by decide +kernel)
  private theorem end18_38_26x0 : Remainder graph18_38.1 u18_38_26x0 18 reps18_38 :=
    close reps18_38 [x47,x38,x40,x43,x11,x15,x18,x16,x19,x24,x27,x25,x28,x45,x53,x57,x63] [246110459235496927936927669321798, 246110459236603732581366348546120, 246110459235496927936927669321794, 246110459235496927936927669321793, 246110459235496927936927669321801, 246110459236603732581366348546122, 946151867466211566992829672849593, 946151871998576585903282607096035, 946151867466211566992829672849594, 946151871998576585903282607096036, 946151867466211566992829672849595, 946151871998576585903282607096037] sub18_38 (by decide +kernel)
  private theorem end18_38_26x1 : Remainder graph18_38.1 u18_38_26x1 18 reps18_38 :=
    close reps18_38 [x41,x38,x46,x49,x11,x15,x18,x16,x19,x24,x27,x25,x28,x39,x53,x57,x63] [246110454702025104382068260241480, 246110454703131909026506939465798, 246110454703131909026506939465793, 246110454703131909026506939465794, 246110454702025104382068260241482, 246110454703131909026506939465801, 946151867466211566992829672849635, 946151871998576585903282607095993, 946151867466211566992829672849636, 946151871998576585903282607095994, 946151867466211566992829672849637, 946151871998576585903282607095995] sub18_38 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_38_26 : Remainder graph18_38.1 s18_38_26 18 reps18_38 := by
    apply split_at [x52]
    have h : ends graph18_38.1 s18_38_26 [x52] = [u18_38_26x0,u18_38_26x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_26x0,List.forall_mem_cons.mpr ⟨end18_38_26x1,(by simp)⟩⟩
  theorem end18_38_27 : Remainder graph18_38.1 s18_38_27 18 reps18_38 :=
    close reps18_38 [x47,x52,x56,x13,x18,x15,x16,x19,x23,x27,x24,x25,x28,x38,x39,x40,x43,x53,x57,x63] [246110454703131909026506939465840, 246110454703131909026506939465841, 946151867466211566992829672849669, 946151871998576585903282607096062, 946151867466211566992829672849560, 946151871998576585903282607096028, 246110459235496927936927669321806, 946151867466211566992829672849561] sub18_38 (by decide +kernel)
  private theorem end18_38_28x0 : Remainder graph18_38.1 u18_38_28x0 18 reps18_38 :=
    close reps18_38 [x47,x13,x40,x43,x15,x18,x16,x19,x23,x24,x27,x25,x28,x45,x46,x53,x57,x63] [246110459235496927936927669321804, 246110459235496927936927669321805, 946151871998576585903282607096041, 946151867466211566992829672849596, 946151871998576585903282607096040, 946151871998576585903282607096042] sub18_38 (by decide +kernel)
  private theorem end18_38_28x1 : Remainder graph18_38.1 u18_38_28x1 18 reps18_38 :=
    close reps18_38 [x47,x13,x39,x40,x18,x19,x15,x16,x23,x27,x28,x24,x25,x49,x46,x63,x53,x57] [946151867466211566992829672849640, 246110454703131909026506939465804, 946151867466211566992829672849641, 946151867466211566992829672849642, 246110454703131909026506939465805, 946151871998576585903282607095996] sub18_38 (by decide +kernel)
  theorem end18_38_28 : Remainder graph18_38.1 s18_38_28 18 reps18_38 := by
    apply split_at [x41]
    have h : ends graph18_38.1 s18_38_28 [x41] = [u18_38_28x0,u18_38_28x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_28x0,List.forall_mem_cons.mpr ⟨end18_38_28x1,(by simp)⟩⟩
  private theorem end18_38_29x0 : Remainder graph18_38.1 u18_38_29x0 18 reps18_38 :=
    close reps18_38 [x61,x34,x18,x27,x63,x12,x30,x31,x11,x13,x15,x16,x19,x22,x23,x24,x25,x28,x38,x39,x40,x43,x45,x46,x51,x58] [946151867465104762348407095820378, 946151867465104762348407095820380, 946151867465104762348407095820386, 946151867465104762348407095820382, 946151867465104762348407095820375, 946151867465104762348407095820377, 946151867465104762348407095820381, 946151867465104762348407095820383, 946151867465104762348407095820376, 946151867465104762348407095820379, 946151867465104762348407095820385, 946151867465104762348407095820384] sub18_38 (by decide +kernel)
  private theorem end18_38_29x1x0 : Remainder graph18_38.1 u18_38_29x1x0 18 reps18_38 :=
    close reps18_38 [x52,x12,x30,x32,x18,x27,x64,x49,x23,x38,x45,x50,x19,x28,x43,x65,x11,x13,x15,x20,x22,x24,x39,x44] [246110459235496927936927669321999, 246110454702025104382068260241677, 246110454703131909026506939465986, 246110459236603732581366348546304, 246110459235496927936927669321985, 246110454702025104382068260241667, 946151867465104762348407095820406, 246110454703131909026506939465995, 946151867465104762348407095820409, 946151867465104762348407095820407] sub18_38 (by decide +kernel)
  private theorem end18_38_29x1x1 : Remainder graph18_38.1 u18_38_29x1x1 18 reps18_38 :=
    close reps18_38 [x47,x12,x30,x31,x18,x27,x64,x15,x24,x39,x45,x55,x19,x28,x43,x49,x65,x22] [946151867465104762348407095820405, 246110454703131909026506939465996, 946151867465104762348407095820408, 946151867465104762348407095820410] sub18_38 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_38_29x1x2 : Remainder graph18_38.1 u18_38_29x1x2 18 reps18_38 :=
    close reps18_38 [x47,x12,x30,x31,x18,x27,x57,x19,x28,x43,x49,x58,x11,x13,x16,x22,x23,x24,x39,x46,x51] [246110454702025104382068260241678, 946151867465104762348407095820404, 946151867465104762348407095820413, 946151867465104762348407095820412, 946151867465104762348407095820411, 246110459235496927936927669321983] sub18_38 (by decide +kernel)
  private theorem end18_38_29x1 : Remainder graph18_38.1 u18_38_29x1 18 reps18_38 := by
    apply split_at [x34]
    have h : ends graph18_38.1 u18_38_29x1 [x34] = [u18_38_29x1x0,u18_38_29x1x1,u18_38_29x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_29x1x0,List.forall_mem_cons.mpr ⟨end18_38_29x1x1,List.forall_mem_cons.mpr ⟨end18_38_29x1x2,(by simp)⟩⟩⟩
  theorem end18_38_29 : Remainder graph18_38.1 s18_38_29 18 reps18_38 := by
    apply split_at [x60]
    have h : ends graph18_38.1 s18_38_29 [x60] = [u18_38_29x0,u18_38_29x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_29x0,List.forall_mem_cons.mpr ⟨end18_38_29x1,(by simp)⟩⟩
  private theorem end18_38_30x0x0 : Remainder graph18_38.1 u18_38_30x0x0 18 reps18_38 :=
    close reps18_38 [x32,x41,x52] [] sub18_38 (by decide +kernel)
  private theorem end18_38_30x0x1x0 : Remainder graph18_38.1 u18_38_30x0x1x0 18 reps18_38 :=
    close reps18_38 [x47,x41,x56,x15,x18,x11,x16,x19,x38,x22,x40,x43,x45,x23,x49,x53,x24,x51,x27,x57,x63,x25,x58] [946151867465104762348407095820555, 946151867465104762348407095820556, 946151867465104762348407095820558, 946151867465104762348407095820557, 946151867465104762348407095820455, 946151867465104762348407095820456, 946151867465104762348407095820463, 946151867465104762348407095820460, 946151867465104762348407095820465, 946151867465104762348407095820459, 946151867465104762348407095820461, 946151867465104762348407095820457, 946151867465104762348407095820458, 946151867465104762348407095820466, 946151867465104762348407095820464, 946151867465104762348407095820462] sub18_38 (by decide +kernel)
  private theorem end18_38_30x0x1 : Remainder graph18_38.1 u18_38_30x0x1 18 reps18_38 := by
    apply split_at [x31]
    have h : ends graph18_38.1 u18_38_30x0x1 [x31] = [u18_38_30x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_30x0x1x0,(by simp)⟩
  private theorem end18_38_30x0x2 : Remainder graph18_38.1 u18_38_30x0x2 18 reps18_38 :=
    close reps18_38 [x31,x41,x47,x52] [] sub18_38 (by decide +kernel)
  private theorem end18_38_30x0 : Remainder graph18_38.1 u18_38_30x0 18 reps18_38 := by
    apply split_at [x34]
    have h : ends graph18_38.1 u18_38_30x0 [x34] = [u18_38_30x0x0,u18_38_30x0x1,u18_38_30x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_30x0x0,List.forall_mem_cons.mpr ⟨end18_38_30x0x1,List.forall_mem_cons.mpr ⟨end18_38_30x0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_38_30x1x0x0 : Remainder graph18_38.1 u18_38_30x1x0x0 18 reps18_38 :=
    close reps18_38 [x31,x61,x53,x24,x55,x13,x18,x11,x19,x20,x38,x22,x43,x44,x23,x49,x27,x63] [946151867465104762348407095820550, 246110459236603732581366348546153, 946151867465104762348407095820548, 946151867465104762348407095820545, 246110454703131909026506939465839, 946151867465104762348407095820543] sub18_38 (by decide +kernel)
  private theorem end18_38_30x1x0x1 : Remainder graph18_38.1 u18_38_30x1x0x1 18 reps18_38 :=
    close reps18_38 [x31,x41,x53,x24,x51,x18,x11,x13,x16,x19,x23,x46,x49,x27,x57,x63,x22,x40] [946151867465104762348407095820528, 946151867465104762348407095820524, 946151867465104762348407095820525, 946151867465104762348407095820523, 946151867465104762348407095820526, 946151867465104762348407095820527] sub18_38 (by decide +kernel)
  private theorem end18_38_30x1x0 : Remainder graph18_38.1 u18_38_30x1x0 18 reps18_38 := by
    apply split_at [x34]
    have h : ends graph18_38.1 u18_38_30x1x0 [x34] = [u18_38_30x1x0x0,u18_38_30x1x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_30x1x0x0,List.forall_mem_cons.mpr ⟨end18_38_30x1x0x1,(by simp)⟩⟩
  private theorem end18_38_30x1x1 : Remainder graph18_38.1 u18_38_30x1x1 18 reps18_38 :=
    close reps18_38 [x34,x30,x31,x53,x24,x45,x41,x47,x18,x11,x13,x16,x19,x27,x57,x63,x22,x23,x25,x28,x38,x40,x43,x46,x58] [946151867465104762348407095820431, 946151867465104762348407095820433, 946151867465104762348407095820429, 946151867465104762348407095820432, 946151867465104762348407095820428, 946151867465104762348407095820430, 946151867465104762348407095820438, 946151867465104762348407095820436, 946151867465104762348407095820435, 946151867465104762348407095820437, 946151867465104762348407095820434, 946151867465104762348407095820439, 946151867465104762348407095820507, 946151867465104762348407095820506, 946151867465104762348407095820505, 946151867465104762348407095820504] sub18_38 (by decide +kernel)
  private theorem end18_38_30x1 : Remainder graph18_38.1 u18_38_30x1 18 reps18_38 := by
    apply split_at [x52]
    have h : ends graph18_38.1 u18_38_30x1 [x52] = [u18_38_30x1x0,u18_38_30x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_30x1x0,List.forall_mem_cons.mpr ⟨end18_38_30x1x1,(by simp)⟩⟩
  private theorem end18_38_30x2x0 : Remainder graph18_38.1 u18_38_30x2x0 18 reps18_38 :=
    close reps18_38 [x34,x13,x18,x11,x15,x19,x41,x22,x40,x43,x47,x23,x45,x46,x49,x27,x53,x57,x63,x24,x25,x51,x58] [946151867465104762348407095820509, 946151867465104762348407095820445, 946151867465104762348407095820449, 946151867465104762348407095820510, 946151867465104762348407095820446, 946151867465104762348407095820448, 946151867465104762348407095820512, 946151867465104762348407095820447, 946151867465104762348407095820450, 946151867465104762348407095820511] sub18_38 (by decide +kernel)
  private theorem end18_38_30x2x1 : Remainder graph18_38.1 u18_38_30x2x1 18 reps18_38 :=
    close reps18_38 [x31,x47,x52,x13,x18,x11,x15,x19,x22,x38,x40,x43,x27,x53,x57,x63,x23,x24,x25,x28,x46,x58] [946151867465104762348407095820417, 946151867465104762348407095820418, 946151867465104762348407095820416, 946151867465104762348407095820415, 946151867465104762348407095820414, 946151867465104762348407095820419] sub18_38 (by decide +kernel)
  private theorem end18_38_30x2 : Remainder graph18_38.1 u18_38_30x2 18 reps18_38 := by
    apply split_at [x30]
    have h : ends graph18_38.1 u18_38_30x2 [x30] = [u18_38_30x2x0,u18_38_30x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_30x2x0,List.forall_mem_cons.mpr ⟨end18_38_30x2x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_38_30 : Remainder graph18_38.1 s18_38_30 18 reps18_38 := by
    apply split_at [x12]
    have h : ends graph18_38.1 s18_38_30 [x12] = [u18_38_30x0,u18_38_30x1,u18_38_30x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_30x0,List.forall_mem_cons.mpr ⟨end18_38_30x1,List.forall_mem_cons.mpr ⟨end18_38_30x2,(by simp)⟩⟩⟩
  theorem end18_38_31 : Remainder graph18_38.1 s18_38_31 18 reps18_38 :=
    close reps18_38 [x13,x14,x15,x18,x22,x24,x27,x41,x47,x46,x52] [] sub18_38 (by decide +kernel)
  theorem end18_38_32 : Remainder graph18_38.1 s18_38_32 18 reps18_38 :=
    close reps18_38 [x13,x14,x18,x22,x24,x27,x25,x28,x39,x41,x45,x47,x46,x49,x52,x51,x60,x58] [946151867465104762348407095820369, 946151867465104762348407095820388, 946151867465104762348407095820370, 946151867465104762348407095820394] sub18_38 (by decide +kernel)
  theorem end18_38_33 : Remainder graph18_38.1 s18_38_33 18 reps18_38 :=
    close reps18_38 [x15,x13,x18,x16,x19,x23,x24,x27,x25,x28,x39,x41,x40,x43,x45,x47,x46,x49,x60] [946151867466211566992829672849507, 946151867466211566992829672849513, 946151871998576585903282607095907, 946151871998576585903282607095913] sub18_38 (by decide +kernel)
  theorem end18_38_34 : Remainder graph18_38.1 s18_38_34 18 reps18_38 :=
    close reps18_38 [x52,x47,x56,x13,x14,x18,x22,x27,x24,x25,x28,x39,x40,x43,x45,x46,x53,x57,x63] [946151867465104762348407095820544, 946151867465104762348407095820551, 946151867465104762348407095820426, 946151867465104762348407095820427] sub18_38 (by decide +kernel)
  private theorem end18_38_35x0 : Remainder graph18_38.1 u18_38_35x0 18 reps18_38 :=
    close reps18_38 [x47,x13,x40,x43,x15,x18,x16,x19,x23,x24,x27,x25,x28,x45,x46,x53,x57,x63] [946151871998576585903282607096056, 946151867466211566992829672849612, 946151871998576585903282607096057, 946151867466211566992829672849613, 946151871998576585903282607096055, 946151871998576585903282607096058] sub18_38 (by decide +kernel)
  private theorem end18_38_35x1 : Remainder graph18_38.1 u18_38_35x1 18 reps18_38 :=
    close reps18_38 [x47,x13,x39,x40,x18,x19,x15,x16,x23,x27,x28,x24,x25,x49,x46,x63,x53,x57] [946151867466211566992829672849655, 946151867466211566992829672849656, 946151867466211566992829672849657, 946151867466211566992829672849658, 946151871998576585903282607096012, 946151871998576585903282607096013] sub18_38 (by decide +kernel)
  theorem end18_38_35 : Remainder graph18_38.1 s18_38_35 18 reps18_38 := by
    apply split_at [x41]
    have h : ends graph18_38.1 s18_38_35 [x41] = [u18_38_35x0,u18_38_35x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_38_35x0,List.forall_mem_cons.mpr ⟨end18_38_35x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_38_36 : Remainder graph18_38.1 s18_38_36 18 reps18_38 :=
    close reps18_38 [x60,x47,x13,x15,x18,x14,x24,x27,x23,x25,x28,x39,x38,x40,x43,x51,x46,x58] [946151867465104762348407095820373, 946151867465104762348407095820374, 946151867465104762348407095820372, 946151867465104762348407095820371, 946151867465104762348407095820398, 946151867465104762348407095820401] sub18_38 (by decide +kernel)
  theorem end18_38_37 : Remainder graph18_38.1 s18_38_37 18 reps18_38 :=
    close reps18_38 [x52,x60,x13,x18,x14,x16,x19,x24,x27,x23,x39,x38,x40,x43,x46,x58] [946151867465104762348407095820402, 946151867465104762348407095820399, 946151867465104762348407095820403, 946151867465104762348407095820400] sub18_38 (by decide +kernel)
  theorem end18_38_38 : Remainder graph18_38.1 s18_38_38 18 reps18_38 :=
    close reps18_38 [x52,x47,x56,x13,x15,x18,x14,x19,x22,x27,x23,x25,x28,x38,x40,x43,x53,x45,x51,x57,x63,x46,x49,x58] [946151867465104762348407095820546, 946151867465104762348407095820547, 946151867465104762348407095820552, 946151867465104762348407095820553, 946151867465104762348407095820424, 946151867465104762348407095820425, 946151867465104762348407095820422, 946151867465104762348407095820423] sub18_38 (by decide +kernel)
  theorem end18_38_39 : Remainder graph18_38.1 s18_38_39 18 reps18_38 :=
    close reps18_38 [x41,x47,x56,x13,x15,x18,x14,x19,x24,x27,x23,x25,x28,x38,x40,x43,x53,x45,x51,x57,x63,x46,x49,x58] [946151867465104762348407095820559, 946151867465104762348407095820554, 946151867465104762348407095820451, 946151867465104762348407095820452, 946151867465104762348407095820453, 946151867465104762348407095820454, 946151867465104762348407095820513, 946151867465104762348407095820514] sub18_38 (by decide +kernel)
  theorem end18_38_40 : Remainder graph18_38.1 s18_38_40 18 reps18_38 :=
    close reps18_38 [x52,x41,x13,x18,x14,x16,x19,x24,x27,x23,x25,x28,x38,x40,x53,x51,x57,x63,x46,x49,x58] [946151867465104762348407095820532, 946151867465104762348407095820530, 946151867465104762348407095820529, 946151867465104762348407095820531, 946151867465104762348407095820533, 946151867465104762348407095820534] sub18_38 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_38_0 : Remainder graph18_38.1 s18_38_41 18 reps18_38 := by
    apply branch18_38_0
    unfold kids18_38_0
    exact List.forall_mem_cons.mpr ⟨end18_38_0,List.forall_mem_cons.mpr ⟨end18_38_1,List.forall_mem_cons.mpr ⟨end18_38_2,List.forall_mem_cons.mpr ⟨end18_38_3,List.forall_mem_cons.mpr ⟨end18_38_4,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_38_1 : Remainder graph18_38.1 s18_38_42 18 reps18_38 := by
    apply branch18_38_1
    unfold kids18_38_1
    exact List.forall_mem_cons.mpr ⟨end18_38_10,List.forall_mem_cons.mpr ⟨end18_38_11,List.forall_mem_cons.mpr ⟨end18_38_12,List.forall_mem_cons.mpr ⟨end18_38_13,(by simp)⟩⟩⟩⟩
  private theorem joined18_38_2 : Remainder graph18_38.1 s18_38_43 18 reps18_38 := by
    apply branch18_38_2
    unfold kids18_38_2
    exact List.forall_mem_cons.mpr ⟨end18_38_15,List.forall_mem_cons.mpr ⟨end18_38_16,List.forall_mem_cons.mpr ⟨end18_38_17,List.forall_mem_cons.mpr ⟨end18_38_18,(by simp)⟩⟩⟩⟩
  private theorem joined18_38_3 : Remainder graph18_38.1 s18_38_44 18 reps18_38 := by
    apply branch18_38_3
    unfold kids18_38_3
    exact List.forall_mem_cons.mpr ⟨end18_38_19,List.forall_mem_cons.mpr ⟨end18_38_20,List.forall_mem_cons.mpr ⟨end18_38_21,List.forall_mem_cons.mpr ⟨end18_38_22,List.forall_mem_cons.mpr ⟨end18_38_23,List.forall_mem_cons.mpr ⟨end18_38_24,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_38_4 : Remainder graph18_38.1 s18_38_45 18 reps18_38 := by
    apply branch18_38_4
    unfold kids18_38_4
    exact List.forall_mem_cons.mpr ⟨end18_38_25,List.forall_mem_cons.mpr ⟨end18_38_26,List.forall_mem_cons.mpr ⟨end18_38_27,List.forall_mem_cons.mpr ⟨end18_38_28,(by simp)⟩⟩⟩⟩
  private theorem joined18_38_5 : Remainder graph18_38.1 s18_38_46 18 reps18_38 := by
    apply branch18_38_5
    unfold kids18_38_5
    exact List.forall_mem_cons.mpr ⟨end18_38_31,List.forall_mem_cons.mpr ⟨end18_38_32,List.forall_mem_cons.mpr ⟨end18_38_33,(by simp)⟩⟩⟩
  private theorem joined18_38_6 : Remainder graph18_38.1 s18_38_47 18 reps18_38 := by
    apply branch18_38_6
    unfold kids18_38_6
    exact List.forall_mem_cons.mpr ⟨end18_38_34,List.forall_mem_cons.mpr ⟨end18_38_35,(by simp)⟩⟩
  private theorem joined18_38_7 : Remainder graph18_38.1 s18_38_48 18 reps18_38 := by
    apply branch18_38_7
    unfold kids18_38_7
    exact List.forall_mem_cons.mpr ⟨end18_38_36,List.forall_mem_cons.mpr ⟨end18_38_37,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_38_8 : Remainder graph18_38.1 s18_38_49 18 reps18_38 := by
    apply branch18_38_8
    unfold kids18_38_8
    exact List.forall_mem_cons.mpr ⟨end18_38_38,List.forall_mem_cons.mpr ⟨end18_38_39,List.forall_mem_cons.mpr ⟨end18_38_40,(by simp)⟩⟩⟩
  private theorem joined18_38_9 : Remainder graph18_38.1 s18_38_50 18 reps18_38 := by
    apply branch18_38_9
    unfold kids18_38_9
    exact List.forall_mem_cons.mpr ⟨joined18_38_0,List.forall_mem_cons.mpr ⟨end18_38_5,List.forall_mem_cons.mpr ⟨end18_38_6,List.forall_mem_cons.mpr ⟨end18_38_7,List.forall_mem_cons.mpr ⟨end18_38_8,List.forall_mem_cons.mpr ⟨end18_38_9,List.forall_mem_cons.mpr ⟨joined18_38_1,List.forall_mem_cons.mpr ⟨end18_38_14,List.forall_mem_cons.mpr ⟨joined18_38_2,List.forall_mem_cons.mpr ⟨joined18_38_3,List.forall_mem_cons.mpr ⟨joined18_38_4,List.forall_mem_cons.mpr ⟨end18_38_29,List.forall_mem_cons.mpr ⟨end18_38_30,List.forall_mem_cons.mpr ⟨joined18_38_5,List.forall_mem_cons.mpr ⟨joined18_38_6,List.forall_mem_cons.mpr ⟨joined18_38_7,List.forall_mem_cons.mpr ⟨joined18_38_8,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_38 : Pack.Checked graph18_38.1 18 reps18_38 :=
  Orchard.Stage.finish joined18_38_9
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_38LLLL : passes 18 ((((reps18_38.take 136).take 68).take 34).take 17) = true := by decide +kernel
  private theorem good18_38LLLR : passes 18 ((((reps18_38.take 136).take 68).take 34).drop 17) = true := by decide +kernel
  private theorem good18_38LLL : passes 18 (((reps18_38.take 136).take 68).take 34) = true := divide 17 good18_38LLLL good18_38LLLR
  private theorem good18_38LLRL : passes 18 ((((reps18_38.take 136).take 68).drop 34).take 17) = true := by decide +kernel
  private theorem good18_38LLRR : passes 18 ((((reps18_38.take 136).take 68).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_38LLR : passes 18 (((reps18_38.take 136).take 68).drop 34) = true := divide 17 good18_38LLRL good18_38LLRR
  private theorem good18_38LL : passes 18 ((reps18_38.take 136).take 68) = true := divide 34 good18_38LLL good18_38LLR
  private theorem good18_38LRLL : passes 18 ((((reps18_38.take 136).drop 68).take 34).take 17) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_38LRLR : passes 18 ((((reps18_38.take 136).drop 68).take 34).drop 17) = true := by decide +kernel
  private theorem good18_38LRL : passes 18 (((reps18_38.take 136).drop 68).take 34) = true := divide 17 good18_38LRLL good18_38LRLR
  private theorem good18_38LRRL : passes 18 ((((reps18_38.take 136).drop 68).drop 34).take 17) = true := by decide +kernel
  private theorem good18_38LRRR : passes 18 ((((reps18_38.take 136).drop 68).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_38LRR : passes 18 (((reps18_38.take 136).drop 68).drop 34) = true := divide 17 good18_38LRRL good18_38LRRR
  private theorem good18_38LR : passes 18 ((reps18_38.take 136).drop 68) = true := divide 34 good18_38LRL good18_38LRR
  private theorem good18_38L : passes 18 (reps18_38.take 136) = true := divide 68 good18_38LL good18_38LR
  private theorem good18_38RLLL : passes 18 ((((reps18_38.drop 136).take 68).take 34).take 17) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_38RLLR : passes 18 ((((reps18_38.drop 136).take 68).take 34).drop 17) = true := by decide +kernel
  private theorem good18_38RLL : passes 18 (((reps18_38.drop 136).take 68).take 34) = true := divide 17 good18_38RLLL good18_38RLLR
  private theorem good18_38RLRL : passes 18 ((((reps18_38.drop 136).take 68).drop 34).take 17) = true := by decide +kernel
  private theorem good18_38RLRR : passes 18 ((((reps18_38.drop 136).take 68).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_38RLR : passes 18 (((reps18_38.drop 136).take 68).drop 34) = true := divide 17 good18_38RLRL good18_38RLRR
  private theorem good18_38RL : passes 18 ((reps18_38.drop 136).take 68) = true := divide 34 good18_38RLL good18_38RLR
  private theorem good18_38RRLL : passes 18 ((((reps18_38.drop 136).drop 68).take 34).take 17) = true := by decide +kernel
  private theorem good18_38RRLR : passes 18 ((((reps18_38.drop 136).drop 68).take 34).drop 17) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_38RRL : passes 18 (((reps18_38.drop 136).drop 68).take 34) = true := divide 17 good18_38RRLL good18_38RRLR
  private theorem good18_38RRRL : passes 18 ((((reps18_38.drop 136).drop 68).drop 34).take 17) = true := by decide +kernel
  private theorem good18_38RRRR : passes 18 ((((reps18_38.drop 136).drop 68).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_38RRR : passes 18 (((reps18_38.drop 136).drop 68).drop 34) = true := divide 17 good18_38RRRL good18_38RRRR
  private theorem good18_38RR : passes 18 ((reps18_38.drop 136).drop 68) = true := divide 34 good18_38RRL good18_38RRR
  private theorem good18_38R : passes 18 (reps18_38.drop 136) = true := divide 68 good18_38RL good18_38RR
  private theorem good18_38 : passes 18 reps18_38 = true := divide 136 good18_38L good18_38R
end
theorem valid18_38 : ∀ k ∈ reps18_38, Packing (Keys.row 18 k) := sound good18_38
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_38 : List Nat := []
def set18_38_0 : List Pair := (Classify.Pack.Term.reps18_38.drop 0).zip [.s 0x4000403020105004d0009001400040000001003010008030b0604000009d9,.s 0x8000901010005000301801000000141040a0300240305501101ac0005000402e80005,.s 0x80203010500030101012202080007413200c1022401144105052e0051021802f00c15,.s 0x800090101000103070006100000015001000500240011400001aa0005028802e80000,.s 0x300010001000600060000020300160009013d0000000a0200018c08000002,.s 0x10103000000030002030a008a02120302009e00200244019102420205019808e00c04,.s 0x3000003000000000000000002001100c100050005000500e109080000010110000006,.s 0x80008200044004b0581110a008005010301021910050084211500220605100100f80805]
def set18_38_8 : List Pair := (Classify.Pack.Term.reps18_38.drop 8).zip [.s 0x9000a0001000a00080003000300d500000205050000c00600010800000404,.s 0x10121000102000051170a000a052000020898102d0450014101a00641009900f00803,.s 0x5040200030424038104600148050002811014001100a802904882005500000828030d,.a 0xa152790217805377b456b1625f5340241360134613460 0x60020587 7 [0xc200c101c00003689,0x8301020281018000049ab],.s 0x120050030502a11206020000d000200290000a10110881010144880a14118c10400009,.s 0x1020015008101050106014809000000001800410911008140ca0055000008280909,.s 0x20000300060006120400ca03060016088d10000105030c0600000400150018011c,.s 0x10200020100000401040290000900110205004100100301000e035302000828109e]
def set18_38_16 : List Pair := (Classify.Pack.Term.reps18_38.drop 16).zip [.s 0x700240006040400c805090305000400000009031102060012040500000001,.s 0x302160250060400410524010d000500000009021008000042000d00000144,.s 0x2000a0008000a00080000000900920004000105010101060005020011080804d0,.s 0x2000480500140201200008004000010401101204104401090902100002000d00d008db,.s 0x100002054304000008008802420419410810050800050208890414005201180cd80499,.s 0x11004000401011008101000201050500050184180c118101b4020a0052001b00002335,.s 0x100110054300410400000201410001000b000208200003099904140851101900f01426,.s 0x10002200080048000a0001120341040c12081318000902009b0200040000000cc0088b]
def set18_38_24 : List Pair := (Classify.Pack.Term.reps18_38.drop 24).zip [.s 0x110000000200040305000401c2030041120284030900814050048a0004024d0400091f,.a 0xa1725902168063501345362477b256f6b401245b245b1 0x80040000 11 [0x401000148a,0x8080a02048000039ab],.s 0x8080b030103400040020201020008012000180028001101001114000100dc10f00114,.s 0x50001000100030028001000030202008d02040005013500060004004c00080412,.a 0x902168063501345372466257bb1524f57a012a472a471 0x20040132 1 [0x8000019ab],.s 0x20003030100030100010200280003001400010124000c06060010005010100614,.s 0x1000100042005300000002000a0a040013009809050800008904001110030000d80015,.s 0x102000300050005010600c20105030c04180021030c001c0006000502141030060e]
def set18_38_32 : List Pair := (Classify.Pack.Term.reps18_38.drop 32).zip [.s 0x101010003000c00000106004203020001005c001100b8055001060505021100f00405,.s 0x100010001000900020008014003010300000a000d0641017c02480610008800d0001e,.a 0xa17259021680536013466b275723b4f34501245b245b1 0xe0040000 35 [0x641009c0000248a,0x184101a000002789,0xc4501304024c30188200049ab],.a 0xa1725902168053601346672b5735b4f342012b452b451 0x60040000 1 [0x1c1000148a,0x2410001789,0x245024302c20101034000059ab],.s 0xa0008000806000408000900190405000100000501040203020201000002df,.s 0x900080000004a008401041000050504044000001000490049000600100208021000d8,.s 0x1200420902000202020005081a0016000000010000061009020005000008de,.a 0x902168063401435371626457b725a4f4b2012a5b2a5b1 0x1a0000148 20 [0x50114028044006410c005042000458a,0x5814002c040006e0c0005820004789,0x164a001b92400cbc8003f81c062886026221406e884009ae0c00548200099ab]]
def set18_38_40 : List Pair := (Classify.Pack.Term.reps18_38.drop 40).zip [.s 0x1050009000801080018002205090082000405110230011500040103101900280c58,.s 0x120000b000000001104008001020a03028e1020020900140000018b020100380414,.s 0x50303001400060520028904000300002400280210020003000082120000080103,.s 0x120000010000000000000000801103030200c500091244000500200000000100880203,.s 0x1000800548000c0004000404c21111018008001800038100280104141002890018081f,.a 0xb1245a192590278805365617371426f23400134613460 0x120000000 1 [0x57140200400980c0834201f80402b40000669b,0x2b0200ab0402a8000037ab],.s 0x300030000000000050102008200000183021000000031030900880004001418000618,.s 0x100082004200000009000800021112040200d9180905810001048a111200030810200b]
def set18_38_48 : List Pair := (Classify.Pack.Term.reps18_38.drop 48).zip [.s 0x14008400400001050100a21018110902410806180c018401310080020001dd0000000b,.a 0xb1247a192790278806357153661425f23400134513450 0xa0000000 2 [0xd040400000248a,0x180403c000025ab,0x18140cc40360c0582019040880000669b],.s 0x1100000103000000000000000211000007008100091144008105c40000010008880009,.s 0x1b08060340002003c4100620b40502028106d50818007101904908020000dd18c80007,.s 0x120000010000000000000000021103000700c500091141000501200000010000880005,.s 0x40004000000000002011000a300000502001300000602008903010081111000180a94,.s 0x200020000000002000110040100000190020400000501010901810089001818180a85,.s 0x3000100010000000000020000010300950009000001b101c0010400d508000011]
def set18_38_56 : List Pair := (Classify.Pack.Term.reps18_38.drop 56).zip [.s 0x10b0081050a004c001200011448110c01900245146105880190010c0203120d1030284d,.a 0xb172aa194790278806347235661324f25100143514350 0x80060149 15 [0x480000145b,0x6060342000258a,0x100000169b],.a 0xb1245a192490278806342375671546f61300143514350 0xe0080293 22 [0xcc501e0400243026c202201000569b,0xcc2005010114000037ab],.s 0x3000100030009010400000403000704110214000b0132037918180110020508100458,.s 0x500010010050305a000080003030200c40201000c010500ac0604004900080016,.s 0x1000000000301000003000000020004010000120014006001040a0a0001018400600011,.s 0x100010000030003000300020002000400800017002d004400440b2a0001010000f0001b,.s 0x100000002010009008003020002010900800018051100600409010a0015009100600217]
def set18_38_64 : List Pair := (Classify.Pack.Term.reps18_38.drop 64).zip [.s 0x22000400090001000200081003050008890005100104080348000402981008001e,.a 0xb1524a142590217261377468580634f63500134513450 0x4006013b 4 [0x140000169b,0x14100017ab],.s 0x90100000000000000000200051004000300090150111101200000008000880005,.s 0x200010200000100010004020200000021001100050000024808a20054028820280117,.s 0x200010000000000000004000401210100000000050000004000a20340028120280014,.s 0x100010100000200020006010000050240000600210000002101aa0055028800280100,.s 0x100090001010001020100010001051000000000210011113500ac0055008d00280303,.s 0x20002000641100110008020008000500400c00000001110111000000450a9d00280014]
def set18_38_72 : List Pair := (Classify.Pack.Term.reps18_38.drop 72).zip [.s 0x200090001000003000102020000001124000600000114101101a40044008420280205,.s 0x90010002400000000000600051005040208000911111100060000028100180009,.s 0x90010002400000000000609001100040208000014101404020000028000180009,.s 0x1200021016011090090020200001409018000080509006800a908040050080900400008,.s 0x30002000300010304000600050347001f0001011c001118120200018508080208,.a 0xb1245a142590217234677358480536f56100134613460 0x20040297 1 [0x81000169b,0x8000017ab],.a 0xb1926a142590267271347358480536f56100134613460 0x40080139 2 [0x428104000245b,0x20808080c000037ab,0x628144000289a],.s 0x93411110084124004209020304110500240007440521a0099503060001020020180316]
def set18_38_80 : List Pair := (Classify.Pack.Term.reps18_38.drop 80).zip [.a 0xb1924a142590267261377158480536f53400134613460 0x20060132 1 [0x80000156b,0xc0000189a],.s 0x5010001060302014301c2040402240102050600500052021a009a048201ce043a018b,.s 0x3010400030241010000040002013004820402003a000201fc0480000a040c01e3,.s 0x410183010321000003000220000000018600160044010011ea010a009800220004042c,.s 0x10100420109000100010908040001060108004401260040001208180460011c25ab,.s 0x12009300620000030300030906080200e200f408260942002200f80880100001002888,.s 0x2010083110a03030040000200444000054c0118012014a60180004000980022000e2083,.s 0x8200050804000601c200210a400011010003050410050200800100018a0908]
def set18_38_88 : List Pair := (Classify.Pack.Term.reps18_38.drop 88).zip [.s 0x8100040805000401c201000301000000210a440401000400810001015e091c,.s 0x4102910123220000000006100200410041001421000000020015dc09181121110c0108,.a 0x8053630152024694615b6b275b179af7a201295a295a1 0x80020134 25 [0x8080a0205800003347,0x4410001789],.s 0x90009000c000100060942000003000010000000440c0501880000050001040100,.s 0x300000208001505000100002000000200001404000000101000010041114e0503,.a 0xb1926a1729906788053672356f6140512340132413240 0xa0020139 14 [0x4c5012100443000347b,0x60c0502000248a,0x2404064000025ab],.a 0x8053630172024694617b7a156f6b20a25b91295b295b1 0x80020134 35 [0x18080e0204800003345,0x4410001789],.a 0xb1925a1529906788053661275f5340714230132413240 0x2000058a 1 []]
def set18_38_96 : List Pair := (Classify.Pack.Term.reps18_38.drop 96).zip [.a 0xb1529a1925906788053661275f5340714230132413240 0x2002058a 1 [0x304080000246b],.s 0x48008a0042201401610406004028080200001500000100100005080c110059009c0007,.s 0x3001400410404004200090303004405090105000500000000000801000010,.s 0x130921004200930042020105000446007a00880d02096a002201e2019010000012088d,.s 0x300820900110001420100000400020172018e002011a20118004e0000100e000a0be3,.s 0x800010008010a004200070610008003000503008c00000000000100dc0616,.s 0x4800010301010041420002000100054023014241290011000d02000011001010550955,.s 0x4100c0000800080102040000052015002004402108010102e1000a0080000100dd03d4]
def set18_38_104 : List Pair := (Classify.Pack.Term.reps18_38.drop 104).zip [.a 0xb1629a192490678803466237571234f35100142514250 0x100040000 1 [0xb8400181810a0806d0200f80000545b,0x2f0c0348400f41000358a],.s 0x3000000000000012202000002000200c200080008002a000202100100000000ce,.s 0xf01000100001002c10002021010100128001005980210000c010000cc001804ec,.s 0x18000900100068002a0016068103052001000b000109800005001808000001025801da,.s 0x4000100410042000400030c05000109020003040002c8002508110a08204d0813,.a 0xb1a29a245790617723848035661234f35100142514250 0xa0020000 6 [0x370c0ac2007040540000445b,0x18200b000181000367b,0x942025040c40000389a],.s 0x800010302022200000002010001062106015000240480018a010c00980072010c2222,.s 0x834100002300530211070344060020000a01b60c20050000a200540908407808040448]
def set18_38_112 : List Pair := (Classify.Pack.Term.reps18_38.drop 112).zip [.s 0x300230002000002000004000401f60106091000100010010408000012001c09e3,.a 0xb1629a142590617120352374678456f68300345834580 0x80080000 4 [0x98604c2000245b,0x18080902028000037ab,0xc1009060382000389a],.s 0x830002004100030003020141040022005a00224802000600a001b409080172000040c6,.s 0x200030000010002120700002201300010012000100096001200400108057808040281,.s 0x50001001404040080000101020609050c0005020500000000001001c80113,.s 0x5001400010404004000010102060905090005020500000000000801c40113,.s 0x2000000240110900800202000200080181001805000444080100082008007001860015,.s 0x200040004412110481018400000809018204400505080002480026209900600806030a]
def set18_38_120 : List Pair := (Classify.Pack.Term.reps18_38.drop 120).zip [.s 0x90007021000100402000400010001041500010011101105040001001908d4001b,.s 0x1000901040049028005060108050101010804002900551035002e0408007922d80318,.s 0x821103110100050104000400080ba2020900040005403404960101000801c4041b,.a 0xb1429a124790617725838054661523f53400132413240 0x20060137 1 [0xc000015ab],.s 0x40504000500040104016400c0000102000609000001150211018c0018007901d80910,.a 0xb1925a125790627714838054661523f53400132413240 0x2000024a 1 [],.s 0x26011051441000001421000050000000411000010410051080c142108182014020b,.s 0x300000000000100000100000401080041000000000041021140420009032000520305]
def set18_38_128 : List Pair := (Classify.Pack.Term.reps18_38.drop 128).zip [.a 0xb1a26a2948908168356760534f5120714230132413240 0x2000013b 1 [0x820304080000357a],.a 0xb162aa1948908268356760534f5120714230132413240 0x6004013b 1 [0xc501830141008200c0000545b,0x10602450182020300c1014400c0000757a,0xc300820081000379b],.s 0x2100000300000000000000008000111280000900051111029040400000000100800105,.s 0x9030100000101004101000002010801400000000c057410552180004800a001c00207,.s 0x404000000000500040094000100000a01000000010000018800010001019c0017,.s 0x220000100400301000200020500010300910028104000082980142000c909000017,.s 0x22020200050403110001420104000408b2051200201040015a010800600010101621c3,.s 0x210323024311090300050300080144109000141004053400560090002800b202040063]
def set18_38_136 : List Pair := (Classify.Pack.Term.reps18_38.drop 136).zip [.s 0x1110200004001030141030200000500015400180c061160004401a40060018800160700,.a 0xb152aa1948908268356760513f5240714230123412340 0x60040568 1 [0x2440141020202030140000546b,0x1470084020501c3000457a,0x10500c202430181000479b],.s 0x2b00520040120303c20a010c0e00a6101001e80508180808e8001a0000018a051e40a5,.s 0x3004011051403030300400004000210a00480002a000808a010d000000000001e00eb,.s 0x11000800400011018101000800090911810201050500810051046000000098010c0207,.s 0x9000300500181000008000500018102000511006100c0040c04010081211c0005,.s 0x3000a0903001100c101020800050800230219001104914090149000080020218e0215,.s 0x30000050000040105000401c4000801500200030000800089405000010081015c091e]
def set18_38_144 : List Pair := (Classify.Pack.Term.reps18_38.drop 144).zip [.s 0x21000000030005110101040840000000400201030010100250041e00080020018e0b1c,.s 0xa004905011241014503000984000900710005110504200214401e040801b810920200,.a 0xb1a27a29489081783567f734056012614230132413240 0x6002013b 4 [0x1410240000269b],.s 0x21050c044d00000440054200001100000904240000001900081440001001000110,.s 0x100000001010209000507000082030005210005000c0090001500500060011013100202,.s 0x500000000020c0005060400c40009056000050100034000050012004001001210021b,.s 0x21002100411109000005000106000903830000110505351091001800000001010c0301,.s 0x21002100401009000004000006010902220000110c0555102900180041001901140002]
def set18_38_152 : List Pair := (Classify.Pack.Term.reps18_38.drop 152).zip [.s 0x300210504044c0184054002c00420038500a10521110800b109021440001100c9425b,.s 0x20803010302011405000800002401110010011100180020000200220030088c125b,.s 0x90804020903420340001a042000220011044a00020021088400c0062101080330189f,.a 0xb1a27a254890812836577134650361f34200142614260 0x40040148 2 [0x808100000245b,0x6080c0000269b,0x408080000279a],.a 0xb1245a192590827836577134650361f34200142614260 0x20040148 1 [0x208081000269b,0x3040c000027ab],.a 0xb1926a17299086783657f723060514512340132413240 0x80000139 2 [0xe080e020180000347b,0x280000148a,0x38000015ab],.s 0x10004000000050004009200090000060000000305020c00080008012900040317,.a 0xb1925a1529908678365760512f5340714230132413240 0x2000056a 1 [0x304080000246b]]
def set18_38_160 : List Pair := (Classify.Pack.Term.reps18_38.drop 160).zip [.a 0xb1529a1925908678365760512f5340714230132413240 0x2000056a 1 [],.a 0xb1426a1729908168365772346f6051512340132413240 0x80020000 8 [0x300000148a,0xd0204c000025ab,0x580000179b],.s 0xa0000020400100041040600120002000204f501000000100001020021001101d0000c,.s 0x200a3004308000a0000010804004618f2008c09020002010200f800480028011421cf,.s 0x120321006208500242040004160082105200ee05040100008200800c48003a04060c42,.a 0xb1a29a2548908168365760524f5130714230123412340 0x4000012a 2 [0x808100000245b,0x284030c0408100000467b,0x40c0420082000379a],.a 0xb1629a1925908678365760524f5130714230123412340 0x20040568 1 [0x20c082000245b,0x80000148a],.s 0x21000300050005000600c200000a00001000000a0000d001020000000101000809]
def set18_38_168 : List Pair := (Classify.Pack.Term.reps18_38.drop 168).zip [.s 0x21000300050005000600c200000a00001000000a0000d001020000000101000809,.s 0x30001000100050000008803030101008100110284009904060009002800500400,.a 0xb1246a1927908268365771634f6051514230132413240 0x6000013a 16 [0x3440383038200035ab,0x1c40103000279b],.s 0x300000003000100040002018a001003a1001803000010001810120001000001dc091c,.s 0x1100210020000000000020000000110141000109050311004800140a00000900000404,.s 0x1110501042b010801040126049a000103000811000c146000b104c00a60009801c80403,.a 0xb1926a1529908678365760514f5230712340132413240 0x20040568 2 [0xc1000145b,0xc000017ab],.s 0x10000020201010001050300008a000003900209030c002102180850006900a100160d0b]
def set18_38_176 : List Pair := (Classify.Pack.Term.reps18_38.drop 176).zip [.s 0x2101410209030900040000058011224110004803050535008108d80021000910820909,.s 0x60002000000050105010400c20011004202040001000502151806000801b10006051b,.s 0x3000000220001000101220102001003510018090d0044003040420a01001101da051c,.s 0xc0000000200440044002608c80521034100190521034100012020060000190100080c,.s 0x50900000300540084052600c800210341001805090381003900220600400001000c0d,.s 0x14001100410141082000080400004104010909002402050004064100010112010b,.s 0x2000100040006014203030100005a000c011102050000000001d901060001,.s 0x50000010800040014050404c9010000000200001002700010010800200010000901d9]
def set18_38_184 : List Pair := (Classify.Pack.Term.reps18_38.drop 184).zip [.s 0xa00000122034e00100404004008080574404103280000000100080c21001800101097,.s 0x90001001000000822010a08000001000200890003040008c902a00021000802dd0a06,.s 0x29004a00020088000305120581007005110941001003010c0000010004404c,.a 0xa124890816837567b146b2645f6031351420142514250 0x60000367 7 [0xc301c10002279,0x2c0000157a,0x10000019ab],.s 0x100011030601020a04004800250100000800100900022108020002002900c81408,.a 0xb1a29a2548908168375671524f5031312460142614260 0x18002014a 1567 [0x4982000b80c01f084006501000445b,0x930a02320400d641809350800ff82007200000667b,0x1f64181dec0800bc82038ec0000479a],.s 0x300100029004a0306030004810008054100d50501020009d108080c00000100ac2345,.s 0x30000006003800420000905210241004905000200009108000620000100082998]
def set18_38_192 : List Pair := (Classify.Pack.Term.reps18_38.drop 192).zip [.s 0x90010002a020a02460020040803080065100401110268091008040a40000804ad009c,.s 0x1004220302080401240411020000240004002008000900080e0a21041804bd115d,.s 0x900000008090118008200400000010000030081000900e100050040004101010214101a,.s 0x900011008210350018209000202002100020091000a00a0008d00500c21011002b41614,.s 0x10000020100000200030001000300520001000300940301000100010094045e,.s 0x10100000201000002000300010003005b00010003009d00080001000100bc045e,.s 0x509010004420000009200610422058210f805200300001102450641080000144083,.a 0xb172aa19489082783756f746050312361420142614260 0x4000014b 2 [0x810081000257a,0x101000169b]]
def set18_38_200 : List Pair := (Classify.Pack.Term.reps18_38.drop 200).zip [.s 0xa00080009001801700018050005010511080a00090591000c10000000010000a80609,.s 0xa00080000001000780018040004010011080800010100000010000020000800a00051,.s 0xa0009010a001a0072000a06030003005008db00030501009510080001010006140251,.s 0x300090008004a0020000a0022050300420073060a0551002112180600001100040a4c,.s 0xa001100620a530071060305340c50111800100502090a004208fe0c00100200042d4a,.s 0x100021030208020221002608000108004602000902012001900a2205d8012a07cf,.s 0x2010000400301012000020022024000c805000019011109a0062100c801140805,.s 0x101009204420a010304020600900922006304f909000a4801a1185a002110c80534040a]
def set18_38_208 : List Pair := (Classify.Pack.Term.reps18_38.drop 208).zip [.s 0x9001100020430004109040092000043020c8b02050005021802c80c01019900940d1d,.s 0x9001000000410004109240110030440010c01000d08410331004206010091019a0814,.s 0xd0440001500810102084c080900810a04050000210109018e08410259001c0215,.s 0x909010301000100410004010200011000001200000055229100920001025108b80017,.s 0x90908030100090048008204030001140000170000055000110098000103010ab80310,.s 0x26910480081180a1002080308000081001209001001021022c8186100010a1d0015,.s 0x8040100800906000a084001010080020209000040101102010040021902c90811,.s 0x20800090301000800080c030103000200b80111001202900004002202310889004f]
def set18_38_216 : List Pair := (Classify.Pack.Term.reps18_38.drop 216).zip [.s 0x10401000000080180050601100020008008010505010400b9018a002900b100d80314,.s 0x2000200048000801010400040000200040000009001105000800a0180900a800d80003,.s 0x20400000401010104004601010101001100110040008108040040009801c80219,.s 0x3000000050501010000c40104000802500004030000800015405600010180005c091a,.s 0x22044c050400900541064008200581001905211100000901081841001120504849,.s 0x30024038109140001050008540902000300e8001105b1029048840000020100c60500,.a 0xb1926a17299086783647f723060514512340132413240 0x60040000 28 [0xc000014ab,0xc20341000257b,0x241000158a],.s 0x30200000501040004000001d60002030202e400000191021408040021020800d60008]
def set18_38_224 : List Pair := (Classify.Pack.Term.reps18_38.drop 224).zip [.s 0x2000500050301010600d401010209001d0005011100300006000903b808180406,.s 0x180022004109320041052000000600085601080c060510110001ac06000100050a050b,.s 0x201220380098209020001040401464852018c050400a401820018004800a8011c25cb,.s 0x44001000508000000900061082005810808052103001000000c0a41000920554849,.s 0x1000100000002010000030001000100150003000100d501050001010000dc0216,.s 0x100149090208200100002003010001000800030411008802100603003900d80e4a,.s 0x80048010100080128001a000109000502008800200040001822080c01001800b804de,.s 0x1800000038000a08200988082005000b01000900210081000008810621080800140200]
def set18_38_232 : List Pair := (Classify.Pack.Term.reps18_38.drop 232).zip [.s 0x4210084050201140c40009001000405028109010041001001040041021900100ccd,.s 0x50610008400060822006404900000010500a109000408006900000602063910510416,.a 0xb1a24a2947908168374671526f6031312450142514250 0x20040367 1 [0x830204080000356b,0x80000179b],.s 0x24000500050005090000d000000900020100000005005108880000000101000807,.a 0xb1529a125890816837467142560523f53400132413240 0x20040137 1 [0xc0000167b],.a 0xa14279081283746715b4b162560523f53400132413240 0x20080137 1 [0x208081000258a,0x2040800002679],.s 0x30001000600040104030000d800010251020d0115020902111018000901b901d80b04,.s 0x44400810c0500100460084209000201000908000504008141a80a61000101160019]
def set18_38_240 : List Pair := (Classify.Pack.Term.reps18_38.drop 240).zip [.s 0x9000500050014050000d00000030002040000001c0a0c00060000010101000907,.s 0x5000a060000230009036100020010002000ae000405040870110206000502010e04ed,.s 0x2200030003000309000000090000d00006000000060052098c0000010001000801,.s 0x30000000a00090209030000000096051400000000040000d201020000008000020100,.s 0x100220083000301120d0009040100009a000600000436008a088c002801ba080448ca,.s 0xa00410128001b050100060006004000a809020514090001720c00001208142545,.s 0x3000800090200021b0403010e01440540003600160154094201d2002805ba09040e61,.s 0x88040000030541003004621504052009821088110a0740004801c80660001200006d4c]
def set18_38_248 : List Pair := (Classify.Pack.Term.reps18_38.drop 248).zip [.s 0x4100200001008300020a001404004401100800050a1802002000e8000000da00022168,.s 0x50600000003000023006100100184002010100008050800e8001806000002000a00e7,.s 0xa00010300034300100500051405621118000c00120040015808c0000000580002270c,.s 0x220089000211100001030001000008003100081000010909101482000000d000ae0a02,.s 0xf0900050300420123036a00080003005200da02100000113510980601010102180c16,.s 0x300030002042200010024010a03240050041b0a0c0044027144420900019805160403,.s 0xc000c000e01020544141400000004100100080000020100000000060102c102cd,.s 0x8050081050011050145010411d4010100000200101100710018009a0061001001100314]
def set18_38_256 : List Pair := (Classify.Pack.Term.reps18_38.drop 256).zip [.s 0x2100420082001110010101090000a000040008180805420052009a0000011001102448,.s 0x30004300020001100111000804000b114002a01100010502510808000900b801da030c,.s 0x2b034200030003101001021102000000c20072000c0036115400080000001000102163,.s 0x30004203030003100010001100000200c20488000811440884000200000012010c2287,.s 0x5000100000009010400560003000100810505021d021100080008042801420110,.s 0x120008002c010014040605002000010010000904001000010c0503022000cd0707,.s 0x50001000c0100050000540000000102010000021c0211000c000004890140010d,.s 0x120309000200100013010300044048106000160008050040300110000000d80006042f]
def set18_38_264 : List Pair := (Classify.Pack.Term.reps18_38.drop 264).zip [.s 0x303000a000900090600000000220908004800000004003001020000000202000181,.s 0x9000300020028020004020404010c4102005c0028005441440100040805aa03100261,.a 0x8903634051012565a27b79146926abf24b014a6b4a6b1 0x20060123 2 [0xc10001458,0xc20204080000378a],.s 0x500000009000c010c040000d200000300020100000095061400000000001000020106,.a 0xb1246a142990816836456057271534f52300132413240 0x80040136 7 [0xa080282030000035ab,0xa020080000279b],.s 0x1050102050000850104000000d0040100400a0105050024000009ec0069002121d00009,.s 0x8300011101000101000000110101000001000c00444039088e000900b800d60404,.s 0x300342030900881000100005021400002608a21400004601a8008400000112000a21af]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_38_0 : good 18 openCases18_38 set18_38_0 = true := by decide +kernel
  private theorem pass18_38_8 : good 18 openCases18_38 set18_38_8 = true := by decide +kernel
  private theorem pass18_38_16 : good 18 openCases18_38 set18_38_16 = true := by decide +kernel
  private theorem pass18_38_24 : good 18 openCases18_38 set18_38_24 = true := by decide +kernel
  private theorem pass18_38_32 : good 18 openCases18_38 set18_38_32 = true := by decide +kernel
  private theorem pass18_38_40 : good 18 openCases18_38 set18_38_40 = true := by decide +kernel
  private theorem pass18_38_48 : good 18 openCases18_38 set18_38_48 = true := by decide +kernel
  private theorem pass18_38_56 : good 18 openCases18_38 set18_38_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_38_64 : good 18 openCases18_38 set18_38_64 = true := by decide +kernel
  private theorem pass18_38_72 : good 18 openCases18_38 set18_38_72 = true := by decide +kernel
  private theorem pass18_38_80 : good 18 openCases18_38 set18_38_80 = true := by decide +kernel
  private theorem pass18_38_88 : good 18 openCases18_38 set18_38_88 = true := by decide +kernel
  private theorem pass18_38_96 : good 18 openCases18_38 set18_38_96 = true := by decide +kernel
  private theorem pass18_38_104 : good 18 openCases18_38 set18_38_104 = true := by decide +kernel
  private theorem pass18_38_112 : good 18 openCases18_38 set18_38_112 = true := by decide +kernel
  private theorem pass18_38_120 : good 18 openCases18_38 set18_38_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_38_128 : good 18 openCases18_38 set18_38_128 = true := by decide +kernel
  private theorem pass18_38_136 : good 18 openCases18_38 set18_38_136 = true := by decide +kernel
  private theorem pass18_38_144 : good 18 openCases18_38 set18_38_144 = true := by decide +kernel
  private theorem pass18_38_152 : good 18 openCases18_38 set18_38_152 = true := by decide +kernel
  private theorem pass18_38_160 : good 18 openCases18_38 set18_38_160 = true := by decide +kernel
  private theorem pass18_38_168 : good 18 openCases18_38 set18_38_168 = true := by decide +kernel
  private theorem pass18_38_176 : good 18 openCases18_38 set18_38_176 = true := by decide +kernel
  private theorem pass18_38_184 : good 18 openCases18_38 set18_38_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_38_192 : good 18 openCases18_38 set18_38_192 = true := by decide +kernel
  private theorem pass18_38_200 : good 18 openCases18_38 set18_38_200 = true := by decide +kernel
  private theorem pass18_38_208 : good 18 openCases18_38 set18_38_208 = true := by decide +kernel
  private theorem pass18_38_216 : good 18 openCases18_38 set18_38_216 = true := by decide +kernel
  private theorem pass18_38_224 : good 18 openCases18_38 set18_38_224 = true := by decide +kernel
  private theorem pass18_38_232 : good 18 openCases18_38 set18_38_232 = true := by decide +kernel
  private theorem pass18_38_240 : good 18 openCases18_38 set18_38_240 = true := by decide +kernel
  private theorem pass18_38_248 : good 18 openCases18_38 set18_38_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_38_256 : good 18 openCases18_38 set18_38_256 = true := by decide +kernel
  private theorem pass18_38_264 : good 18 openCases18_38 set18_38_264 = true := by decide +kernel
end
def table18_38 := set18_38_0 ++ set18_38_8 ++ set18_38_16 ++ set18_38_24 ++ set18_38_32 ++ set18_38_40 ++ set18_38_48 ++ set18_38_56 ++ set18_38_64 ++ set18_38_72 ++ set18_38_80 ++ set18_38_88 ++ set18_38_96 ++ set18_38_104 ++ set18_38_112 ++ set18_38_120 ++ set18_38_128 ++ set18_38_136 ++ set18_38_144 ++ set18_38_152 ++ set18_38_160 ++ set18_38_168 ++ set18_38_176 ++ set18_38_184 ++ set18_38_192 ++ set18_38_200 ++ set18_38_208 ++ set18_38_216 ++ set18_38_224 ++ set18_38_232 ++ set18_38_240 ++ set18_38_248 ++ set18_38_256 ++ set18_38_264
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_38 : Eliminate 18 Classify.Pack.Term.reps18_38 openCases18_38 := by
  exact Audit.Short.finish table18_38 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_38_0 pass18_38_8) pass18_38_16) pass18_38_24) pass18_38_32) pass18_38_40) pass18_38_48) pass18_38_56) pass18_38_64) pass18_38_72) pass18_38_80) pass18_38_88) pass18_38_96) pass18_38_104) pass18_38_112) pass18_38_120) pass18_38_128) pass18_38_136) pass18_38_144) pass18_38_152) pass18_38_160) pass18_38_168) pass18_38_176) pass18_38_184) pass18_38_192) pass18_38_200) pass18_38_208) pass18_38_216) pass18_38_224) pass18_38_232) pass18_38_240) pass18_38_248) pass18_38_256) pass18_38_264) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_38 : List Nat := []
theorem final18_38 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_38 retained18_38 :=
  finish18 _ _ _ screened18_38 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_39 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(2,8),(3,9),(4,9),(5,9),(6,10),(7,10),(7,11),(8,11)],[6,8,9,10,11,0,7,1,2,3,4,5],1710348,24)
end Orchard.Orbit
namespace Orchard.Stage
def s18_39_0 : List Triple := Classify.Keys.row 7 0x8938a478568016025034
def s18_39_1 : List Triple := Classify.Keys.row 7 0x8938a478568016024035
def s18_39_2 : List Triple := Classify.Keys.row 7 0x8938a478568016023045
def s18_39_3 : List Triple := Classify.Keys.row 7 0x8938a478568015024036
def s18_39_4 : List Triple := Classify.Keys.row 7 0x8938a478568015023046
def s18_39_5 : List Triple := Classify.Keys.row 7 0x8938a478568012036045
def s18_39_6 : List Triple := Classify.Keys.row 7 0x8938a478568012035046
def s18_39_7 : List Triple := Classify.Keys.row 7 0x8938a458678016025034
def s18_39_8 : List Triple := Classify.Keys.row 7 0x8938a458678015024036
def s18_39_9 : List Triple := Classify.Keys.row 7 0x8938a458678015023046
def s18_39_10 : List Triple := Classify.Keys.row 7 0x8938a458678012035046
def s18_39_11 : List Triple := Classify.Keys.row 7 0x6837845889a019025034
def s18_39_12 : List Triple := Classify.Keys.row 7 0x5838a4786890291799ab
def s18_39_13 : List Triple := Classify.Keys.row 7 0x5837846889a06919b279
def s18_39_14 : List Triple := Classify.Keys.row 7 0x5837846889a02917969b
def s18_39_15 : List Triple := Classify.Keys.row 4 0x8938a478568
def s18_39_16 : List Triple := Classify.Keys.row 4 0x8938a458678
def s18_39_17 : List Triple := Classify.Keys.row 4 0x6837845889a
def s18_39_18 : List Triple := Classify.Keys.row 4 0x5838a478689
def s18_39_19 : List Triple := Classify.Keys.row 4 0x5837846889a
def s18_39_20 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_39_0 : List (List Triple) := [s18_39_0,s18_39_1,s18_39_2,s18_39_3,s18_39_4,s18_39_5,s18_39_6]
private def maps18_39_0 : List Nat := [946151871998576585903282607095814,946151871998576585903282607095813,946151871998576585903282607095812,946151871998576585903282607095810,946151871998576585903282607095811,946151871998576585903282607095809,946151871999683390547705184124932,946151871999683390547705184124931,946151871998576585903282607095808,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_39_1 : List (List Triple) := [s18_39_7,s18_39_8,s18_39_9,s18_39_10]
private def maps18_39_1 : List Nat := [946151867466211566992829672849411,946151871998576585903282607095811,946151867465104762348407095820290,946151871998576585903282607095810,946151867466211566992829672849410,946151867466211566992829672849409,946151867465104762348407095820288,946151871999683390547705184124930,946151867465104762348407095820289,946151871998576585903282607095808,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_39_2 : List (List Triple) := [s18_39_11]
private def maps18_39_2 : List Nat := [946151867465104762348407095820288,946151871998576585903282607095808,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_39_3 : List (List Triple) := [s18_39_12]
private def maps18_39_3 : List Nat := [946151871998576585903282607095808,946143201884862046457825468203008]
def kids18_39_4 : List (List Triple) := [s18_39_13,s18_39_14]
private def maps18_39_4 : List Nat := [946151871998576585903282607095809,946143196784706244958590518018048,946143196784706244958590518018049,946143196785813049603013095047168,946151871998576585903282607095808,946151871999683390547705184124928]
def kids18_39_5 : List (List Triple) := [s18_39_15,s18_39_16,s18_39_17,s18_39_18,s18_39_19]
private def maps18_39_5 : List Nat := [946143206419440674657123556507650,946151862366055765493594722664452,946143197069155038575207913996288,946151866899527589048455134445572,946151862366055765493594722664451,946143206136098685684943837052928,946151866899527589048455134445571,946143206136098685684943837052930,946151862649397754465789541613572,946143196785813049603013095047168,946151867466211566992829672849412,946151862649397754465789541613571,946143206419440674657123556507648,946151867466211566992829672849411,946143197069155038575207913996290,946151871716341401575525464670212,946143201319284873157873506828288,946143196784706244958590518018052,946151871716341401575525464670211,946143201885968851102248045232128,946143201884862046457825468203011,946151862649397754465789541613570,946143197069155038575207913996289,946151871716341401575525464670210,946143206136098685684943837052929,946151867465104762348407095820290,946143206419440674657123556507649,946151862649397754465789541613569,946151871716341401575525464670209,946151862366055765493594722664448,946151866899527589048455134445568,946151862649397754465789541613568,946151871716341401575525464670208,946151867465104762348407095820289,946151867466211566992829672849408,946151871998576585903282607095808]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_39_0 : allSteps graph18_39.1 kids18_39_0 (starPaths graph18_39.1 s18_39_15 0xba9876543210 8) maps18_39_0 = true := by decide +kernel
  theorem branch18_39_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_39_0, Remainder graph18_39.1 B m keys) :
      Remainder graph18_39.1 s18_39_15 m keys :=
    reduce 0xba9876543210 8 maps18_39_0 pass18_39_0 h
  private theorem pass18_39_1 : allSteps graph18_39.1 kids18_39_1 (starPaths graph18_39.1 s18_39_16 0xba9876543210 8) maps18_39_1 = true := by decide +kernel
  theorem branch18_39_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_39_1, Remainder graph18_39.1 B m keys) :
      Remainder graph18_39.1 s18_39_16 m keys :=
    reduce 0xba9876543210 8 maps18_39_1 pass18_39_1 h
  private theorem pass18_39_2 : allSteps graph18_39.1 kids18_39_2 (starPaths graph18_39.1 s18_39_17 0xba9876543210 8) maps18_39_2 = true := by decide +kernel
  theorem branch18_39_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_39_2, Remainder graph18_39.1 B m keys) :
      Remainder graph18_39.1 s18_39_17 m keys :=
    reduce 0xba9876543210 8 maps18_39_2 pass18_39_2 h
  private theorem pass18_39_3 : allSteps graph18_39.1 kids18_39_3 (starPaths graph18_39.1 s18_39_18 0xba8765432109 8) maps18_39_3 = true := by decide +kernel
  theorem branch18_39_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_39_3, Remainder graph18_39.1 B m keys) :
      Remainder graph18_39.1 s18_39_18 m keys :=
    reduce 0xba8765432109 8 maps18_39_3 pass18_39_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_39_4 : allSteps graph18_39.1 kids18_39_4 (starPaths graph18_39.1 s18_39_19 0xba8765432109 8) maps18_39_4 = true := by decide +kernel
  theorem branch18_39_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_39_4, Remainder graph18_39.1 B m keys) :
      Remainder graph18_39.1 s18_39_19 m keys :=
    reduce 0xba8765432109 8 maps18_39_4 pass18_39_4 h
  private theorem pass18_39_5LL : allSteps graph18_39.1 kids18_39_5 (List.take 9 (List.take 18 (starPaths graph18_39.1 s18_39_20 0xba9765432108 8))) (List.take 9 (List.take 18 maps18_39_5)) = true := by decide +kernel
  private theorem pass18_39_5LR : allSteps graph18_39.1 kids18_39_5 (List.drop 9 (List.take 18 (starPaths graph18_39.1 s18_39_20 0xba9765432108 8))) (List.drop 9 (List.take 18 maps18_39_5)) = true := by decide +kernel
  private theorem pass18_39_5L : allSteps graph18_39.1 kids18_39_5 (List.take 18 (starPaths graph18_39.1 s18_39_20 0xba9765432108 8)) (List.take 18 maps18_39_5) = true := divide 9 pass18_39_5LL pass18_39_5LR
  private theorem pass18_39_5RL : allSteps graph18_39.1 kids18_39_5 (List.take 9 (List.drop 18 (starPaths graph18_39.1 s18_39_20 0xba9765432108 8))) (List.take 9 (List.drop 18 maps18_39_5)) = true := by decide +kernel
  private theorem pass18_39_5RR : allSteps graph18_39.1 kids18_39_5 (List.drop 9 (List.drop 18 (starPaths graph18_39.1 s18_39_20 0xba9765432108 8))) (List.drop 9 (List.drop 18 maps18_39_5)) = true := by decide +kernel
  private theorem pass18_39_5R : allSteps graph18_39.1 kids18_39_5 (List.drop 18 (starPaths graph18_39.1 s18_39_20 0xba9765432108 8)) (List.drop 18 maps18_39_5) = true := divide 9 pass18_39_5RL pass18_39_5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_39_5 : allSteps graph18_39.1 kids18_39_5 (starPaths graph18_39.1 s18_39_20 0xba9765432108 8) maps18_39_5 = true := divide 18 pass18_39_5L pass18_39_5R
  theorem branch18_39_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_39_5, Remainder graph18_39.1 B m keys) :
      Remainder graph18_39.1 s18_39_20 m keys :=
    reduce 0xba9765432108 8 maps18_39_5 pass18_39_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_39 : List Nat := [0x9ab68956748a37835a34b25b24723617916b14512a058046029013,0x9ab68948a45737836b35a26725b23417915614b12a058046029013,0x9ab68948a45737835634b26725b23a17916b15a124058046029013,0x9ab68956748a37836b34525b24723a17915a14b126058046029013,0x9ab68956747838a36b34525a24b23717915b14a126058046029013,0x9ab68956747838a36b34525b24a23717915a14b126058046029013,0x9ab68947845a38a36b35726725b23417915614b12a058046029013,0x9ab68947845b38a36b35726725a23417915614a12b058046029013,0x9ab68947845638a36b35726725a24b17915b14a123058034029016,0x9ab68947845638a36b35726725b24a17915a14b123058034029016,0x89a69b5784673ab35634825a24b23717915b14a126068045029013,0x89a69b5784ab36735a34825624723b17915b14612a068045029013,0x89a69b5784ab36735b34825624723a17915a14612b068045029013,0x89a69b5674783ab35834625a24b23717915b14a126068045029013,0x89a69b56747836835a34b25b24a2371ab179145126058046029013,0x89a69b56747836835b34a25a24b2371ab179145126058046029013,0x89a69b5674783ab36834525a24b23717915b14a126058046029013,0x89a69b5674783ab36834525b24a23717915a14b126058046029013,0x89a69b47845a36835734b26725b23a1ab179156124058046029013,0x89a69b47845b36835734a26725a23b1ab179156124058046029013,0x89a69b47845a3ab36835726725b23417915614b12a058046029013,0x89a69b5ab47836835734a26724523b17915614b12a058046029013,0x89a69b47845b3ab36835726725a23417915614a12b058046029013,0x89a69b5ab47836835734b26724523a17915614a12b058046029013,0x89a69b4784563ab36835726725a24b17915b14a123058034029016,0x89a69b4784563ab36835726725b24a17915a14b123058034029016,0x89a69b4684573ab37835626725a24b17915b14a123058034029016,0x89a69b4684573ab37835626725b24a17915a14b123058034029016,0x78956748a45b3ab36829b25a24623719a16b147135069058034012,0x78956b48a4573ab36829b25a24623719a16714b135069058034012,0x9ab78948a45636835734b26725b23a16b15a147129069058024013,0x7895ab48a45636835734b29b26723a19a16b147125069058024013,0x7895ab46845738a36b29b25624a23719a16714b135069058034012,0x7895ab46845738a36b29a25624b23719b16714a135069058034012,0x9ab78946845b38a35634726725a23b16b15714a129069058024013,0x89a56747845b3ab36829b25a24623717916b14a135069058034012,0x89a56746845b3ab37829b25a24723617916b14a135069058034012,0x89a56b47845a36835734b29b26723a1ab179146125069058024013,0x89a56747846b36835b34a29b25a2371ab179145126069058024013,0x89a6784ab45736b35a34829b25623717915b14612a069058024013,0x89a56b4684573ab37827925a24b23619b16714a135069058034012,0x89a5ab46845737836b27925624b23a19b16714a135069058034012,0x89a5ab46845737835634b27926b23a19b16714a125069058024013,0x89a5ab47845636835734b27926b23a19b16714a125069058024013,0x89a5674ab46837836b34527925b23a19b15a147126069058024013,0x89a6784ab45636b35734827925b23a19b15a147126069058024013,0x89a5ab47846b36835734a27925623b19b16714512a069058024013,0x9ab57848a46736835a34b26925b23717916b14512a089056024013,0x9ab57846845b38a36726925a24723b17916b14a135089056034012,0x9ab67846b45838a35726925a24723b17915b14a136089056034012,0x9ab67848a45b36b35834726925723a17915a14612b089056024013,0x69b5684ab47838a36735b29a25723417915a14612b089045026013,0x69b57848a46736835a34b29a25b2371ab179145126089056024013,0x69b57848a46736835a34b29a25b2371ab179156124089045026013,0x69b57848a45b36835a34729a26723b1ab179146125089056024013,0x69b58a47845b36835734a29a26723b1ab179146125089056024013,0x9ab58a56746837836b34a27924b23516915b14712a089045026013,0x9ab57856b46838a36734b27924a23516915a14712b089045026013,0x69b5ab56847838a36734b27924a23519a15714612b089045026013,0x69b5784ab46838a35b34727925a23619a16714512b089056024013,0x69b6784ab45838a35b34727925a23619a15714612b089056024013,0x69b5684ab47838a36735b27925a23419a15714612b089045026013,0x69b6784ab45838a35727925a24623b19a15b147136089056034012,0x69b5784ab46838a36734527925a23b19a15b147126089056024013,0x69b6784ab45838a35734627925a23b19a15b147126089056024013,0x69b5684ab47838a35734627925a23b19a16715b124089045026013,0x69b5784ab46838a35634727925a23b19a16715b124089045026013,0x69b67848a45b3ab35834727925a23619a15714612b089056024013,0x69b58a4684573ab37827925b24a23619a16714b135089056034012,0x67958a4ab46837836b34529b25723a19a15b147126089056024013,0x67958a46845b3ab37829b25724a23619a16b147135089056034012,0x67957848a45b3ab36829b25a24623719a16b147135089056034012,0x6795784ab46838a36b34529a25b23719b15a147126089056024013,0x67957848a46b3ab36834529a25b23719b15a147126089056024013]
theorem sub18_39 : reps18_39 ⊆ reps18_39 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_39_0 : Remainder graph18_39.1 s18_39_0 18 reps18_39 :=
    close reps18_39 [x39,x31,x32,x33,x12,x21,x38,x43,x13,x46,x49,x14,x51,x53,x57,x16,x63,x27,x28] [946151862648290949821366964584501, 946143197069155038575207913996317] sub18_39 (by decide +kernel)
  theorem end18_39_1 : Remainder graph18_39.1 s18_39_1 18 reps18_39 :=
    close reps18_39 [x39,x30,x32,x33,x12,x21,x38,x43,x13,x46,x49,x14,x23,x51,x53,x24,x57,x63,x18,x19] [946143201884862046457825468203042, 946151866898420784404032557416504] sub18_39 (by decide +kernel)
  theorem end18_39_2 : Remainder graph18_39.1 s18_39_2 18 reps18_39 :=
    close reps18_39 [x30,x31,x32,x33,x12,x39,x43,x13,x22,x46,x49,x14,x23,x51,x53,x24,x57,x16,x63,x18,x27,x11] [946143201885968851102248045232161, 946143201885968851102248045232160, 946151871998576585903282607095859, 946151871998576585903282607095869, 946151867465104762348407095820345, 946151867465104762348407095820354, 946151871998576585903282607095873, 946143197068048233930785336967198, 946143197068048233930785336967199, 946151871998576585903282607095866] sub18_39 (by decide +kernel)
  theorem end18_39_3 : Remainder graph18_39.1 s18_39_3 18 reps18_39 :=
    close reps18_39 [x39,x30,x31,x33,x12,x21,x38,x43,x46,x49,x23,x51,x53,x15,x24,x57,x63,x18,x19] [946151862366055765493594722664503, 946151866898420784404032557416517] sub18_39 (by decide +kernel)
  theorem end18_39_4 : Remainder graph18_39.1 s18_39_4 18 reps18_39 :=
    close reps18_39 [x46,x30,x31,x32,x33,x12,x38,x43,x13,x22,x49,x23,x51,x53,x15,x24,x57,x16,x63,x18,x27,x19,x11] [946151862649397754465789541613615, 946151862649397754465789541613620, 946151867465104762348407095820351, 946151862649397754465789541613641, 946151867465104762348407095820360, 946151867465104762348407095820347, 946143197068048233930785336967196, 946151862649397754465789541613622] sub18_39 (by decide +kernel)
  theorem end18_39_5 : Remainder graph18_39.1 s18_39_5 18 reps18_39 :=
    close reps18_39 [x30,x31,x33,x12,x21,x39,x43,x46,x49,x14,x23,x51,x53,x15,x24,x57,x63,x18,x27] [946151866899527589048455134445636, 946151866899527589048455134445638, 946151866898420784404032557416516, 946151866898420784404032557416518] sub18_39 (by decide +kernel)
  theorem end18_39_6 : Remainder graph18_39.1 s18_39_6 18 reps18_39 :=
    close reps18_39 [x46,x30,x32,x33,x12,x21,x38,x43,x13,x22,x49,x14,x23,x51,x53,x15,x24,x57,x63,x18,x27] [946151867465104762348407095820336, 946151862648290949821366964584519, 946151867466211566992829672849456, 946151862649397754465789541613639] sub18_39 (by decide +kernel)
  theorem end18_39_7 : Remainder graph18_39.1 s18_39_7 18 reps18_39 :=
    close reps18_39 [x39,x31,x32,x33,x12,x21,x40,x43,x45,x46] [] sub18_39 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_39_8 : Remainder graph18_39.1 s18_39_8 18 reps18_39 :=
    close reps18_39 [x39,x30,x31,x33,x12,x21,x40,x43,x45,x46] [] sub18_39 (by decide +kernel)
  theorem end18_39_9 : Remainder graph18_39.1 s18_39_9 18 reps18_39 :=
    close reps18_39 [x46,x30,x31,x32,x33,x12,x40,x43,x13,x22,x45,x49,x53,x15,x24,x57,x63,x11] [946151867465104762348407095820352, 946151862649397754465789541613635, 946151867465104762348407095820348, 946151862649397754465789541613618] sub18_39 (by decide +kernel)
  theorem end18_39_10 : Remainder graph18_39.1 s18_39_10 18 reps18_39 :=
    close reps18_39 [x46,x30,x32,x33,x12,x21,x40,x43,x13,x22,x45,x49,x53,x57,x63] [946151867466211566992829672849470, 946151867465104762348407095820337, 946151867466211566992829672849457, 946151867465104762348407095820350] sub18_39 (by decide +kernel)
  theorem end18_39_11 : Remainder graph18_39.1 s18_39_11 18 reps18_39 :=
    close reps18_39 [x57,x27,x53,x31,x36,x12,x21,x32,x40,x43,x13,x22,x39,x46,x49,x14,x45,x19,x11] [946151862364948960849172145635338, 946151862648290949821366964584461, 946151862364948960849172145635339, 946151862364948960849172145635340, 946143201318178068513450929799213, 946143196785813049603013095047207] sub18_39 (by decide +kernel)
end
private def u18_39_12x0 := Classify.Keys.row 8 0x05838a4786890291799ab013
private def u18_39_12x1 := Classify.Keys.row 8 0x05838a4786890291799ab014
private def u18_39_12x2 := Classify.Keys.row 8 0x05838a4786890291799ab016
private def u18_39_14x0 := Classify.Keys.row 8 0x05837846889a02917969b016
private def u18_39_14x1 := Classify.Keys.row 8 0x05837846889a02917969b036
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_39_12x0 : Remainder graph18_39.1 u18_39_12x0 18 reps18_39 :=
    close reps18_39 [x3,x33,x25,x46,x19,x28,x43,x20,x11,x13,x14,x37,x21,x30,x31,x29,x44,x50] [946151871999683390547705184124932, 946151871999683390547705184124933, 946151871999683390547705184124934, 946151871999683390547705184124935, 946143197068048233930785336967168, 946143197068048233930785336967171] sub18_39 (by decide +kernel)
  private theorem end18_39_12x1 : Remainder graph18_39.1 u18_39_12x1 18 reps18_39 :=
    close reps18_39 [x2,x25,x33,x46,x19,x43,x20,x11,x12,x14,x44,x22,x30,x38,x29] [946151871716341401575525464670208, 946151871716341401575525464670211, 946151871716341401575525464670209, 946151871716341401575525464670210] sub18_39 (by decide +kernel)
  private theorem end18_39_12x2 : Remainder graph18_39.1 u18_39_12x2 18 reps18_39 :=
    close reps18_39 [x2,x51,x25,x33,x19,x28,x43,x20,x11,x12,x13,x55,x24,x32,x39,x29,x37,x44] [946151871999683390547705184124936, 946151871999683390547705184124937, 946143197068048233930785336967169, 946143197068048233930785336967170, 946143201884862046457825468203014, 946143201884862046457825468203015] sub18_39 (by decide +kernel)
  theorem end18_39_12 : Remainder graph18_39.1 s18_39_12 18 reps18_39 := by
    apply split_at [x0]
    have h : ends graph18_39.1 s18_39_12 [x0] = [u18_39_12x0,u18_39_12x1,u18_39_12x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_39_12x0,List.forall_mem_cons.mpr ⟨end18_39_12x1,List.forall_mem_cons.mpr ⟨end18_39_12x2,(by simp)⟩⟩⟩
  theorem end18_39_13 : Remainder graph18_39.1 s18_39_13 18 reps18_39 :=
    close reps18_39 [x51,x0,x1,x2,x16,x40,x55,x15,x24,x32,x65,x19,x28,x36,x43,x29,x37,x44,x11,x12,x21,x22,x30] [946151871999683390547705184124969, 946151871999683390547705184124968, 946151871999683390547705184124970, 946151871715234596931102887641125, 946151871716341401575525464670251, 946151871716341401575525464670254, 946151871998576585903282607095844, 946151871715234596931102887641123, 946151871715234596931102887641126, 946151871999683390547705184124972] sub18_39 (by decide +kernel)
  private theorem end18_39_14x0 : Remainder graph18_39.1 u18_39_14x0 18 reps18_39 :=
    close reps18_39 [x2,x51,x24,x32,x25,x40,x19,x20,x11,x12,x13,x65,x28,x36,x43,x29,x37,x44] [946143196784706244958590518018074, 946151871716341401575525464670232, 946143196784706244958590518018075, 946151871999683390547705184124954, 946151871716341401575525464670233, 946151871999683390547705184124955, 946143201318178068513450929799188, 946143201318178068513450929799189, 946143201318178068513450929799190, 946143201318178068513450929799187, 946143201318178068513450929799191, 946143201318178068513450929799186] sub18_39 (by decide +kernel)
  private theorem end18_39_14x1 : Remainder graph18_39.1 u18_39_14x1 18 reps18_39 :=
    close reps18_39 [x0,x51,x15,x25,x40,x36,x37,x12,x21,x30,x65,x19,x28,x43,x20,x29,x44] [946151871716341401575525464670231, 946151871716341401575525464670230, 946151871716341401575525464670229, 946151871716341401575525464670227, 946151871716341401575525464670228, 946151871716341401575525464670226, 946151871716341401575525464670224, 946143201318178068513450929799183, 946151871716341401575525464670225, 946151871716341401575525464670222, 946143201318178068513450929799182, 946151871716341401575525464670223] sub18_39 (by decide +kernel)
  theorem end18_39_14 : Remainder graph18_39.1 s18_39_14 18 reps18_39 := by
    apply split_at [x5]
    have h : ends graph18_39.1 s18_39_14 [x5] = [u18_39_14x0,u18_39_14x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_39_14x0,List.forall_mem_cons.mpr ⟨end18_39_14x1,(by simp)⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_39_0 : Remainder graph18_39.1 s18_39_15 18 reps18_39 := by
    apply branch18_39_0
    unfold kids18_39_0
    exact List.forall_mem_cons.mpr ⟨end18_39_0,List.forall_mem_cons.mpr ⟨end18_39_1,List.forall_mem_cons.mpr ⟨end18_39_2,List.forall_mem_cons.mpr ⟨end18_39_3,List.forall_mem_cons.mpr ⟨end18_39_4,List.forall_mem_cons.mpr ⟨end18_39_5,List.forall_mem_cons.mpr ⟨end18_39_6,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_39_1 : Remainder graph18_39.1 s18_39_16 18 reps18_39 := by
    apply branch18_39_1
    unfold kids18_39_1
    exact List.forall_mem_cons.mpr ⟨end18_39_7,List.forall_mem_cons.mpr ⟨end18_39_8,List.forall_mem_cons.mpr ⟨end18_39_9,List.forall_mem_cons.mpr ⟨end18_39_10,(by simp)⟩⟩⟩⟩
  private theorem joined18_39_2 : Remainder graph18_39.1 s18_39_17 18 reps18_39 := by
    apply branch18_39_2
    unfold kids18_39_2
    exact List.forall_mem_cons.mpr ⟨end18_39_11,(by simp)⟩
  private theorem joined18_39_3 : Remainder graph18_39.1 s18_39_18 18 reps18_39 := by
    apply branch18_39_3
    unfold kids18_39_3
    exact List.forall_mem_cons.mpr ⟨end18_39_12,(by simp)⟩
  private theorem joined18_39_4 : Remainder graph18_39.1 s18_39_19 18 reps18_39 := by
    apply branch18_39_4
    unfold kids18_39_4
    exact List.forall_mem_cons.mpr ⟨end18_39_13,List.forall_mem_cons.mpr ⟨end18_39_14,(by simp)⟩⟩
  private theorem joined18_39_5 : Remainder graph18_39.1 s18_39_20 18 reps18_39 := by
    apply branch18_39_5
    unfold kids18_39_5
    exact List.forall_mem_cons.mpr ⟨joined18_39_0,List.forall_mem_cons.mpr ⟨joined18_39_1,List.forall_mem_cons.mpr ⟨joined18_39_2,List.forall_mem_cons.mpr ⟨joined18_39_3,List.forall_mem_cons.mpr ⟨joined18_39_4,(by simp)⟩⟩⟩⟩⟩
end
theorem checked18_39 : Pack.Checked graph18_39.1 18 reps18_39 :=
  Orchard.Stage.finish joined18_39_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_39LL : passes 18 ((reps18_39.take 37).take 18) = true := by decide +kernel
  private theorem good18_39LR : passes 18 ((reps18_39.take 37).drop 18) = true := by decide +kernel
  private theorem good18_39L : passes 18 (reps18_39.take 37) = true := divide 18 good18_39LL good18_39LR
  private theorem good18_39RL : passes 18 ((reps18_39.drop 37).take 18) = true := by decide +kernel
  private theorem good18_39RR : passes 18 ((reps18_39.drop 37).drop 18) = true := by decide +kernel
  private theorem good18_39R : passes 18 (reps18_39.drop 37) = true := divide 18 good18_39RL good18_39RR
  private theorem good18_39 : passes 18 reps18_39 = true := divide 37 good18_39L good18_39R
end
theorem valid18_39 : ∀ k ∈ reps18_39, Packing (Keys.row 18 k) := sound good18_39
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_39 : List Nat := [0x89a69b4784563ab36835726725a24b17915b14a123058034029016]
def set18_39_0 : List Pair := (Classify.Pack.Term.reps18_39.drop 0).zip [.s 0x200050005000e0004000200030303041300010001021d000202040111080801dd,.a 0xa1235902178053772645561b2f2340b14360134613460 0x20000295 1 [0x20408000029ab],.s 0x2000c0011060401060006001203030205000100090501000c000402140808025b,.a 0xa15239021780537724565b234f2610b14360134613460 0x20040295 1 [0x2040c000029ab],.a 0xa14259021780547723565b134b2436f26100134613460 0x400238a9 2 [0x8081000002689],.s 0x52004540020020212544080015000040025001008080345018000000a15008100f803d3,.s 0x52004450008010310504080050a02030002028200090231010102c60445008c00e80091,.a 0xa1425902178054772635561b4b1236f23400134613460 0x20020298 1 [0x80000138a]]
def set18_39_8 : List Pair := (Classify.Pack.Term.reps18_39.drop 8).zip [.a 0xa14259021780547726355b164b2436f23100163416340 0x400038a9 2 [0x101000138a],.s 0x520044400020203125140880308020c0301012000080041008514520001005a00e0029d,.s 0x40004000200040004000300030600000000010001000000040018000000d7,.a 0xb1523a123590217247567368580634f61400134513450 0x80000294 11 [0x1a1806040580038200044ab,0x4c0000169b,0x60203c0000289a],.s 0x11000001260002010c0102000c0210030400030820202100080304031403d400100681,.s 0x4000400020004000400030003060000000001000100000004000c000000d7,.s 0x50005000c00040004030003000600000400000098000602000200000000c0,.s 0x50005000c00040004030003000600000400000058000602000200000000c0]
def set18_39_16 : List Pair := (Classify.Pack.Term.reps18_39.drop 16).zip [.a 0xb1524a142590217261377845680536f53400134613460 0x60023689 4 [0x20000013ab],.s 0x8040040000000041102040010000040005000000000105018000000045009000a041d1,.s 0x3000000050000000a00040303030902000001000903a8014200000001080002c1,.s 0x3000c0005000c050600040003030002090008000902a0018606000205080000c2,.s 0x8040040002010341122042000a02000001009b00000200010003860041009d00a04204,.s 0x30100000301000000010a0000020300040004002d0325004424240011010820880002,.a 0xb123aa142590217234677358480536f56100134613460 0x20024789 1 [0x3040c0000245b],.s 0x3000300000000000a00000303000500050009032c00050c0c0000010108000200]
def set18_39_24 : List Pair := (Classify.Pack.Term.reps18_39.drop 24).zip [.k,.s 0x8141040100000a4110204804080600000501000024002101c10441021002c9000020b1,.s 0x3000000010010000005000001000000210000002100000021000b0503081820000303,.s 0x484450c200800014180000804890200030101010004000008c50643060102d800e0233d,.s 0x10012804080001001000400004040004a0000200000304050800040910145011c405af,.s 0x3004800080000008001030a0005400402003003020030040000520800040a01d62246,.s 0xc080300400001020001024142001300034001000500011015111000080039015e034c,.s 0x2000c0008001006000102050c00110133040100010305000800080010001100560748]
def set18_39_32 : List Pair := (Classify.Pack.Term.reps18_39.drop 32).zip [.s 0x300030108000100030003000a04220006013000000036000001d20100040a01180006,.s 0x5000400000200100280000401060148010201000002018041440080000a05ce226b,.s 0x18000100014145010800020106010243010201000d021d402504120011025100de13c5,.s 0x400230202000300120262000201020194003409000304000200460a08007800140fec,.s 0x2210000000000030000000200020002002c080000020002000409100000010000eb,.s 0xc00080005000805000504000000010200000400000401000800000601011e03d7,.s 0x500050005000c00040004000003000600000400000058000600000200010000c1,.s 0x8000400080502000000010301020100010601000501040001000001ca00ce]
def set18_39_40 : List Pair := (Classify.Pack.Term.reps18_39.drop 40).zip [.s 0x800410021000300000000000401040040010009020004210200e60c080060000423e9,.s 0x90108001a05000040000c01280440000203020512050200c60300000a099a27c6,.s 0xc000800090008000a040600000002040100000604040100000000060101d6045b,.s 0x83410c0201001c0402040005060031004204204100050504a101420009447909540152,.a 0x906b18053771456612b3b254aa1523f53400132413240 0x4002069a 2 [0x1400001468],.s 0xc0008000100080008080800010601000400010500080100000001000102de009e,.s 0x400450004000e0000000b03280240050403010205000005010001019a059e,.s 0x4000001000008000000020100000304000010000100050000000802280104009f]
def set18_39_48 : List Pair := (Classify.Pack.Term.reps18_39.drop 48).zip [.s 0x2a00290001030301010504002204240100091000060022010e0c00040a008c0c25,.s 0x11000000010000000000020008410001020104000441460044000600000102018c01ae,.s 0x10001000500040000000601010203000100050005023800020009003901540184,.s 0x1000100030002010201020000010001010058000d0064002c020a0040001901ac1448,.s 0x500050005000c00040004000003000600000400000098000600000200010000c1,.a 0xb1a25a293590817836577234650461f41200132613260 0x100020137 101 [0x1561000e040588605100000434b,0x5884014c1000248a,0x9a0203300000269b],.s 0x80009000101000500040a000002020001000500000210004200000019018e0705,.s 0x448022d00050308040c052008000211020000040401001120020c610009091805d7]
def set18_39_56 : List Pair := (Classify.Pack.Term.reps18_39.drop 56).zip [.s 0x200250124000400000201020300880401010102110000062000880426099c,.s 0x110400080603060800000a000102210040000101210005010000010440029c1004,.a 0xb1234a192490827847567153650423f46100132613260 0x2000089a 1 [0x82000169b],.a 0xb1235a192590827846577163460523f51400132413240 0x2002089a 1 [0x308080000269b],.s 0x4000400040006010000010001000400010005000401000001010100da0151,.s 0x1000000030000000001000000000100030043000500050029020a0000010000a80404,.s 0x10022000b004204400000110000040010010202040404002000a0124800b011c008c7,.a 0xb1523a192590827846577143660512f53400132413240 0x2002089a 1 [0x308080000269b]]
def set18_39_64 : List Pair := (Classify.Pack.Term.reps18_39.drop 64).zip [.s 0x8004404000300000600090040000401000500000501040040020101c00212,.s 0x1000200040404020e031000000108026302040101002901080100006000d104a402ca,.a 0xb1523a192590827846577163450463f41200132613260 0x2000089a 1 [0xc1000169b],.s 0x40005000400040100000100010001000100050001000200010001005801d3,.s 0x100090108000000010101010001040400000400000030010801d0002805b000d20b8f,.s 0xa060010004000020404109200010003042500010201000100000001008101d602da,.s 0x1020000030009008103000302011200200082020205460018010e00480428010226e3,.s 0x7030804490081051100620004000000a2081c04140386041a01080648002a515804ad]
def set18_39_72 : List Pair := (Classify.Pack.Term.reps18_39.drop 72).zip [.s 0x50010004005000404019000010201040000010021000400000001008100d61189,.s 0x50501040400100040009000010201040000010025000400000001008000d000dc]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_39_0 : good 18 openCases18_39 set18_39_0 = true := by decide +kernel
  private theorem pass18_39_8 : good 18 openCases18_39 set18_39_8 = true := by decide +kernel
  private theorem pass18_39_16 : good 18 openCases18_39 set18_39_16 = true := by decide +kernel
  private theorem pass18_39_24 : good 18 openCases18_39 set18_39_24 = true := by decide +kernel
  private theorem pass18_39_32 : good 18 openCases18_39 set18_39_32 = true := by decide +kernel
  private theorem pass18_39_40 : good 18 openCases18_39 set18_39_40 = true := by decide +kernel
  private theorem pass18_39_48 : good 18 openCases18_39 set18_39_48 = true := by decide +kernel
  private theorem pass18_39_56 : good 18 openCases18_39 set18_39_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_39_64 : good 18 openCases18_39 set18_39_64 = true := by decide +kernel
  private theorem pass18_39_72 : good 18 openCases18_39 set18_39_72 = true := by decide +kernel
end
def table18_39 := set18_39_0 ++ set18_39_8 ++ set18_39_16 ++ set18_39_24 ++ set18_39_32 ++ set18_39_40 ++ set18_39_48 ++ set18_39_56 ++ set18_39_64 ++ set18_39_72
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_39 : Eliminate 18 Classify.Pack.Term.reps18_39 openCases18_39 := by
  exact Audit.Short.finish table18_39 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_39_0 pass18_39_8) pass18_39_16) pass18_39_24) pass18_39_32) pass18_39_40) pass18_39_48) pass18_39_56) pass18_39_64) pass18_39_72) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_39 : List Nat := []
theorem final18_39 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_39 retained18_39 :=
  finish18 _ _ _ screened18_39 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_40 : Certificate := ([(0,7),(1,8),(1,10),(1,11),(2,8),(2,10),(2,11),(3,9),(4,9),(5,9),(6,10),(8,11)],[6,9,10,0,7,1,2,8,11,3,4,5],2018788,48)
end Orchard.Orbit
namespace Orchard.Stage
def s18_40_0 : List Triple := Classify.Keys.row 7 0x9b17926989a016125134
def s18_40_1 : List Triple := Classify.Keys.row 7 0x9b17926989a015124136
def s18_40_2 : List Triple := Classify.Keys.row 7 0x9b17926989a012136145
def s18_40_3 : List Triple := Classify.Keys.row 7 0x9b12968979a08a378458
def s18_40_4 : List Triple := Classify.Keys.row 7 0x9b12968979a05838a478
def s18_40_5 : List Triple := Classify.Keys.row 7 0x9b12967989a068378458
def s18_40_6 : List Triple := Classify.Keys.row 7 0x9b12967989a058378468
def s18_40_7 : List Triple := Classify.Keys.row 7 0x2917969b89a068378458
def s18_40_8 : List Triple := Classify.Keys.row 7 0x2917969b89a058378468
def s18_40_9 : List Triple := Classify.Keys.row 4 0x9b17926989a
def s18_40_10 : List Triple := Classify.Keys.row 4 0x9b12968979a
def s18_40_11 : List Triple := Classify.Keys.row 4 0x9b12967989a
def s18_40_12 : List Triple := Classify.Keys.row 4 0x2917969b89a
def s18_40_13 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_40_0 : List (List Triple) := [s18_40_0,s18_40_1,s18_40_2]
private def maps18_40_0 : List Nat := [946151862649397754465789541613570,946151871716341401575525464670210,946151867466211566992829672849410,946151862366055765493594722664449,946151866899527589048455134445569,946151862649397754465789541613569,946151867466211566992829672849409,946151871716341401575525464670209,946151871999683390547705184124929,946151866899527589048455134445568,946151867466211566992829672849408,946151871716341401575525464670208]
def kids18_40_1 : List (List Triple) := [s18_40_3,s18_40_4]
private def maps18_40_1 : List Nat := [946151862366055765493594722664449,946151866899527589048455134445569,946151862649397754465789541613569,946151867466211566992829672849409,946151871716341401575525464670209,946151871998576585903282607095809,946151862649397754465789541613568,946151871716341401575525464670208,946151867465104762348407095820288]
def kids18_40_2 : List (List Triple) := [s18_40_5,s18_40_6]
private def maps18_40_2 : List Nat := [946151862366055765493594722664449,946151866899527589048455134445569,946151862649397754465789541613569,946151867466211566992829672849409,946151871716341401575525464670209,946151871998576585903282607095809,946151862649397754465789541613568,946151871716341401575525464670208,946151867465104762348407095820288]
def kids18_40_3 : List (List Triple) := [s18_40_7,s18_40_8]
private def maps18_40_3 : List Nat := [946143206418333870012700979478528,946151862366055765493594722664449,946151866899527589048455134445569,946143206134991881040521260023808,946151862649397754465789541613569,946151867466211566992829672849409,946143197068048233930785336967168,946151871716341401575525464670209,946143196784706244958590518018049,946151862649397754465789541613568,946151871716341401575525464670208,946151867466211566992829672849408]
def kids18_40_4 : List (List Triple) := [s18_40_9,s18_40_10,s18_40_11,s18_40_12]
private def maps18_40_4 : List Nat := [702813712297505463342929476435968,946143206419440674657123556507648,702822377876641374589088527024131,946151871998576585903282607095811,702813712296398658698506899406848,946143206418333870012700979478528,702822377877748179233511104053251,946143196784706244958590518018051,702813712297505463342929476435970,946143206419440674657123556507650,702822377877748179233511104053250,702822377877748179233511104053249,702822377876641374589088527024128,702822377877748179233511104053248,946143206419440674657123556507649,702813712297505463342929476435969,946151862364948960849172145635330,946151862364948960849172145635329,946151871998576585903282607095808,946151862366055765493594722664448]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_40_0 : allSteps graph18_40.1 kids18_40_0 (starPaths graph18_40.1 s18_40_9 0xba9876543201 8) maps18_40_0 = true := by decide +kernel
  theorem branch18_40_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_40_0, Remainder graph18_40.1 B m keys) :
      Remainder graph18_40.1 s18_40_9 m keys :=
    reduce 0xba9876543201 8 maps18_40_0 pass18_40_0 h
  private theorem pass18_40_1 : allSteps graph18_40.1 kids18_40_1 (starPaths graph18_40.1 s18_40_10 0xba9765432108 8) maps18_40_1 = true := by decide +kernel
  theorem branch18_40_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_40_1, Remainder graph18_40.1 B m keys) :
      Remainder graph18_40.1 s18_40_10 m keys :=
    reduce 0xba9765432108 8 maps18_40_1 pass18_40_1 h
  private theorem pass18_40_2 : allSteps graph18_40.1 kids18_40_2 (starPaths graph18_40.1 s18_40_11 0xba9765432108 8) maps18_40_2 = true := by decide +kernel
  theorem branch18_40_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_40_2, Remainder graph18_40.1 B m keys) :
      Remainder graph18_40.1 s18_40_11 m keys :=
    reduce 0xba9765432108 8 maps18_40_2 pass18_40_2 h
  private theorem pass18_40_3 : allSteps graph18_40.1 kids18_40_3 (starPaths graph18_40.1 s18_40_12 0xba9765432108 8) maps18_40_3 = true := by decide +kernel
  theorem branch18_40_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_40_3, Remainder graph18_40.1 B m keys) :
      Remainder graph18_40.1 s18_40_12 m keys :=
    reduce 0xba9765432108 8 maps18_40_3 pass18_40_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_40_4L : allSteps graph18_40.1 kids18_40_4 (List.take 10 (starPaths graph18_40.1 s18_40_13 0xba8765432109 8)) (List.take 10 maps18_40_4) = true := by decide +kernel
  private theorem pass18_40_4R : allSteps graph18_40.1 kids18_40_4 (List.drop 10 (starPaths graph18_40.1 s18_40_13 0xba8765432109 8)) (List.drop 10 maps18_40_4) = true := by decide +kernel
  private theorem pass18_40_4 : allSteps graph18_40.1 kids18_40_4 (starPaths graph18_40.1 s18_40_13 0xba8765432109 8) maps18_40_4 = true := divide 10 pass18_40_4L pass18_40_4R
  theorem branch18_40_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_40_4, Remainder graph18_40.1 B m keys) :
      Remainder graph18_40.1 s18_40_13 m keys :=
    reduce 0xba8765432109 8 maps18_40_4 pass18_40_4 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_40 : List Nat := [0x79a69b58a47b46837835b34a2572361671451290ab089056024013,0x89a79b56b47a46837835a34b2572361671451290ab069058024013,0x89a79b57a47846b36835b34a2562371671451290ab069058024013,0x79b68957a4ab47838a35b34625623716714512909a06b058024013,0x89a79b67847a45b36b35a3482562371571461290ab069058024013,0x79a68957856b4ab38a37b34624723516714512909b05a048026013,0x89a67b56847a45b3ab37827924623516915713409b05a048036012,0x89a67b56847a45b3ab37834627923516915712409b05a048026013,0x89a7ab56846745b37836b34a27923516915712409b05a048026013,0x89a67857b4ab45637a36b35827923416914712509b05a048026013,0x89a67b5784ab45637a36835b27923416914712509b05a048026013,0x9ab68957847a45b38a37b34626723517915612406b05a048029013,0x9ab68957847a45b38a37b35626723417914612506b05a048029013,0x89a69b57a47845b37b36834a2672351791561240ab058046029013,0x89a69b57b47845a37a36834b2672351791561240ab058046029013,0x89a69b67847a45b37b35a3482572361791561240ab058046029013,0x89a69b67847b45a37a35b3482572361791561240ab058046029013,0x89a67857b47a46b3ab35826924523717915613409b05a048036012,0x89a67b57847a45b3ab35634826923717914612509b06805a024013,0x89a7ab56747845b36b35834a26923717914612509b06805a024013]
theorem sub18_40 : reps18_40 ⊆ reps18_40 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_40_0 : Remainder graph18_40.1 s18_40_0 18 reps18_40 :=
    close reps18_40 [x1,x21,x22,x7,x9,x52,x55,x32,x39,x45,x34,x41,x47,x65,x36,x43,x49,x37,x44,x50] [946151871998576585903282607095818, 946151871998576585903282607095817, 946151867465104762348407095820296, 946151867465104762348407095820295, 946151871715234596931102887641098, 946151871715234596931102887641097, 946151866898420784404032557416456, 946151866898420784404032557416455] sub18_40 (by decide +kernel)
  theorem end18_40_1 : Remainder graph18_40.1 s18_40_1 18 reps18_40 :=
    close reps18_40 [x1,x23,x5,x7,x9,x55,x39,x45,x34,x41,x47,x65,x36,x49,x37] [946151862649397754465789541613587, 946151862649397754465789541613586] sub18_40 (by decide +kernel)
  theorem end18_40_2 : Remainder graph18_40.1 s18_40_2 18 reps18_40 :=
    close reps18_40 [x22,x21,x23,x5,x7,x9,x2,x3,x52,x55,x39,x45,x34,x41,x47,x65,x36,x43,x49,x37] [946151871715234596931102887641094, 946151862366055765493594722664465, 946151866899527589048455134445585, 946151862648290949821366964584454] sub18_40 (by decide +kernel)
  theorem end18_40_3 : Remainder graph18_40.1 s18_40_3 18 reps18_40 :=
    close reps18_40 [x43,x65,x36,x0,x1,x2,x3,x4,x16,x12,x13,x14,x25,x21,x22,x23,x59,x37] [702822377593299385616908807569408, 702822377594406190261331384598528, 702822368526355738507172884512768, 702822368527462543151595461541888] sub18_40 (by decide +kernel)
  theorem end18_40_4 : Remainder graph18_40.1 s18_40_4 18 reps18_40 :=
    close reps18_40 [x9,x65,x0,x1,x16,x12,x13,x25,x21,x22,x59,x37,x44,x31] [946143201884862046457825468203011, 946151867466211566992829672849413, 946143201885968851102248045232131, 946151867465104762348407095820293] sub18_40 (by decide +kernel)
  theorem end18_40_5 : Remainder graph18_40.1 s18_40_5 18 reps18_40 :=
    close reps18_40 [x16,x0,x1,x9,x15,x24,x25,x55,x58,x36,x37] [946143201319284873157873506828292, 946143196784706244958590518018052, 946143196785813049603013095047172, 946143201318178068513450929799172] sub18_40 (by decide +kernel)
  theorem end18_40_6 : Remainder graph18_40.1 s18_40_6 18 reps18_40 :=
    close reps18_40 [x9,x0,x1,x15,x16,x12,x24,x25,x21,x55,x58,x36,x43,x37,x44] [946143201318178068513450929799170, 946143201319284873157873506828290, 946143196784706244958590518018049, 946143196785813049603013095047169] sub18_40 (by decide +kernel)
  theorem end18_40_7 : Remainder graph18_40.1 s18_40_7 18 reps18_40 :=
    close reps18_40 [x0,x9,x10,x2,x3,x11,x15,x12,x13,x24,x25,x21,x22,x51,x32,x39,x58,x59,x40,x65,x36,x37] [946143196784706244958590518018063, 702822373344276355678635592777740, 946143201318178068513450929799184, 702822373344276355678635592777739, 946143196784706244958590518018064, 702822377877748179233511104053259, 946143201318178068513450929799183, 702822377877748179233511104053260] sub18_40 (by decide +kernel)
  theorem end18_40_8 : Remainder graph18_40.1 s18_40_8 18 reps18_40 :=
    close reps18_40 [x5,x0,x9,x10,x2,x11,x15,x12,x13,x24,x25,x21,x22,x51,x58,x59,x36,x43,x37,x44] [946143201318178068513450929799181, 946143201318178068513450929799182, 946151871716341401575525464670222, 946151871716341401575525464670221] sub18_40 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_40_0 : Remainder graph18_40.1 s18_40_9 18 reps18_40 := by
    apply branch18_40_0
    unfold kids18_40_0
    exact List.forall_mem_cons.mpr ⟨end18_40_0,List.forall_mem_cons.mpr ⟨end18_40_1,List.forall_mem_cons.mpr ⟨end18_40_2,(by simp)⟩⟩⟩
  private theorem joined18_40_1 : Remainder graph18_40.1 s18_40_10 18 reps18_40 := by
    apply branch18_40_1
    unfold kids18_40_1
    exact List.forall_mem_cons.mpr ⟨end18_40_3,List.forall_mem_cons.mpr ⟨end18_40_4,(by simp)⟩⟩
  private theorem joined18_40_2 : Remainder graph18_40.1 s18_40_11 18 reps18_40 := by
    apply branch18_40_2
    unfold kids18_40_2
    exact List.forall_mem_cons.mpr ⟨end18_40_5,List.forall_mem_cons.mpr ⟨end18_40_6,(by simp)⟩⟩
  private theorem joined18_40_3 : Remainder graph18_40.1 s18_40_12 18 reps18_40 := by
    apply branch18_40_3
    unfold kids18_40_3
    exact List.forall_mem_cons.mpr ⟨end18_40_7,List.forall_mem_cons.mpr ⟨end18_40_8,(by simp)⟩⟩
  private theorem joined18_40_4 : Remainder graph18_40.1 s18_40_13 18 reps18_40 := by
    apply branch18_40_4
    unfold kids18_40_4
    exact List.forall_mem_cons.mpr ⟨joined18_40_0,List.forall_mem_cons.mpr ⟨joined18_40_1,List.forall_mem_cons.mpr ⟨joined18_40_2,List.forall_mem_cons.mpr ⟨joined18_40_3,(by simp)⟩⟩⟩⟩
end
theorem checked18_40 : Pack.Checked graph18_40.1 18 reps18_40 :=
  Orchard.Stage.finish joined18_40_4
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_40 : passes 18 reps18_40 = true := by decide +kernel
theorem valid18_40 : ∀ k ∈ reps18_40, Packing (Keys.row 18 k) := sound good18_40
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_40 : List Nat := []
def set18_40_0 : List Pair := (Classify.Pack.Term.reps18_40.drop 0).zip [.s 0x1000503040111050802040104028100000495005100080001000800b908cc09d8,.s 0x804005010000000005200c00040090020302090180021500104200009802300102010c,.s 0x4000300000004030000200202002001810280008000041018000802090061051800d9,.s 0x2000004000004000c0080000602120201000102000800001100800309005a0188,.s 0x804021200000080104100c048000000202080104800200001042090098003000cc010c,.s 0x40011011100500400000408c0000a020208030210011100080a28009402100108047b,.s 0x10019000281001098014000001010408220100090808a8415a002424120466410a0c21,.s 0x94000110000800100401000cca00010201000108110000000100900014018c088a]
def set18_40_8 : List Pair := (Classify.Pack.Term.reps18_40.drop 8).zip [.s 0x90001002c0318010004021002050000c0040800f00b0600010104001401a608c8,.a 0xb0936a053791627714868043551264f42300132613260 0x20080000 1 [0x310083030408000044ab,0xc2000189a],.s 0x10c04000009048101080010000801000200000408e90102002006100010000c08d5,.a 0xa05389021780457726b324135561b4f46300136b136b0 0x600a0000 4 [0x82000147a,0xc20101024000039ab],.s 0x101030308010200100002050000000011085900e50021080800050015050d08e00851,.s 0x80003000a0020011406040004240201800049040900a8010e000800450209083000dc,.s 0x4000602020008001404140062000a028102900001000000040028054502080820001f,.s 0x20000000c0084000e0084000006030080000100000200060400000081080800c8]
def set18_40_16 : List Pair := (Classify.Pack.Term.reps18_40.drop 16).zip [.s 0x210401100c001404040504001401020805100801b00004002002140814001002c4,.s 0x80042001100c2040000010502008201240908002241580c0c0082080001180c24,.s 0x281020412000085140601400006000204f80100088909060021001806000984020e,.s 0x80025000d00100000040c10000901040108050030050400210209001100da000f]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_40_0 : good 18 openCases18_40 set18_40_0 = true := by decide +kernel
  private theorem pass18_40_8 : good 18 openCases18_40 set18_40_8 = true := by decide +kernel
  private theorem pass18_40_16 : good 18 openCases18_40 set18_40_16 = true := by decide +kernel
end
def table18_40 := set18_40_0 ++ set18_40_8 ++ set18_40_16
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_40 : Eliminate 18 Classify.Pack.Term.reps18_40 openCases18_40 := by
  exact Audit.Short.finish table18_40 (Audit.Short.merge (Audit.Short.merge pass18_40_0 pass18_40_8) pass18_40_16) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_40 : List Nat := []
theorem final18_40 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_40 retained18_40 :=
  finish18 _ _ _ screened18_40 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_41 : Certificate := ([(0,7),(0,9),(0,10),(1,8),(1,10),(1,11),(2,9),(3,10),(4,11),(5,11),(6,11),(9,11)],[11,0,1,2,3,7,8,9,10,4,5,6],1475708,12)
end Orchard.Orbit
namespace Orchard.Stage
def s18_41_0 : List Triple := Classify.Keys.row 6 0x8b2ab37b016025034
def s18_41_1 : List Triple := Classify.Keys.row 6 0x8b2ab37b016023045
def s18_41_2 : List Triple := Classify.Keys.row 6 0x8b2ab37b013026045
def s18_41_3 : List Triple := Classify.Keys.row 6 0x8b2ab37b012036045
def s18_41_4 : List Triple := Classify.Keys.row 6 0x8b23b7ab016025034
def s18_41_5 : List Triple := Classify.Keys.row 6 0x8b23b7ab013026045
def s18_41_6 : List Triple := Classify.Keys.row 6 0x8b23b7ab012036045
def s18_41_7 : List Triple := Classify.Keys.row 6 0x3b28b7ab016025048
def s18_41_8 : List Triple := Classify.Keys.row 6 0x3b28b7ab012048056
def s18_41_9 : List Triple := Classify.Keys.row 6 0x3b27b8ab016028045
def s18_41_10 : List Triple := Classify.Keys.row 6 0x3b27b8ab016025048
def s18_41_11 : List Triple := Classify.Keys.row 6 0x3b27b8ab012048056
def s18_41_12 : List Triple := Classify.Keys.row 6 0x2b37b8ab016038045
def s18_41_13 : List Triple := Classify.Keys.row 6 0x2b37b8ab016035048
def s18_41_14 : List Triple := Classify.Keys.row 6 0x2b37b8ab013048056
def s18_41_15 : List Triple := Classify.Keys.row 3 0x8b2ab37b
def s18_41_16 : List Triple := Classify.Keys.row 3 0x8b23b7ab
def s18_41_17 : List Triple := Classify.Keys.row 3 0x3b28b7ab
def s18_41_18 : List Triple := Classify.Keys.row 3 0x3b27b8ab
def s18_41_19 : List Triple := Classify.Keys.row 3 0x2b37b8ab
def s18_41_20 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_41_0 : List (List Triple) := [s18_41_0,s18_41_1,s18_41_2,s18_41_3]
private def maps18_41_0 : List Nat := [946151790397190566559704389255171,946151799464134213669697003716611,946151867466211566992829672849411,946151790397190566559704389255170,946151799464134213669697003716610,946151867466211566992829672849410,946151790397190566559704389255169,946151717861641389681937800757248,946151790397190566559704389255168,946151799464134213669697003716609,946151722395113213237054903943168,946151799464134213669697003716608,946151867466211566992829672849409,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_41_1 : List (List Triple) := [s18_41_4,s18_41_5,s18_41_6]
private def maps18_41_1 : List Nat := [946151790397190566559704389255170,946151799464134213669697003716610,946151867466211566992829672849410,946151790397190566559704389255169,946151799464134213669697003716609,946151867466211566992829672849409,946151717861641389681937800757248,946151790397190566559704389255168,946151722395113213237054903943168,946151799464134213669697003716608,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_41_2 : List (List Triple) := [s18_41_7,s18_41_8]
private def maps18_41_2 : List Nat := [946151722395113213237054903943169,946151867466211566992829672849409,946151799464134213669697003716609,946151717861641389681937800757248,946151790397190566559704389255168,946151722395113213237054903943168,946151799464134213669697003716608,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_41_3 : List (List Triple) := [s18_41_9,s18_41_10,s18_41_11]
private def maps18_41_3 : List Nat := [946151722395113213237054903943170,946151867466211566992829672849410,946151799464134213669697003716610,946151717861641389681937800757249,946151790397190566559704389255169,946151790397190566559704389255168,946151722395113213237054903943169,946151799464134213669697003716609,946151799464134213669697003716608,946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408]
def kids18_41_4 : List (List Triple) := [s18_41_12,s18_41_13,s18_41_14]
private def maps18_41_4 : List Nat := [946151722395113213237054903943170,946151867466211566992829672849410,946151799464134213669697003716610,946151717861641389681937800757249,946151790397190566559704389255169,946151790397190566559704389255168,946151722395113213237054903943169,946151799464134213669697003716609,946151799464134213669697003716608,946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408]
def kids18_41_5 : List (List Triple) := [s18_41_15,s18_41_16,s18_41_17,s18_41_18,s18_41_19]
private def maps18_41_5 : List Nat := [892786598731404853321359419670532,892786752869446854187126803038211,946151717861641389681937800757251,892786598731404853321359419670530,892786752869446854187126803038209,946151717861641389681937800757249,892786598731404853321359419670528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_41_0 : allSteps graph18_41.1 kids18_41_0 (starPaths graph18_41.1 s18_41_15 0xba9876543210 8) maps18_41_0 = true := by decide +kernel
  theorem branch18_41_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_41_0, Remainder graph18_41.1 B m keys) :
      Remainder graph18_41.1 s18_41_15 m keys :=
    reduce 0xba9876543210 8 maps18_41_0 pass18_41_0 h
  private theorem pass18_41_1 : allSteps graph18_41.1 kids18_41_1 (starPaths graph18_41.1 s18_41_16 0xba9876543210 8) maps18_41_1 = true := by decide +kernel
  theorem branch18_41_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_41_1, Remainder graph18_41.1 B m keys) :
      Remainder graph18_41.1 s18_41_16 m keys :=
    reduce 0xba9876543210 8 maps18_41_1 pass18_41_1 h
  private theorem pass18_41_2 : allSteps graph18_41.1 kids18_41_2 (starPaths graph18_41.1 s18_41_17 0xba9876543210 8) maps18_41_2 = true := by decide +kernel
  theorem branch18_41_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_41_2, Remainder graph18_41.1 B m keys) :
      Remainder graph18_41.1 s18_41_17 m keys :=
    reduce 0xba9876543210 8 maps18_41_2 pass18_41_2 h
  private theorem pass18_41_3 : allSteps graph18_41.1 kids18_41_3 (starPaths graph18_41.1 s18_41_18 0xba9876543210 8) maps18_41_3 = true := by decide +kernel
  theorem branch18_41_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_41_3, Remainder graph18_41.1 B m keys) :
      Remainder graph18_41.1 s18_41_18 m keys :=
    reduce 0xba9876543210 8 maps18_41_3 pass18_41_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_41_4 : allSteps graph18_41.1 kids18_41_4 (starPaths graph18_41.1 s18_41_19 0xba9876543210 8) maps18_41_4 = true := by decide +kernel
  theorem branch18_41_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_41_4, Remainder graph18_41.1 B m keys) :
      Remainder graph18_41.1 s18_41_19 m keys :=
    reduce 0xba9876543210 8 maps18_41_4 pass18_41_4 h
  private theorem pass18_41_5 : allSteps graph18_41.1 kids18_41_5 (starPaths graph18_41.1 s18_41_20 0xa9876543210b 6) maps18_41_5 = true := by decide +kernel
  theorem branch18_41_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_41_5, Remainder graph18_41.1 B m keys) :
      Remainder graph18_41.1 s18_41_20 m keys :=
    reduce 0xa9876543210b 6 maps18_41_5 pass18_41_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_41 : List Nat := [0x8ab58957a49a46737b36934827826a23517915612406804502b013,0x8ab69a57848947a37b35934626725a23817915612406804502b013,0x8ab78956a49a46737b35934827a25823616915712406804502b013,0x8ab79a58947846a37b35634926725a23816915712406804502b013,0x8ab67957856a49a38937b34627a24823515914712606804502b013,0x8ab67957a49a47838937b35626a25823415914612706804502b013,0x8ab78969a56747a37b35834925a24823615914612706804502b013,0x8ab69a57847a45938937b34626725a24817915612306803502b014,0x8ab69a57a47845938937b34626725824a17915612306803502b014,0x8ab67a59a47945838937b34627825624a16915712306803502b014,0x8ab69a57847945a38937b34627a25624816715912306803502b014,0x8ab69a57a47945838937b34627825624a16715912306803502b014,0x8ab58957a49a46737b36934827826a24517915612306803502b014,0x8ab67a58949a45737b36934827825a24617915612306803502b014,0x8ab78956a49a45737b36934827a25824616715912306803502b014,0x8ab78957a49a45637b36934826a25824716715912306803502b014,0x8ab57a56949a46745838937b27826a23417913612506803502b014,0x8ab59a56747a46945838937b27826a23417913612506803502b014,0x8ab69a58956747845a37b34927a24623817913612506803502b014,0x8ab69a58957a47845637b34926724a23817913612506803502b014,0x8ab67957a49a47845638937b26a25823415913612706803502b014,0x8ab67958956a49a47837b34627a24523815713912606803502b014,0x8ab69a57848946745a37b35927a26823417913612505603802b014,0x7ab59a57848946a38b36934728a26723517915612406804502b013,0x7ab69a58948a46738b35734927825a23617915612406804502b013,0x7ab58956a49a47838b37934628a26723516915712406804502b013,0x7ab78959a48a46738b35634926a25823716915712406804502b013,0x7ab69a58a56748938b37934627824a23515914712606804502b013,0x7ab78958a56749a38b36934726a24823515914612706804502b013,0x8ab79a56a48946737835927b25824a23616915713406804503b012,0x8ab79a56a47846938935727b25824a23616715913406804503b012,0x8ab69a57a48946737835927b25824a23617915613406804503b012,0x8ab69a58957a47845636734927b24a23817913512606803b025014,0x8ab78969a57a46745835634927b24a23815913712606803b025014,0x8ab69a58957a47946837834527b24a23616713912505603b028014,0x8ab78969a57a46845935834727b24a23616713912505603b028014,0x8ab67a59a47846938935727b25824a23617915613406804503b012,0x8ab67a59a57848945636934727b24a23817913512606803b025014,0x8ab78967a59a46945835634727b24a23815713912606803b025014,0x8ab67a59a57847946838934527b24a23616913712505603b028014,0x8ab78967a59a46845735834927b24a23616913712505603b028014,0x8ab78969a56747a35834927b25a24823615914613706804503b012,0x8ab69a57848947a36735927b25a24623817915613406804503b012,0x8ab69a57848947a37935627b25a24623816715913406804503b012,0x8ab78967a56949a35834727b25a24823615714613906804503b012,0x8ab67a58949a47836935727b25a24623817915613406804503b012,0x8ab67a58949a47837935627b25a24623816915713406804503b012,0x8ab67a58949a47837936834527b25a24616915712305603b028014,0x8ab78967a49a45836835934727b25a24616915712305603b028014,0x8ab67959a48947a37835627b26a25823415714613906804503b012,0x8ab59a57847a46938936727b26a24823517915613406804503b012,0x8ab59a57847a46938936734527b26a24817915612306803b025014,0x8ab78959a47a45636735834927b26a24816915712306803b025014,0x8ab67859a48947a37935834627b26a24516915712305603b028014,0x8ab78959a47a46836735834927b26a24516915712305603b028014,0x8ab67859a47a46945838935727b26a23417913612505603b028014,0x8ab78959a47a46945836835727b26a23416713912505603b028014,0x8ab67957a49a47838935627b26a25823415914613706804503b012,0x8ab58957a49a46737836927b26a24823517915613406804503b012,0x8ab58957a49a46737836934527b26a24817915612306803b025014,0x8ab78957a49a45636935834727b26a24816715912306803b025014,0x8ab68957a49a46745837835927b26a23417913612505603b028014,0x8ab78957a49a46745836835927b26a23416913712505603b028014,0x89a7ab57856a46937934828b26724a23515914713606804503b012,0x89a7ab56a47846937935828b25724a23616715913406804503b012,0x7ab69a58a48946737835928b25724a23617915613406804503b012,0x7ab69a57848a47938935628b26725a23415914613706804503b012,0x7ab69a58948a47937835628b26725a23415714613906804503b012,0x7ab78969a56748a35834928b25a24723615914613706804503b012,0x7ab69a57848a47938935628b25a24623716715913406804503b012,0x7ab78969a56748a35834928b25a24623715914713606804503b012,0x7ab67958a49a47838935628b26a25723415914613706804503b012,0x7ab59a57848a46938936728b26a24723517915613406804503b012,0x7ab78958a56749a36934828b26a24723515914613706804503b012,0x7ab78958a56949a36734828b26a24723515714613906804503b012,0x7ab69a58a47845938935734628b26724a17915612306803b025014,0x7ab69a58a48945737835934628b26724a17915612306803b025014,0x7ab69a58a56747845938934628b24a23717913512606803b025014,0x7ab59a57848a46938936734528b26a24717915612306803b025014,0x7ab78958a49a45636735934828b26a24716915712306803b025014,0x7ab78959a48a45636735834928b26a24716915712306803b025014,0x7ab78958a49a45636935734828b26a24716715912306803b025014,0x7ab58a57949a47845638936728b26a23416913512706803b025014,0x7ab59a57848a47945638936728b26a23416913512706803b025014,0x7ab67958a49a47845638935728b26a23415913612706803b025014,0x78b69a58a48947a3673592ab25724623817915613406804503b012,0x78b69a58a48947a3793562ab25724623816715913406804503b012,0x79a78b58a48946a3673592ab25624723816915713406804503b012,0x79a78b58a48946a3693572ab25624723816715913406804503b012,0x79a78b56a48a4693893572ab26725823415914713606804503b012,0x78b69a57a48a4793893562ab26725823415914613706804503b012,0x78b67a59a48a4693893572ab25824723617915613406804503b012,0x79a78b56a48a4693893572ab25824723616715913406804503b012,0x78b67a59a48a4793893562ab25824623716915713406804503b012,0x78b69a57a48a4793893562ab25824623716715913406804503b012,0x7ab69a57848a45938936726825a24723b17914613508b056034012,0x7ab69a58a47845938936726825724a23b17914613508b056034012,0x7ab68a58949a45737836926725a24823b17914613508b056034012,0x7ab68a59a48945737836926725824a23b17914613508b056034012,0x7ab58a57949a46838936727826a24523b16914713508b056034012,0x7ab68a57949a45838936727825a24623b16914713508b056034012,0x7ab59a57848946a37936828a26724523b16914713508b056034012,0x89a7ab57846a45937936826725a24823b16914713508b056034012,0x7ab69a58947845a37936828a25724623b16714913508b056034012,0x7ab69a58948a45737936827825a24623b16714913508b056034012,0x89a7ab57946845a37836926a25824723b16714913508b056034012,0x89a7ab57946a45837836926825a24723b16714913508b056034012,0x7ab78958a49a46736835926a25724823b16914513708b056034012,0x89a7ab57847946a36835926725a24823b16914513708b056034012,0x7ab78959a48a46936835726a25824723b16714513908b056034012,0x7ab69a58948a47936835727825a24623b16714513908b056034012,0x7ab69a57848945a36835934728a26723b17914612508b056024013,0x7ab69a58947845a36835734928a26723b17914612508b056024013,0x7ab59a57848946a37936834528a26723b16914712508b056024013,0x7ab78959a46a45836835734928a26723b16914712508b056024013,0x7ab68958a49a45736735934827826a23b17914612508b056024013,0x7ab68959a48a45736735834927826a23b17914612508b056024013,0x7ab58a57949a46838936734527826a23b16914712508b056024013,0x7ab68959a48a45737935834627826a23b16714912508b056024013,0x7ab67859a48a47938935734626a25823b16914512708b056024013,0x7ab78959a48a46736835734926a25823b16914512708b056024013,0x7ab68959a56746a45837834928a24723b17913512608b036025014,0x7ab69a58956746845a37834928a24723b17913512608b036025014,0x7ab67957856a49a46838934528a24723b15913712608b036025014,0x7ab78969a56746845a35834928a24723b15913712608b036025014,0x7ab67958956a49a46837834528a24723b15713912608b036025014,0x7ab67959a56848946a37834528a24723b15713912608b036025014,0x7ab68a59a56746945838934727824a23b17913512608b036025014,0x7ab69a58a56746845938934727824a23b17913512608b036025014,0x7ab69a58a56747946838934527824a23b15913712608b036025014,0x7ab68a67959a48945635834727824a23b15713912608b036025014,0x7ab67857956a49a45838934728a24623b16913512708b036025014,0x7ab67858956a49a45737934828a24623b16913512708b036025014,0x7ab67858a57949a45638934726a24823b16913512708b036025014,0x7ab69a67857948945a35834728a24623b15613912708b036025014,0x7ab69a67858947945a35734828a24623b15613912708b036025014,0x7ab68958a57949a46737834526a24823b15613912708b036025014,0x7ab69a58a57948946737834526824a23b15613912708b036025014,0x7ab78969a58a46745935734826824a23b15613912708b036025014,0x69a67857a48a45938937b2ab25824723617914613508b056034012,0x69a67858a47a45938937b2ab25724823617914613508b056034012,0x67a58a57949a46838937b2ab27824523616914713508b056034012,0x79a67858a46a45938937b2ab25724823616914713508b056034012,0x69a58a57947a46838937b2ab27824523616714913508b056034012,0x78a69a57946845a38937b2ab25824723616714913508b056034012,0x68a58957a49a47837b3692ab26724523817914613508b056034012,0x68a59a57848947a37b3692ab26724523817914613508b056034012,0x78968a59a47a45837b3692ab25724623816714913508b056034012,0x79a68a58947845a37b3692ab25724623816714913508b056034012,0x69a58957a48a47937b3682ab27824623516714513908b056034012,0x69a58a57948947a37b3682ab27824623516714513908b056034012,0x78968a59a47a46937b3582ab25724823616714513908b056034012,0x78a68959a47946a37b3582ab25724823616714513908b056034012,0x68967a58a49a45737b3593482ab27823617914612508b056024013,0x68967a59a48a45737b3583492ab27823617914612508b056024013,0x67a58a57949a46838937b3452ab27823616914712508b056024013,0x69a58a57947a46838937b3452ab27823616714912508b056024013,0x68a58957a49a47837b3693452ab26723817914612508b056024013,0x68a59a57848947a37b3693452ab26723817914612508b056024013,0x78968a57a49a45837b3593462ab26723816914712508b056024013,0x79a68a57848945a37b3593462ab26723816914712508b056024013,0x67a58a57949a47838937b3462ab26823516914512708b056024013,0x67a59a57848a47938937b3462ab26823516914512708b056024013,0x78968a57a49a46737b3593482ab25823616914512708b056024013,0x68967a58a49a45737b3593482ab27824617913612508b056023014,0x68967a59a48a45737b3583492ab27824617913612508b056023014,0x67a59a57848a46938937b3452ab26824717913612508b056023014,0x68a59a57847a46938937b3452ab26724817913612508b056023014,0x78a68959a46a45737b3583492ab26724817913612508b056023014,0x69a58957a48a47937b3683452ab27824616713912508b056023014,0x69a58a57948947a37b3683452ab27824616713912508b056023014,0x78969a57a48a45937b3583462ab26824716713912508b056023014,0x67a58a57949a47838937b3462ab26824516913512708b056023014,0x67a59a57848a47938937b3462ab26824516913512708b056023014,0x78967a59a48a45737b3683492ab25824616913512708b056023014,0x68967a58a49a45737b3593482ab27824617915612308b036025014,0x68967a59a48a45737b3583492ab27824617915612308b036025014,0x67a59a57848a46938937b3452ab26824717915612308b036025014,0x68a59a57847a46938937b3452ab26724817915612308b036025014,0x67a59a56848a47938937b3452ab27824616915712308b036025014,0x78967a58a49a45637b3593482ab26824716915712308b036025014,0x78967a59a48a45637b3583492ab26824716915712308b036025014,0x78968a59a47a45637b3583492ab26724816915712308b036025014,0x69a57a56848a47938937b3452ab27824616715912308b036025014,0x67a58a56949a46845738937b2ab27823417913512608b036025014,0x67a59a56848a46945738937b2ab27823417913512608b036025014,0x68a57a56949a46745838937b2ab27823417913512608b036025014,0x69a57a56848a46745938937b2ab27823417913512608b036025014,0x68a59a56747a46945838937b2ab27823417913512608b036025014,0x69a58a56747a46845938937b2ab27823417913512608b036025014,0x68967a59a57848a45637b3492ab24723817913512608b036025014,0x69a67858957a48a45637b3492ab24723817913512608b036025014,0x67a58a57949a47845638937b2ab26823416913512708b036025014,0x67a59a57848a47945638937b2ab26823416913512708b036025014]
theorem sub18_41 : reps18_41 ⊆ reps18_41 := fun _ h => h
private def u18_41_0x0 := Classify.Keys.row 7 0x08b2ab37b016025034123
private def u18_41_0x0x0 := Classify.Keys.row 8 0x08b2ab37b016025034123145
private def u18_41_0x0x1 := Classify.Keys.row 8 0x08b2ab37b016025034123147
private def u18_41_0x0x2 := Classify.Keys.row 8 0x08b2ab37b016025034123149
private def u18_41_0x1 := Classify.Keys.row 7 0x08b2ab37b016025034124
private def u18_41_0x1x0 := Classify.Keys.row 8 0x08b2ab37b016025034124135
private def u18_41_0x1x1 := Classify.Keys.row 8 0x08b2ab37b016025034124139
private def u18_41_0x2 := Classify.Keys.row 7 0x08b2ab37b016025034127
private def u18_41_0x2x0 := Classify.Keys.row 8 0x08b2ab37b016025034127135
private def u18_41_0x2x1 := Classify.Keys.row 8 0x08b2ab37b016025034127139
private def u18_41_1x0 := Classify.Keys.row 7 0x08b2ab37b016023045124
private def u18_41_1x1 := Classify.Keys.row 7 0x08b2ab37b016023045125
private def u18_41_1x2 := Classify.Keys.row 7 0x08b2ab37b016023045127
private def u18_41_2x0 := Classify.Keys.row 7 0x08b2ab37b013026045124
private def u18_41_2x1 := Classify.Keys.row 7 0x08b2ab37b013026045125
private def u18_41_2x2 := Classify.Keys.row 7 0x08b2ab37b013026045127
private def u18_41_3x0 := Classify.Keys.row 7 0x08b2ab37b012036045134
private def u18_41_3x1 := Classify.Keys.row 7 0x08b2ab37b012036045135
private def u18_41_3x2 := Classify.Keys.row 7 0x08b2ab37b012036045139
private def u18_41_4x0 := Classify.Keys.row 7 0x08b23b7ab016025034124
private def u18_41_4x1 := Classify.Keys.row 7 0x08b23b7ab016025034127
private def u18_41_5x0 := Classify.Keys.row 7 0x08b23b7ab013026045124
private def u18_41_5x1 := Classify.Keys.row 7 0x08b23b7ab013026045125
private def u18_41_5x2 := Classify.Keys.row 7 0x08b23b7ab013026045127
private def u18_41_6x0 := Classify.Keys.row 7 0x08b23b7ab012036045134
private def u18_41_6x1 := Classify.Keys.row 7 0x08b23b7ab012036045135
private def u18_41_6x2 := Classify.Keys.row 7 0x08b23b7ab012036045137
private def u18_41_6x3 := Classify.Keys.row 7 0x08b23b7ab012036045139
private def u18_41_7x0 := Classify.Keys.row 7 0x03b28b7ab01602504824a
private def u18_41_7x1 := Classify.Keys.row 7 0x03b28b7ab01602504826a
private def u18_41_8x0 := Classify.Keys.row 7 0x03b28b7ab01204805624a
private def u18_41_8x1 := Classify.Keys.row 7 0x03b28b7ab01204805625a
private def u18_41_8x2 := Classify.Keys.row 7 0x03b28b7ab01204805626a
private def u18_41_9x0 := Classify.Keys.row 7 0x03b27b8ab016028045123
private def u18_41_9x1 := Classify.Keys.row 7 0x03b27b8ab016028045124
private def u18_41_9x2 := Classify.Keys.row 7 0x03b27b8ab016028045125
private def u18_41_11x0 := Classify.Keys.row 7 0x03b27b8ab012048056238
private def u18_41_11x1 := Classify.Keys.row 7 0x03b27b8ab012048056258
private def u18_41_11x2 := Classify.Keys.row 7 0x03b27b8ab012048056268
private def u18_41_13x0 := Classify.Keys.row 7 0x02b37b8ab016035048123
private def u18_41_13x1 := Classify.Keys.row 7 0x02b37b8ab016035048134
private def u18_41_13x2 := Classify.Keys.row 7 0x02b37b8ab016035048139
private def u18_41_14x0 := Classify.Keys.row 7 0x02b37b8ab013048056124
private def u18_41_14x1 := Classify.Keys.row 7 0x02b37b8ab013048056125
private def u18_41_14x2 := Classify.Keys.row 7 0x02b37b8ab013048056126
private def u18_41_14x3 := Classify.Keys.row 7 0x02b37b8ab013048056127
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_41_0x0x0 : Remainder graph18_41.1 u18_41_0x0x0 18 reps18_41 :=
    close reps18_41 [x16,x22,x24,x25,x31,x32,x34,x43,x39,x40,x41,x49,x45,x46,x47,x54,x58,x61] [946151717861641389681937800757424, 946151717861641389681937800757423, 946151717861641389681937800757426, 892786748335975030632251291762859, 946151717861641389681937800757425, 892786680333897677309118622630039] sub18_41 (by decide +kernel)
  private theorem end18_41_0x0x1 : Remainder graph18_41.1 u18_41_0x0x1 18 reps18_41 :=
    close reps18_41 [x14,x22,x25,x31,x32,x34,x43,x38,x39,x41,x58,x46,x51,x56,x54] [946151717861641389681937800757431, 892786603264876676876476522856607, 892786603264876676876476522856611, 892786680333897677309118622630070] sub18_41 (by decide +kernel)
  private theorem end18_41_0x0x2 : Remainder graph18_41.1 u18_41_0x0x2 18 reps18_41 :=
    close reps18_41 [x14,x22,x24,x25,x35,x31,x32,x43,x38,x39,x40,x63,x48,x53,x57,x49,x54,x58] [892786680333897677309118622630035, 946151717861641389681937800757427, 946151717861641389681937800757430, 892786671266954030199126008168622, 946151717861641389681937800757428, 946151717861641389681937800757429] sub18_41 (by decide +kernel)
  private theorem end18_41_0x0 : Remainder graph18_41.1 u18_41_0x0 18 reps18_41 := by
    apply split_at [x13]
    have h : ends graph18_41.1 u18_41_0x0 [x13] = [u18_41_0x0x0,u18_41_0x0x1,u18_41_0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_0x0x0,List.forall_mem_cons.mpr ⟨end18_41_0x0x1,List.forall_mem_cons.mpr ⟨end18_41_0x0x2,(by simp)⟩⟩⟩
  private theorem end18_41_0x1x0 : Remainder graph18_41.1 u18_41_0x1x0 18 reps18_41 :=
    close reps18_41 [x16,x21,x24,x25,x32,x34,x38,x43,x39,x40,x41,x49,x45,x46,x47,x54,x58,x61] [946151717861641389681937800757436, 946151717861641389681937800757437, 946151717861641389681937800757433, 946151717861641389681937800757435, 946151717861641389681937800757432, 946151717861641389681937800757434, 946151717861641389681937800757438, 946151717861641389681937800757439, 892786748335975030632251291762857, 892786752869446854187126803038378, 892786748335975030632251291762837, 892786752869446854187126803038358] sub18_41 (by decide +kernel)
  private theorem end18_41_0x1x1 : Remainder graph18_41.1 u18_41_0x1x1 18 reps18_41 :=
    close reps18_41 [x14,x21,x24,x25,x31,x42,x43,x38,x39,x40,x63,x48,x53,x57,x49,x54,x58] [892786680333897677309118622630034, 892786680333897677309118622630046, 892786603264876676876476522856593, 892786748335975030632251291762879, 892786603264876676876476522856605, 892786671266954030199126008168638, 892786671266954030199126008168602, 892786598731404853321359419670703, 892786598731404853321359419670681, 892786671266954030199126008168624, 892786598731404853321359419670692, 892786671266954030199126008168613] sub18_41 (by decide +kernel)
  private theorem end18_41_0x1 : Remainder graph18_41.1 u18_41_0x1 18 reps18_41 := by
    apply split_at [x12]
    have h : ends graph18_41.1 u18_41_0x1 [x12] = [u18_41_0x1x0,u18_41_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_0x1x0,List.forall_mem_cons.mpr ⟨end18_41_0x1x1,(by simp)⟩⟩
  private theorem end18_41_0x2x0 : Remainder graph18_41.1 u18_41_0x2x0 18 reps18_41 :=
    close reps18_41 [x13,x21,x22,x32,x34,x46,x49,x38,x45,x47,x58,x40,x51,x56,x43,x54,x61] [892786671266954030199126008168610, 892786671266954030199126008168621, 892786598731404853321359419670689, 946151717861641389681937800757441, 892786598731404853321359419670700, 946151717861641389681937800757440, 892786752869446854187126803038364, 892786748335975030632251291762871, 892786598731404853321359419670683, 892786671266954030199126008168627, 892786598731404853321359419670669, 892786752869446854187126803038351] sub18_41 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_41_0x2x1 : Remainder graph18_41.1 u18_41_0x2x1 18 reps18_41 :=
    close reps18_41 [x13,x21,x22,x31,x57,x58,x40,x46,x51,x63,x42,x48,x53,x43,x49,x54] [892786748335975030632251291762827, 892786671266954030199126008168614, 892786752869446854187126803038348, 892786680333897677309118622630055, 892786671266954030199126008168625, 892786680333897677309118622630066, 892786603264876676876476522856634, 892786748335975030632251291762875, 892786598731404853321359419670712, 892786752869446854187126803038397, 892786671266954030199126008168633, 892786680333897677309118622630076] sub18_41 (by decide +kernel)
  private theorem end18_41_0x2 : Remainder graph18_41.1 u18_41_0x2 18 reps18_41 := by
    apply split_at [x12]
    have h : ends graph18_41.1 u18_41_0x2 [x12] = [u18_41_0x2x0,u18_41_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_0x2x0,List.forall_mem_cons.mpr ⟨end18_41_0x2x1,(by simp)⟩⟩
  theorem end18_41_0 : Remainder graph18_41.1 s18_41_0 18 reps18_41 := by
    apply split_at [x11]
    have h : ends graph18_41.1 s18_41_0 [x11] = [u18_41_0x0,u18_41_0x1,u18_41_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_0x0,List.forall_mem_cons.mpr ⟨end18_41_0x1,List.forall_mem_cons.mpr ⟨end18_41_0x2,(by simp)⟩⟩⟩
  private theorem end18_41_1x0 : Remainder graph18_41.1 u18_41_1x0 18 reps18_41 :=
    close reps18_41 [x12,x14,x16,x23,x24,x25,x30,x31,x32,x34,x43,x39,x40,x41,x49,x54,x58,x61,x45,x47,x51,x52,x56] [946151722395113213237054903943333, 946151722395113213237054903943332, 946151722395113213237054903943335, 946151722395113213237054903943336, 946151722395113213237054903943334, 892786671266954030199126008168600, 946151722395113213237054903943337, 946151722395113213237054903943338, 892786671266954030199126008168616, 946151722395113213237054903943339] sub18_41 (by decide +kernel)
  private theorem end18_41_1x1 : Remainder graph18_41.1 u18_41_1x1 18 reps18_41 :=
    close reps18_41 [x12,x13,x16,x22,x24,x25,x31,x30,x32,x34,x49,x45,x46,x47,x43,x54,x58,x61,x39,x41,x51,x52,x56] [946151717861641389681937800757413, 946151717861641389681937800757412, 946151717861641389681937800757415, 946151717861641389681937800757416, 946151717861641389681937800757414, 892786680333897677309118622630040, 946151717861641389681937800757417, 946151717861641389681937800757418, 892786680333897677309118622630056, 946151717861641389681937800757419] sub18_41 (by decide +kernel)
  private theorem end18_41_1x2 : Remainder graph18_41.1 u18_41_1x2 18 reps18_41 :=
    close reps18_41 [x13,x12,x14,x22,x23,x30,x31,x32,x34,x58,x40,x46,x51,x56,x43,x49,x54,x61] [946151722395113213237054903943341, 946151722395113213237054903943340, 946151722395113213237054903943342, 892786748335975030632251291762832, 946151717861641389681937800757422, 892786752869446854187126803038352, 946151717861641389681937800757421, 946151717861641389681937800757420] sub18_41 (by decide +kernel)
  theorem end18_41_1 : Remainder graph18_41.1 s18_41_1 18 reps18_41 := by
    apply split_at [x11]
    have h : ends graph18_41.1 s18_41_1 [x11] = [u18_41_1x0,u18_41_1x1,u18_41_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_1x0,List.forall_mem_cons.mpr ⟨end18_41_1x1,List.forall_mem_cons.mpr ⟨end18_41_1x2,(by simp)⟩⟩⟩
  private theorem end18_41_2x0 : Remainder graph18_41.1 u18_41_2x0 18 reps18_41 :=
    close reps18_41 [x21,x14,x15,x16,x23,x25,x30,x31,x32,x34,x43,x39,x40,x41,x49,x54,x58,x61,x45,x47,x51,x52,x56] [946151722395113213237054903943322, 946151722395113213237054903943321, 946151722395113213237054903943324, 892786752869446854187126803038368, 946151722395113213237054903943323, 892786748335975030632251291762836, 946151722395113213237054903943325, 946151722395113213237054903943326, 946151722395113213237054903943328, 946151722395113213237054903943327] sub18_41 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_41_2x1 : Remainder graph18_41.1 u18_41_2x1 18 reps18_41 :=
    close reps18_41 [x21,x13,x15,x16,x22,x25,x31,x30,x32,x34,x49,x45,x46,x47,x43,x54,x58,x61,x39,x41,x51,x52,x56] [946151717861641389681937800757402, 946151717861641389681937800757401, 946151717861641389681937800757404, 892786748335975030632251291762848, 946151717861641389681937800757403, 892786752869446854187126803038356, 946151717861641389681937800757405, 946151717861641389681937800757406, 946151717861641389681937800757408, 946151717861641389681937800757407] sub18_41 (by decide +kernel)
  private theorem end18_41_2x2 : Remainder graph18_41.1 u18_41_2x2 18 reps18_41 :=
    close reps18_41 [x13,x14,x21,x22,x23,x30,x31,x32,x34,x58,x40,x46,x51,x56,x43,x49,x54,x61] [946151722395113213237054903943330, 946151722395113213237054903943329, 946151722395113213237054903943331, 892786680333897677309118622630030, 946151717861641389681937800757411, 892786671266954030199126008168590, 946151717861641389681937800757410, 946151717861641389681937800757409] sub18_41 (by decide +kernel)
  theorem end18_41_2 : Remainder graph18_41.1 s18_41_2 18 reps18_41 := by
    apply split_at [x11]
    have h : ends graph18_41.1 s18_41_2 [x11] = [u18_41_2x0,u18_41_2x1,u18_41_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_2x0,List.forall_mem_cons.mpr ⟨end18_41_2x1,List.forall_mem_cons.mpr ⟨end18_41_2x2,(by simp)⟩⟩⟩
  private theorem end18_41_3x0 : Remainder graph18_41.1 u18_41_3x0 18 reps18_41 :=
    close reps18_41 [x21,x14,x15,x16,x31,x34,x22,x23,x24,x25,x43,x39,x40,x41,x49,x54,x58,x45,x46,x51,x52,x56] [946151722395113213237054903943308, 946151722395113213237054903943307, 946151722395113213237054903943311, 946151722395113213237054903943312, 946151722395113213237054903943309, 946151722395113213237054903943310, 946151722395113213237054903943313, 946151722395113213237054903943314, 946151722395113213237054903943316, 946151722395113213237054903943315] sub18_41 (by decide +kernel)
  private theorem end18_41_3x1 : Remainder graph18_41.1 u18_41_3x1 18 reps18_41 :=
    close reps18_41 [x21,x13,x15,x16,x30,x34,x23,x22,x24,x25,x49,x45,x46,x47,x43,x54,x58,x39,x40,x51,x52,x56] [946151717861641389681937800757388, 946151717861641389681937800757387, 946151717861641389681937800757391, 946151717861641389681937800757392, 946151717861641389681937800757389, 946151717861641389681937800757390, 946151717861641389681937800757393, 946151717861641389681937800757394, 946151717861641389681937800757396, 946151717861641389681937800757395] sub18_41 (by decide +kernel)
  private theorem end18_41_3x2 : Remainder graph18_41.1 u18_41_3x2 18 reps18_41 :=
    close reps18_41 [x13,x14,x21,x30,x31,x22,x23,x24,x25,x63,x42,x48,x53,x57,x43,x49,x54,x58] [946151722395113213237054903943318, 946151722395113213237054903943317, 946151722395113213237054903943319, 946151722395113213237054903943320, 946151717861641389681937800757399, 946151717861641389681937800757400, 946151717861641389681937800757398, 946151717861641389681937800757397] sub18_41 (by decide +kernel)
  theorem end18_41_3 : Remainder graph18_41.1 s18_41_3 18 reps18_41 := by
    apply split_at [x12]
    have h : ends graph18_41.1 s18_41_3 [x12] = [u18_41_3x0,u18_41_3x1,u18_41_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_3x0,List.forall_mem_cons.mpr ⟨end18_41_3x1,List.forall_mem_cons.mpr ⟨end18_41_3x2,(by simp)⟩⟩⟩
  private theorem end18_41_4x0 : Remainder graph18_41.1 u18_41_4x0 18 reps18_41 :=
    close reps18_41 [x28,x12,x14,x16,x24,x25,x31,x32,x33,x34,x43,x38,x39,x40,x41,x49,x54,x61,x45,x46,x47,x51,x52,x56] [946151717861641389681937800757375, 946151717861641389681937800757376, 946151717861641389681937800757377, 892786752869446854187126803038294, 892786752869446854187126803038293, 946151717861641389681937800757378, 946151717861641389681937800757369, 946151717861641389681937800757370, 946151717861641389681937800757371, 946151717861641389681937800757372, 946151717861641389681937800757373, 946151717861641389681937800757374] sub18_41 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_41_4x1 : Remainder graph18_41.1 u18_41_4x1 18 reps18_41 :=
    close reps18_41 [x12,x13,x28,x22,x24,x33,x31,x32,x34,x40,x46,x51,x56,x43,x49,x54,x61,x38,x39,x41,x45,x47,x52] [946151717861641389681937800757381, 892786671266954030199126008168541, 892786748335975030632251291762782, 892786748335975030632251291762778, 946151717861641389681937800757379, 946151717861641389681937800757380, 892786671266954030199126008168539, 946151717861641389681937800757384, 946151717861641389681937800757386, 946151717861641389681937800757385, 946151717861641389681937800757383, 946151717861641389681937800757382] sub18_41 (by decide +kernel)
  theorem end18_41_4 : Remainder graph18_41.1 s18_41_4 18 reps18_41 := by
    apply split_at [x11]
    have h : ends graph18_41.1 s18_41_4 [x11] = [u18_41_4x0,u18_41_4x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_4x0,List.forall_mem_cons.mpr ⟨end18_41_4x1,(by simp)⟩⟩
  private theorem end18_41_5x0 : Remainder graph18_41.1 u18_41_5x0 18 reps18_41 :=
    close reps18_41 [x28,x14,x15,x16,x23,x25,x30,x31,x32,x33,x34,x43,x39,x40,x41,x49,x54,x61,x45,x47,x51,x52,x56] [946151722395113213237054903943284, 946151722395113213237054903943283, 946151722395113213237054903943286, 892786680333897677309118622629976, 946151722395113213237054903943285, 892786680333897677309118622629975, 946151722395113213237054903943280, 946151722395113213237054903943279, 946151722395113213237054903943281, 946151722395113213237054903943282] sub18_41 (by decide +kernel)
  private theorem end18_41_5x1 : Remainder graph18_41.1 u18_41_5x1 18 reps18_41 :=
    close reps18_41 [x28,x13,x15,x16,x22,x25,x31,x30,x32,x33,x34,x49,x45,x46,x47,x43,x54,x61,x39,x41,x51,x52,x56] [946151717861641389681937800757364, 946151717861641389681937800757363, 946151717861641389681937800757366, 892786671266954030199126008168536, 946151717861641389681937800757365, 892786671266954030199126008168535, 946151717861641389681937800757360, 946151717861641389681937800757359, 946151717861641389681937800757361, 946151717861641389681937800757362] sub18_41 (by decide +kernel)
  private theorem end18_41_5x2 : Remainder graph18_41.1 u18_41_5x2 18 reps18_41 :=
    close reps18_41 [x13,x14,x28,x22,x23,x33,x30,x31,x32,x34,x40,x46,x51,x56,x43,x49,x54,x61] [892786598731404853321359419670617, 892786598731404853321359419670620, 946151722395113213237054903943287, 946151722395113213237054903943288, 946151717861641389681937800757367, 946151717861641389681937800757368, 892786603264876676876476522856537, 892786603264876676876476522856540] sub18_41 (by decide +kernel)
  theorem end18_41_5 : Remainder graph18_41.1 s18_41_5 18 reps18_41 := by
    apply split_at [x11]
    have h : ends graph18_41.1 s18_41_5 [x11] = [u18_41_5x0,u18_41_5x1,u18_41_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_5x0,List.forall_mem_cons.mpr ⟨end18_41_5x1,List.forall_mem_cons.mpr ⟨end18_41_5x2,(by simp)⟩⟩⟩
  private theorem end18_41_6x0 : Remainder graph18_41.1 u18_41_6x0 18 reps18_41 :=
    close reps18_41 [x14,x15,x16,x31,x33,x34,x22,x28,x23,x24,x25,x43,x39,x40,x41,x49,x54,x61,x45,x51,x52] [946151722395113213237054903943264, 946151722395113213237054903943263, 946151722395113213237054903943266, 946151722395113213237054903943265, 946151722395113213237054903943271, 946151722395113213237054903943272, 946151722395113213237054903943273, 946151722395113213237054903943274, 946151722395113213237054903943267, 946151722395113213237054903943268, 946151722395113213237054903943269, 946151722395113213237054903943270] sub18_41 (by decide +kernel)
  private theorem end18_41_6x1 : Remainder graph18_41.1 u18_41_6x1 18 reps18_41 :=
    close reps18_41 [x13,x15,x16,x30,x33,x34,x23,x28,x22,x24,x25,x49,x45,x46,x47,x43,x54,x61,x39,x51,x52] [946151717861641389681937800757344, 946151717861641389681937800757343, 946151717861641389681937800757346, 946151717861641389681937800757345, 946151717861641389681937800757351, 946151717861641389681937800757352, 946151717861641389681937800757353, 946151717861641389681937800757354, 946151717861641389681937800757347, 946151717861641389681937800757348, 946151717861641389681937800757349, 946151717861641389681937800757350] sub18_41 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_41_6x2 : Remainder graph18_41.1 u18_41_6x2 18 reps18_41 :=
    close reps18_41 [x13,x14,x30,x31,x25,x28,x22,x23,x24,x40,x46,x51,x56,x43,x49,x54,x61] [946151722395113213237054903943275, 946151722395113213237054903943276, 946151717861641389681937800757356, 946151717861641389681937800757355] sub18_41 (by decide +kernel)
  private theorem end18_41_6x3 : Remainder graph18_41.1 u18_41_6x3 18 reps18_41 :=
    close reps18_41 [x13,x14,x30,x31,x28,x22,x23,x24,x25,x63,x42,x48,x53,x57,x54] [946151722395113213237054903943278, 946151722395113213237054903943277, 946151717861641389681937800757357, 946151717861641389681937800757358] sub18_41 (by decide +kernel)
  theorem end18_41_6 : Remainder graph18_41.1 s18_41_6 18 reps18_41 := by
    apply split_at [x12]
    have h : ends graph18_41.1 s18_41_6 [x12] = [u18_41_6x0,u18_41_6x1,u18_41_6x2,u18_41_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_6x0,List.forall_mem_cons.mpr ⟨end18_41_6x1,List.forall_mem_cons.mpr ⟨end18_41_6x2,List.forall_mem_cons.mpr ⟨end18_41_6x3,(by simp)⟩⟩⟩⟩
  private theorem end18_41_7x0 : Remainder graph18_41.1 u18_41_7x0 18 reps18_41 :=
    close reps18_41 [x11,x21,x24,x61,x49,x54,x13,x12,x14,x16,x30,x38,x39,x40,x34,x47,x52,x56,x31,x32,x33,x45,x46,x51] [946151717861641389681937800757329, 946151717861641389681937800757327, 946151717861641389681937800757326, 946151717861641389681937800757328, 892786598731404853321359419670602, 892786598731404853321359419670601, 946151717861641389681937800757332, 946151717861641389681937800757330, 892786671266954030199126008168526, 946151717861641389681937800757331, 892786598731404853321359419670599, 892786671266954030199126008168520] sub18_41 (by decide +kernel)
  private theorem end18_41_7x1 : Remainder graph18_41.1 u18_41_7x1 18 reps18_41 :=
    close reps18_41 [x61,x11,x21,x22,x43,x12,x13,x14,x16,x52,x32,x39,x45,x51,x34,x47,x56,x30,x31,x33,x38,x40,x46] [946151717861641389681937800757323, 946151717861641389681937800757324, 946151717861641389681937800757325, 892786752869446854187126803038284, 892786752869446854187126803038283, 892786752869446854187126803038285, 892786748335975030632251291762758, 892786748335975030632251291762756, 892786748335975030632251291762755, 892786752869446854187126803038273, 892786748335975030632251291762754, 892786748335975030632251291762757] sub18_41 (by decide +kernel)
  theorem end18_41_7 : Remainder graph18_41.1 s18_41_7 18 reps18_41 := by
    apply split_at [x28]
    have h : ends graph18_41.1 s18_41_7 [x28] = [u18_41_7x0,u18_41_7x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_7x0,List.forall_mem_cons.mpr ⟨end18_41_7x1,(by simp)⟩⟩
  private theorem end18_41_8x0 : Remainder graph18_41.1 u18_41_8x0 18 reps18_41 :=
    close reps18_41 [x23,x21,x24,x61,x49,x54,x13,x12,x14,x15,x16,x30,x38,x39,x40,x34,x47,x52,x56] [946151717861641389681937800757321, 946151717861641389681937800757322, 946151717861641389681937800757320, 946151790397190566559704389255239, 946151790397190566559704389255240, 946151717861641389681937800757319, 946151790397190566559704389255241, 946151790397190566559704389255242] sub18_41 (by decide +kernel)
  private theorem end18_41_8x1 : Remainder graph18_41.1 u18_41_8x1 18 reps18_41 :=
    close reps18_41 [x61,x21,x22,x24,x43,x14,x12,x13,x15,x16,x47,x31,x38,x46,x34,x52,x56,x30,x32,x33,x40,x51] [946151790397190566559704389255233, 946151717861641389681937800757316, 946151717861641389681937800757315, 946151717861641389681937800757314, 946151717861641389681937800757318, 946151717861641389681937800757317, 946151790397190566559704389255232, 892786680333897677309118622629952, 892786680333897677309118622629951, 946151790397190566559704389255231] sub18_41 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_41_8x2 : Remainder graph18_41.1 u18_41_8x2 18 reps18_41 :=
    close reps18_41 [x61,x21,x22,x23,x43,x15,x12,x13,x14,x16,x52,x32,x39,x51,x34,x47,x56,x30,x31,x33,x40,x46] [946151717861641389681937800757313, 946151790397190566559704389255236, 946151790397190566559704389255235, 946151790397190566559704389255234, 946151790397190566559704389255238, 946151790397190566559704389255237, 946151717861641389681937800757312, 892786752869446854187126803038272, 892786752869446854187126803038271, 946151717861641389681937800757311] sub18_41 (by decide +kernel)
  theorem end18_41_8 : Remainder graph18_41.1 s18_41_8 18 reps18_41 := by
    apply split_at [x28]
    have h : ends graph18_41.1 s18_41_8 [x28] = [u18_41_8x0,u18_41_8x1,u18_41_8x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_8x0,List.forall_mem_cons.mpr ⟨end18_41_8x1,List.forall_mem_cons.mpr ⟨end18_41_8x2,(by simp)⟩⟩⟩
  private theorem end18_41_9x0 : Remainder graph18_41.1 u18_41_9x0 18 reps18_41 :=
    close reps18_41 [x13,x14,x28,x22,x23,x34,x30,x31,x32,x33,x41,x47,x52,x56,x43,x49,x54] [946151722395113213237054903943215, 946151722395113213237054903943216, 946151722395113213237054903943221, 946151722395113213237054903943222, 946151717861641389681937800757301, 946151717861641389681937800757302, 946151717861641389681937800757295, 946151717861641389681937800757296] sub18_41 (by decide +kernel)
  private theorem end18_41_9x1 : Remainder graph18_41.1 u18_41_9x1 18 reps18_41 :=
    close reps18_41 [x28,x12,x14,x16,x21,x41,x43,x30,x39,x40,x34,x47,x52,x56,x49,x54,x58,x32,x45,x51] [946151722395113213237054903943229, 946151722395113213237054903943223, 946151722395113213237054903943230, 892786603264876676876476522856473, 946151722395113213237054903943224, 892786680333897677309118622629911, 946151722395113213237054903943208, 946151722395113213237054903943207, 946151722395113213237054903943203, 946151722395113213237054903943202] sub18_41 (by decide +kernel)
  private theorem end18_41_9x2 : Remainder graph18_41.1 u18_41_9x2 18 reps18_41 :=
    close reps18_41 [x28,x12,x13,x16,x21,x47,x49,x31,x45,x46,x34,x41,x52,x56,x43,x54,x58,x32,x39,x51] [946151717861641389681937800757309, 946151717861641389681937800757303, 946151717861641389681937800757310, 892786598731404853321359419670553, 946151717861641389681937800757304, 892786671266954030199126008168471, 946151717861641389681937800757288, 946151717861641389681937800757287, 946151717861641389681937800757283, 946151717861641389681937800757282] sub18_41 (by decide +kernel)
  theorem end18_41_9 : Remainder graph18_41.1 s18_41_9 18 reps18_41 := by
    apply split_at [x11]
    have h : ends graph18_41.1 s18_41_9 [x11] = [u18_41_9x0,u18_41_9x1,u18_41_9x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_9x0,List.forall_mem_cons.mpr ⟨end18_41_9x1,List.forall_mem_cons.mpr ⟨end18_41_9x2,(by simp)⟩⟩⟩
  theorem end18_41_10 : Remainder graph18_41.1 s18_41_10 18 reps18_41 :=
    close reps18_41 [x11,x12,x13,x14,x16,x26,x28,x34,x47,x52,x56,x43,x49,x54,x58,x30,x31,x32,x33,x38,x39] [946151717861641389681937800757307, 946151717861641389681937800757299, 946151717861641389681937800757308, 892786598731404853321359419670556, 946151717861641389681937800757300, 892786671266954030199126008168474, 946151717861641389681937800757285, 946151717861641389681937800757280, 946151717861641389681937800757281, 892786752869446854187126803038235, 946151717861641389681937800757286, 892786748335975030632251291762712] sub18_41 (by decide +kernel)
  private theorem end18_41_11x0 : Remainder graph18_41.1 u18_41_11x0 18 reps18_41 :=
    close reps18_41 [x23,x28,x22,x47,x52,x12,x13,x14,x15,x16,x30,x31,x32,x33,x43,x49,x54] [946151790397190566559704389255213, 946151790397190566559704389255214, 946151790397190566559704389255210, 946151790397190566559704389255211, 946151717861641389681937800757290, 946151717861641389681937800757291, 946151717861641389681937800757293, 946151717861641389681937800757294] sub18_41 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_41_11x1 : Remainder graph18_41.1 u18_41_11x1 18 reps18_41 :=
    close reps18_41 [x28,x21,x34,x52,x56,x14,x12,x13,x15,x16,x49,x31,x38,x46,x43,x54,x58,x30,x39,x40] [946151790397190566559704389255226, 946151717861641389681937800757297, 946151790397190566559704389255218, 946151717861641389681937800757305, 946151790397190566559704389255209, 946151790397190566559704389255212, 946151717861641389681937800757279, 946151717861641389681937800757277, 946151717861641389681937800757284, 946151717861641389681937800757278] sub18_41 (by decide +kernel)
  private theorem end18_41_11x2 : Remainder graph18_41.1 u18_41_11x2 18 reps18_41 :=
    close reps18_41 [x28,x21,x34,x47,x56,x15,x12,x13,x14,x16,x54,x32,x39,x51,x43,x49,x58,x30,x38,x40] [946151717861641389681937800757306, 946151790397190566559704389255217, 946151717861641389681937800757298, 946151790397190566559704389255225, 946151717861641389681937800757289, 946151717861641389681937800757292, 946151790397190566559704389255199, 946151790397190566559704389255197, 946151790397190566559704389255204, 946151790397190566559704389255198] sub18_41 (by decide +kernel)
  theorem end18_41_11 : Remainder graph18_41.1 s18_41_11 18 reps18_41 := by
    apply split_at [x26]
    have h : ends graph18_41.1 s18_41_11 [x26] = [u18_41_11x0,u18_41_11x1,u18_41_11x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_11x0,List.forall_mem_cons.mpr ⟨end18_41_11x1,List.forall_mem_cons.mpr ⟨end18_41_11x2,(by simp)⟩⟩⟩
  theorem end18_41_12 : Remainder graph18_41.1 s18_41_12 18 reps18_41 :=
    close reps18_41 [x12,x11,x13,x14,x16,x21,x30,x31,x32,x26,x41,x47,x52,x56,x28,x43,x49,x54,x58,x24,x39,x45,x51] [892786603264876676876476522856450, 892786598731404853321359419670542, 892786603264876676876476522856462, 892786598731404853321359419670530, 946151717861641389681937800757270, 892786598731404853321359419670549, 892786752869446854187126803038218, 892786598731404853321359419670532, 946151722395113213237054903943190, 892786603264876676876476522856469, 892786748335975030632251291762698, 892786603264876676876476522856452, 892786752869446854187126803038230, 892786748335975030632251291762706, 892786748335975030632251291762710, 892786752869446854187126803038226] sub18_41 (by decide +kernel)
  private theorem end18_41_13x0 : Remainder graph18_41.1 u18_41_13x0 18 reps18_41 :=
    close reps18_41 [x34,x13,x14,x16,x30,x26,x28,x22,x23,x24,x47,x52,x56,x43,x49,x54,x58,x38,x39,x45,x51] [946151717861641389681937800757260, 946151717861641389681937800757261, 946151717861641389681937800757263, 946151717861641389681937800757262, 946151717861641389681937800757256, 946151717861641389681937800757255, 946151717861641389681937800757258, 946151717861641389681937800757259, 892786748335975030632251291762694, 946151717861641389681937800757257] sub18_41 (by decide +kernel)
  private theorem end18_41_13x1 : Remainder graph18_41.1 u18_41_13x1 18 reps18_41 :=
    close reps18_41 [x11,x14,x16,x34,x21,x32,x43,x22,x38,x39,x40,x26,x47,x52,x56,x28,x49,x54,x58] [946151717861641389681937800757266, 946151717861641389681937800757267, 946151717861641389681937800757265, 946151717861641389681937800757264, 892786752869446854187126803038219, 892786680333897677309118622629897, 946151717861641389681937800757268, 892786598731404853321359419670533] sub18_41 (by decide +kernel)
  private theorem end18_41_13x2 : Remainder graph18_41.1 u18_41_13x2 18 reps18_41 :=
    close reps18_41 [x34,x11,x13,x14,x21,x30,x60,x26,x47,x52,x63,x42,x48,x53,x28,x43,x49,x54,x23,x24,x38,x39,x45] [946151717861641389681937800757269, 892786603264876676876476522856461, 892786598731404853321359419670528, 892786598731404853321359419670540, 892786598731404853321359419670544, 892786671266954030199126008168465, 892786752869446854187126803038227, 892786748335975030632251291762689, 892786752869446854187126803038216, 892786748335975030632251291762695] sub18_41 (by decide +kernel)
  theorem end18_41_13 : Remainder graph18_41.1 s18_41_13 18 reps18_41 := by
    apply split_at [x12]
    have h : ends graph18_41.1 s18_41_13 [x12] = [u18_41_13x0,u18_41_13x1,u18_41_13x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_13x0,List.forall_mem_cons.mpr ⟨end18_41_13x1,List.forall_mem_cons.mpr ⟨end18_41_13x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_41_14x0 : Remainder graph18_41.1 u18_41_14x0 18 reps18_41 :=
    close reps18_41 [x14,x15,x21,x26,x28,x23,x24,x30,x34,x31,x32,x43,x38,x39,x40,x47,x52,x49,x54,x58] [892786748335975030632251291762691, 946151790397190566559704389255172, 946151717861641389681937800757252, 892786603264876676876476522856451] sub18_41 (by decide +kernel)
  private theorem end18_41_14x1 : Remainder graph18_41.1 u18_41_14x1 18 reps18_41 :=
    close reps18_41 [x13,x15,x16,x21,x26,x28,x22,x24,x31,x34,x30,x32,x47,x49,x38,x46,x52,x56,x43,x54,x58] [946151790397190566559704389255168, 946151790397190566559704389255169, 946151790397190566559704389255170, 946151790397190566559704389255171] sub18_41 (by decide +kernel)
  private theorem end18_41_14x2 : Remainder graph18_41.1 u18_41_14x2 18 reps18_41 :=
    close reps18_41 [x13,x14,x16,x21,x26,x28,x22,x23,x32,x34,x30,x31,x52,x54,x39,x51,x47,x56,x43,x49,x58] [946151717861641389681937800757248, 946151717861641389681937800757249, 946151717861641389681937800757250, 946151717861641389681937800757251] sub18_41 (by decide +kernel)
  private theorem end18_41_14x3 : Remainder graph18_41.1 u18_41_14x3 18 reps18_41 :=
    close reps18_41 [x14,x13,x15,x21,x26,x28,x22,x23,x34,x30,x31,x32,x56,x58,x40,x46,x43,x49,x54] [946151790397190566559704389255174, 946151790397190566559704389255173, 946151717861641389681937800757254, 946151717861641389681937800757253] sub18_41 (by decide +kernel)
  theorem end18_41_14 : Remainder graph18_41.1 s18_41_14 18 reps18_41 := by
    apply split_at [x11]
    have h : ends graph18_41.1 s18_41_14 [x11] = [u18_41_14x0,u18_41_14x1,u18_41_14x2,u18_41_14x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_41_14x0,List.forall_mem_cons.mpr ⟨end18_41_14x1,List.forall_mem_cons.mpr ⟨end18_41_14x2,List.forall_mem_cons.mpr ⟨end18_41_14x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_41_0 : Remainder graph18_41.1 s18_41_15 18 reps18_41 := by
    apply branch18_41_0
    unfold kids18_41_0
    exact List.forall_mem_cons.mpr ⟨end18_41_0,List.forall_mem_cons.mpr ⟨end18_41_1,List.forall_mem_cons.mpr ⟨end18_41_2,List.forall_mem_cons.mpr ⟨end18_41_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_41_1 : Remainder graph18_41.1 s18_41_16 18 reps18_41 := by
    apply branch18_41_1
    unfold kids18_41_1
    exact List.forall_mem_cons.mpr ⟨end18_41_4,List.forall_mem_cons.mpr ⟨end18_41_5,List.forall_mem_cons.mpr ⟨end18_41_6,(by simp)⟩⟩⟩
  private theorem joined18_41_2 : Remainder graph18_41.1 s18_41_17 18 reps18_41 := by
    apply branch18_41_2
    unfold kids18_41_2
    exact List.forall_mem_cons.mpr ⟨end18_41_7,List.forall_mem_cons.mpr ⟨end18_41_8,(by simp)⟩⟩
  private theorem joined18_41_3 : Remainder graph18_41.1 s18_41_18 18 reps18_41 := by
    apply branch18_41_3
    unfold kids18_41_3
    exact List.forall_mem_cons.mpr ⟨end18_41_9,List.forall_mem_cons.mpr ⟨end18_41_10,List.forall_mem_cons.mpr ⟨end18_41_11,(by simp)⟩⟩⟩
  private theorem joined18_41_4 : Remainder graph18_41.1 s18_41_19 18 reps18_41 := by
    apply branch18_41_4
    unfold kids18_41_4
    exact List.forall_mem_cons.mpr ⟨end18_41_12,List.forall_mem_cons.mpr ⟨end18_41_13,List.forall_mem_cons.mpr ⟨end18_41_14,(by simp)⟩⟩⟩
  private theorem joined18_41_5 : Remainder graph18_41.1 s18_41_20 18 reps18_41 := by
    apply branch18_41_5
    unfold kids18_41_5
    exact List.forall_mem_cons.mpr ⟨joined18_41_0,List.forall_mem_cons.mpr ⟨joined18_41_1,List.forall_mem_cons.mpr ⟨joined18_41_2,List.forall_mem_cons.mpr ⟨joined18_41_3,List.forall_mem_cons.mpr ⟨joined18_41_4,(by simp)⟩⟩⟩⟩⟩
end
theorem checked18_41 : Pack.Checked graph18_41.1 18 reps18_41 :=
  Orchard.Stage.finish joined18_41_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_41LLL : passes 18 (((reps18_41.take 97).take 48).take 24) = true := by decide +kernel
  private theorem good18_41LLR : passes 18 (((reps18_41.take 97).take 48).drop 24) = true := by decide +kernel
  private theorem good18_41LL : passes 18 ((reps18_41.take 97).take 48) = true := divide 24 good18_41LLL good18_41LLR
  private theorem good18_41LRL : passes 18 (((reps18_41.take 97).drop 48).take 24) = true := by decide +kernel
  private theorem good18_41LRR : passes 18 (((reps18_41.take 97).drop 48).drop 24) = true := by decide +kernel
  private theorem good18_41LR : passes 18 ((reps18_41.take 97).drop 48) = true := divide 24 good18_41LRL good18_41LRR
  private theorem good18_41L : passes 18 (reps18_41.take 97) = true := divide 48 good18_41LL good18_41LR
  private theorem good18_41RLL : passes 18 (((reps18_41.drop 97).take 48).take 24) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_41RLR : passes 18 (((reps18_41.drop 97).take 48).drop 24) = true := by decide +kernel
  private theorem good18_41RL : passes 18 ((reps18_41.drop 97).take 48) = true := divide 24 good18_41RLL good18_41RLR
  private theorem good18_41RRL : passes 18 (((reps18_41.drop 97).drop 48).take 24) = true := by decide +kernel
  private theorem good18_41RRR : passes 18 (((reps18_41.drop 97).drop 48).drop 24) = true := by decide +kernel
  private theorem good18_41RR : passes 18 ((reps18_41.drop 97).drop 48) = true := divide 24 good18_41RRL good18_41RRR
  private theorem good18_41R : passes 18 (reps18_41.drop 97) = true := divide 48 good18_41RL good18_41RR
  private theorem good18_41 : passes 18 reps18_41 = true := divide 97 good18_41L good18_41R
end
theorem valid18_41 : ∀ k ∈ reps18_41, Packing (Keys.row 18 k) := sound good18_41
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_41 : List Nat := [0x67a59a56848a46945738937b2ab27823417913512608b036025014]
def set18_41_0 : List Pair := (Classify.Pack.Term.reps18_41.drop 0).zip [.s 0x200002000100250000050001120a03000300450c09012001740000007d00000501,.s 0x50001000400040000010000680300010002080000007901000101007900000217,.s 0x300040601000100000144000400410310040100000130206c0001006d00000217,.s 0x204001000000000000c010e06000000042c0201020005200525002800000730,.s 0x12001000010002000000020900000100330104004101100801016000000035,.s 0x20003030001010102000000000048010b0023006400110c140131011000001020,.s 0x50503000700070000001200500106000324660041014406360000014d00000000,.s 0x4050200020300010202640020003100240018002d03400121100c0363003c00210b21]
def set18_41_8 : List Pair := (Classify.Pack.Term.reps18_41.drop 8).zip [.s 0x5000900080004000000000061000004000600000800610106000202110000013a,.s 0x40007050a0004002004450020024802010028060c014901080832007020080021003f,.s 0xa000c00000004000000080000000806040300040001040003002100000201,.s 0x6000a000000160004000000610404002c060c0100010001060013022100000112,.s 0x100420a00002000000601020900050044204d0c0901100534020200340000091f,.s 0x200010008000a0206000103010419020d05240230000900690db80351003820210116,.s 0xa000a0302000003010001000c00010425000804090430000300210000010f,.s 0x10300030300000600000200020800480108003c0100007005020331021000002011]
def set18_41_16 : List Pair := (Classify.Pack.Term.reps18_41.drop 16).zip [.s 0x1100000012092a01100022000006030c0300610600010804580002001100000e1c,.s 0x20009000800180010002a052100020300042110140623010102600540000d21210833,.s 0x10013908040000000000100000040302000a00010902000010003500000015,.s 0x30a000903090002001a00000e0005000c59000b004303290871050102010000013a,.s 0x20003030001000012010300000048050b0024006201010c14053301010000280c,.s 0x140010000000000006000000080000000802030900080000150800003500000001,.s 0x4001201200000000000120000040000340600010801000009050c00000c08,.s 0x101000110012000000400010a04000203000000280040111c0071006800000105]
def set18_41_24 : List Pair := (Classify.Pack.Term.reps18_41.drop 24).zip [.s 0x201000200001500000204000205090022026000200011180e046002180000002c,.s 0x110140092001450000050000100400010000010041003810320a55204500000801,.s 0x900040010001500000146100406000100000500080130040c0000007d00000224,.s 0x10200001302050000030400120922002100130001023505640a6001190000092c,.s 0x140010001300010000000401320900020000011004024505020000007d0000002c,.s 0x100110040801030000020000000120050a020a08000012003a00000406,.s 0x100120040901030000020000000108050a020a10000022003a00000406,.a 0xb0327a245791735783468062561523f34100124512450 0x4002012a 1 [0x84038604040810140000569a,0x61008000028ab]]
def set18_41_32 : List Pair := (Classify.Pack.Term.reps18_41.drop 32).zip [.s 0x309002103080802000201050a1100000c5101020a41003120480013000008480116,.s 0x2010000080008010c01040402080000020c0203c000200311030800730021035c0735,.a 0xb0327a245791347716833624560584f51200142814280 0xc004014a 5 [0x2460190a069100e0180cc20005589,0x9080340804c0000369a,0x81000c1803c200038ab],.s 0x5000303000106000000020211000000120262005211180908000200000309050d,.a 0xb0327a245991738735848062561523f34100124512450 0x4002012a 1 [0x20c0a10080000367a,0x61008100028ab],.s 0x30903080021080a000201050a2100000c5101020a41003108600023000020600116,.s 0x20021000d000c110c01000440000f00020c0300c102110611027810420021021c0602,.s 0x400030500010400040004004100310002000202490043061900280003210000d5003d]
def set18_41_40 : List Pair := (Classify.Pack.Term.reps18_41.drop 40).zip [.s 0x2800030300100400180404120300000042036811420300202404000000000d0012,.s 0x40010905130106220501001041200009120010256008600040042a0076003600300219,.s 0x300010002000203000100000001000068000a0000007a01000100007a00000203,.s 0x502050301030200030068000002140100043202480228012e0016016a00000112,.s 0x400000241000040004000402432000080002120c140802000406001144026e0030000f,.s 0x300010002000203000100000001000068000a0000007a01000100007a00000203,.s 0x502070302030200030068000002440100043202480218012e0026016a00000112,.s 0x100070306050000110015007d000002440005024902190238036a000004052900]
def set18_41_48 : List Pair := (Classify.Pack.Term.reps18_41.drop 48).zip [.s 0x2000a000200010400020500000400006801000201011e006b00000201011b,.s 0x40004000302030503014a00080002010a032a086c005201520906017600022120079a,.s 0x10020001000130a00000000000500002010020c0a0042012e0004017a00000412,.s 0x405050001030600040044030500400001011402080040005805880140202100190835,.s 0x5090306004a060c000804440000051400080040064004020303000002010a27,.s 0x503000205060048000100400000030000690040034004100002000002010831,.s 0x200120002040000010209000004000068020101000136006b000002010135,.s 0x200180000d060a01000420050905431000201318410021012901680062001109dc0414]
def set18_41_56 : List Pair := (Classify.Pack.Term.reps18_41.drop 56).zip [.a 0xb0327a2647913467163560583f3420512840142814280 0x6004014a 1 [0x2010140000259a,0x143018200028ab],.a 0xb0327a264991538713848062561435f34200124512450 0xa0040000 11 [0xe0c08c203a040440000457a,0x6810001679,0x70100018ab],.s 0x200001001000230a00000000000500001008020c00004201060004017a00000412,.s 0x4020505010300002400500714003d00010140022006400271058c02612021105d2911,.s 0x50903060062060c00080444000005440008004006400402030300000201220f,.a 0xb0327a2649917357834660513f3420512840142814280 0x4000014a 1 [0x6181420002689,0xc100018ab],.a 0xb0327a2649916357134660583f3420512840142814280 0x2004014a 1 [0xc000018ab],.s 0x1200820012000500050001081009820012014a00060300031a0100010200200587]
def set18_41_64 : List Pair := (Classify.Pack.Term.reps18_41.drop 64).zip [.s 0x4000a020400820100000902600408038410120444000a000a01060066015200200280,.s 0x3000300000010060000030000011200060060000a007009020400010800000203,.a 0xb0328a254891538806577132661435f34200124512450 0xe0060000 1 [0x10c201d810002479,0xb020264102780000369a,0xb420158100a4000037ab],.s 0x3000000030300000a001000000028000a015a0306005200180200010200000201,.a 0xb0328a254891534806353716272456f61400124512450 0x80040000 3 [0x741000169a,0x10180808040204c00004789,0x44100017ab],.s 0x1200020081020203030103000008021022006000e40000003000200060004000200082,.a 0xb0328a254891534806353617271456f62400124512450 0xa0060000 1 [0x483013100082000369a,0x131001830002789,0x2a0400c000027ab],.s 0xa00000401052303a0054802010408010a00d2307c0260014200120042006400200585]
def set18_41_72 : List Pair := (Classify.Pack.Term.reps18_41.drop 72).zip [.s 0x12000100e0080200200c1100210804010001c010100a0a0042100a0642107a00200587,.a 0xb0328a264991536806346147571324f35200124512450 0x60000129 3 [0x810200000258a,0x2400001789,0x8000017ab],.s 0x600412400004328060043024000060a0020c211201010000603140006202c1100000a,.s 0xa00010209018c000401050405000504100180143000290278002c01700021121d0932,.s 0x50009000000120404000502740000010506000009027800200212000000040005,.s 0x1002100019090609040105000100000020030200200228000500630000104d0a23,.a 0xb0328a2648917388065772436f6150312450142514250 0x2000014a 1 [0xc20001469],.s 0x400000c00440305050500440000040002090009000805280041000000100008]
def set18_41_80 : List Pair := (Classify.Pack.Term.reps18_41.drop 80).zip [.s 0xc040000520009044c040500000400000100010200002e0643000002180133,.s 0x400000c0044000c0009004400000400000903000600000c0041000000100200,.s 0x2800690900000000580811050000000500040502401021000c0622000000012003,.s 0x280048080009080148000005000000040004040001000400280040000000040a3b,.s 0x10409050004020050014200110000040028140062013103090473000000102014,.s 0x3000100020002000a0100000002060064000a0000037001000100007a00000203,.s 0x4080402210020050a006900000106000805220300001209300060114800000606,.s 0x410000200320000200000a00090000014610060006020a136000000060001c00000005]
def set18_41_88 : List Pair := (Classify.Pack.Term.reps18_41.drop 88).zip [.s 0x30006020000030100000000080006030400e811560348001201360044011211000607,.s 0x202020002000001000900020018008202ca01120206000001120142013600300007,.s 0x201000000020002000100090002000a0002029201520206000001920002017a0130001c,.s 0x30005020602010202410121000000620162010e03420128100c0026006e00000b1e,.s 0x20200020002010101090101000c03840180000400080228002a0024016c0030030d,.s 0x202030305010602000200410023000a00c0016201c60342014210040006006a00300704,.s 0x4000602000000010900620000034401020504000200220106006601020000030d,.s 0x600050000000300010010004203040000004210100000017000020002000201260594]
def set18_41_96 : List Pair := (Classify.Pack.Term.reps18_41.drop 96).zip [.s 0xa000200080080013106100023022005001418003006060102002805000070102c0300,.a 0xb0823a254991736824377264560514f51300123412340 0x20080000 2 [0x3040800002589,0xc1000168a],.a 0xb0823a245991736825377264560514f51300123412340 0x100060000 242 [0x3050044200120c05c8404f810005489,0x3c0202940000268a,0x604000c100027ab],.s 0x2000630900010009000001000001002028000000660100102800000050000e0505,.a 0xb0823a254991638827457143660524f51300123412340 0xe0020000 19 [0xb4402c8303642021810004579,0xb4300082019010184000047ab],.s 0x14050000e009110322095003020c140202101010200660002028200902000a0002009a,.s 0x5000006000a010a00080040032200000414040e101006600400000200020042013e0092,.a 0xb0823a284591437836477162560524f51300123412340 0x40040129 3 [0x30c0c100810003589,0x81000169a,0x8000017ab]]
def set18_41_104 : List Pair := (Classify.Pack.Term.reps18_41.drop 104).zip [.s 0x20200040008040a00010010014201060406010a009003140400010000a00070113e0d0b,.s 0x60006000a0000000000520020000c0062044e10100300040001060002010201280491,.a 0xb0823a254682637201477169591436f13500345634560 0xa0080000 1 [0x81408440240c01c20004458,0x24000017ab],.s 0x90001001100210203000004000004110a0000000601500032000000520102000e,.s 0x6001200800013040000480029040410140062003006060102010209000048052e010b,.s 0x600000005000300010008004200000304004210100000015404060002020001260392,.s 0x2000100030003010a001103060100006200000016005400060000027201000a07,.s 0x1200010080000510010306010404080010024300300001007100220900006800480628]
def set18_41_112 : List Pair := (Classify.Pack.Term.reps18_41.drop 112).zip [.s 0xa00010001008401110206040600000011014100300005026801700500007800160106,.s 0x6050400240905010409540304105000100340101002610228002000010061004a09bd,.a 0xb0823a284691634836456057271435f51200132413240 0x40060000 6 [0xc08100000259a,0x20808081000003789,0x8200017ab],.s 0x2020003040d060d000103040540055002110143009000010278007200a00041206e062e,.s 0x90008000100000500050000010001000000050001007200000001005a0300,.s 0x240040091400050000010020560900050000000444001809040000022905020407,.a 0xb0823a264891437827357164560534f51200132413240 0x60020249 1 [0x14101800002689,0x2030201034200037ab],.s 0x400010005000500000100007a0200010000000200007000060000007901000607]
def set18_41_120 : List Pair := (Classify.Pack.Term.reps18_41.drop 120).zip [.s 0xc050000140114000c0114115405000000000000400025000c0000020804040321,.s 0x6000800000000000a014e00470801060002421010000202110201000302310211022b,.a 0xb0823a284591734837467245660312f35100142514250 0x20080147 1 [0xc0000169a],.a 0xb0823a284991538846577132460312f34500142514250 0x40040000 1 [0xc0000156a,0x4081000002679],.s 0x110011000d010008001001000000010401000018030031007100000411025d040e,.a 0xb0823a2849913588374660312f3450715240142514250 0x40020368 1 [0x4080c0000256a,0x20c04101410003679],.s 0x6000800000001001400220346000306000a5010100012020000040003002901140000,.a 0xb0823a245991738827457345660312f35100142514250 0x20060147 1 [0xc00001469]]
def set18_41_128 : List Pair := (Classify.Pack.Term.reps18_41.drop 128).zip [.s 0x600000008000001060024050500530305061010100022020102110003021102510405,.s 0x900040004001400120005005205040a01000000030611006100000401015c0101,.s 0x2800601208110220020003020300060c400000000200200000000000012164113d,.s 0x105000008000a01220504002000040421000001210811002d0000003900550207,.s 0x505030311002006060004004000520a45001310010822022409d0000309200045010b,.s 0x9002800690900004009000c0005000c00000000621220000c0000020002002107,.s 0x300000009000a0100040004000004006100000043000c0004000000010051020b,.a 0xb0823a2845913478346771235f3601615240142514250 0xc0000000 38 [0x5a281ac40048600e040d81000c0000669a,0x2d0807e0813c000037ab]]
def set18_41_136 : List Pair := (Classify.Pack.Term.reps18_41.drop 136).zip [.s 0x5000806000905000000200042081800050a4210010001040500e0000300301000000f,.s 0x5000906050021091000140c47104a01060a2110010053002c00c50003031111011033,.s 0x41220322012008000a140100040105006800000052000900310000001912510009,.s 0x2002000020000012114220022000a0480000610601206000800200300007a11020000,.s 0x200200008000a0103122200220006040604a210621206010801200300007800160106,.s 0xa04a000410c1200000043002208020a02204800680500090210280a8000002002059d,.s 0x1810008020a0002030110020006010005a2084000220012000c1122045801240307,.s 0x2002000230a00010309020022002203860828006e01120122112c0300017a01260d0f]
def set18_41_144 : List Pair := (Classify.Pack.Term.reps18_41.drop 144).zip [.s 0x11000305000102120000220022000a1086050600620050001809080300001000100104,.s 0x100020002000300030000010000000100006800060000007a01000000007a01000407,.s 0x100020002000300030000010000000100006800060000007a01000000007a01000407,.s 0x300070502030301000000014100000062004009180054005a2132000000720002000f,.a 0xb082aa456891436823477162560524f51300123412340 0x80060000 7 [0x28201c0000237b,0x8280b10038606820004589,0x3020200000279a],.s 0x2100220882090000120080040200040008004a030219120014068000020102059f,.s 0x100020001000003000012019200220380000a00500150000a000c0300007801000c08,.s 0x2000100030100000a0182000602040180015801040150000c030000780016040c]
def set18_41_152 : List Pair := (Classify.Pack.Term.reps18_41.drop 152).zip [.a 0xb082aa465991347824357162560523f51400123412340 0x40080000 1 [0x81000137b,0x21008181020003689,0x80000178a],.s 0xa010000000000010020000000210021002084800000001000400a1100001000095,.s 0x3000300000001000000020002000200020000007900040079010000010001015000bb,.s 0x204a100610c0001010942002220020802030300680121001141780a81007901121012,.s 0xa500240a84010509040400086a0c2001810200001000204150092100114806103d,.s 0x100040004000500050000010000680000010006000000007901000000007901000407,.s 0x100040004000500050000010000680000010006000000007901000000007901000407,.s 0x3000000000000000100000004002c00000323001003040239000600000201001a0525]
def set18_41_160 : List Pair := (Classify.Pack.Term.reps18_41.drop 160).zip [.a 0xb082aa456891635823577142660534f51200132413240 0x80040000 7 [0x80806820080000337b,0x101815080f0200c00004489],.s 0x20002002300000884090604020020001201821075022408250d0605200179001a1487,.s 0x300030001000000020002000200020000007500040075050400010100015000bd,.s 0x4800001000501040006000400c410020202124100040041010c1281005801080023,.a 0xb082aa49589173582734f745056012613240142314230 0x80020000 22 [0x3020140000267a,0x4810001689],.a 0xb082aa48599173482735f745056012613240142314230 0x20040000 2 [0x800001689],.a 0xb082aa48599173882657f724060513512340142314230 0x20000000 2 [0x800001469],.a 0xb082aa47599173882457f726060513512340142314230 0xa0020000 22 [0x9430350801810003469,0x13040700000268a]]
def set18_41_168 : List Pair := (Classify.Pack.Term.reps18_41.drop 168).zip [.a 0xb082aa465991734824357264560513f51200142314230 0x40040000 2 [0xc1000137b,0x4181420002689,0xc0000178a],.s 0x200040004000600060000011000580000030400610211060000010000007908120101,.s 0x100200304030409000000010508080000092402090152063800090000007901061936,.s 0x3000000000000000200000004001c000003040239031300100204000002010514002b,.s 0x1002005620900018609240420002000000105202502611805063d0621017800942803,.s 0x30500002104820900094100000010041003840804006330350a2c0581010004040803,.s 0x900000000000000140000000110000000050100050001021400300000010100160121,.s 0xa310010000010010000000000010001000000100001048000400a00800004c0202]
def set18_41_176 : List Pair := (Classify.Pack.Term.reps18_41.drop 176).zip [.a 0xb082aa48599173482735f745036012615240142514250 0x80020000 24 [0xc1000137b,0x20805020500000367a],.a 0xb082aa48599173882657f724060315312450142514250 0x60060000 6 [0x10102c0000237b,0x242000167a],.s 0x90005028100140010002408200068000000050a100608005101080a22000008190825,.a 0xb082aa48599163882756f715060324312450142514250 0x60000000 6 [0x1010280000237b,0x10202400281000367a],.s 0x50500000000000000200000051500200000010000010421022100220000003100090407,.a 0xb082aa4859916348263560345f3120715240142514250 0x2002036a 3 [0x204080000237b],.s 0x300000000000000080000010000010000052500100109043900220000002100190307,.s 0x12001400050006030603000000007900000024006809080a3010140000040100000901]
def set18_41_184 : List Pair := (Classify.Pack.Term.reps18_41.drop 184).zip [.s 0x8100880000000a01000132002210221802040300610600000840590a21081142180e0c,.k,.s 0x80111000a080a0022052300020002030210790a210029022000030028024c0005,.a 0xb082aa48579173882756f746060312351420142514250 0x20040000 2 [0xc00001459],.a 0xb082aa47599173882745f756060312351420142514250 0x20040000 2 [0x800001469],.s 0x80119000a0800002205030002000209001068002200080008000300180a580005,.a 0xb082aa48599173482357f724036051612450142514250 0x40040000 6 [0x100000137b,0x182000167a],.s 0x28000900001200000a08500000081100000e400003120200000211000002000a04012a]
def set18_41_192 : List Pair := (Classify.Pack.Term.reps18_41.drop 192).zip [.s 0x9002800690900000000580900000000000500000500621021000c0000010000012006,.a 0xb082aa48599163882657f712060345351420142514250 0x6002014a 6 [0xc20200000237b,0xc20101000267a]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_41_0 : good 18 openCases18_41 set18_41_0 = true := by decide +kernel
  private theorem pass18_41_8 : good 18 openCases18_41 set18_41_8 = true := by decide +kernel
  private theorem pass18_41_16 : good 18 openCases18_41 set18_41_16 = true := by decide +kernel
  private theorem pass18_41_24 : good 18 openCases18_41 set18_41_24 = true := by decide +kernel
  private theorem pass18_41_32 : good 18 openCases18_41 set18_41_32 = true := by decide +kernel
  private theorem pass18_41_40 : good 18 openCases18_41 set18_41_40 = true := by decide +kernel
  private theorem pass18_41_48 : good 18 openCases18_41 set18_41_48 = true := by decide +kernel
  private theorem pass18_41_56 : good 18 openCases18_41 set18_41_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_41_64 : good 18 openCases18_41 set18_41_64 = true := by decide +kernel
  private theorem pass18_41_72 : good 18 openCases18_41 set18_41_72 = true := by decide +kernel
  private theorem pass18_41_80 : good 18 openCases18_41 set18_41_80 = true := by decide +kernel
  private theorem pass18_41_88 : good 18 openCases18_41 set18_41_88 = true := by decide +kernel
  private theorem pass18_41_96 : good 18 openCases18_41 set18_41_96 = true := by decide +kernel
  private theorem pass18_41_104 : good 18 openCases18_41 set18_41_104 = true := by decide +kernel
  private theorem pass18_41_112 : good 18 openCases18_41 set18_41_112 = true := by decide +kernel
  private theorem pass18_41_120 : good 18 openCases18_41 set18_41_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_41_128 : good 18 openCases18_41 set18_41_128 = true := by decide +kernel
  private theorem pass18_41_136 : good 18 openCases18_41 set18_41_136 = true := by decide +kernel
  private theorem pass18_41_144 : good 18 openCases18_41 set18_41_144 = true := by decide +kernel
  private theorem pass18_41_152 : good 18 openCases18_41 set18_41_152 = true := by decide +kernel
  private theorem pass18_41_160 : good 18 openCases18_41 set18_41_160 = true := by decide +kernel
  private theorem pass18_41_168 : good 18 openCases18_41 set18_41_168 = true := by decide +kernel
  private theorem pass18_41_176 : good 18 openCases18_41 set18_41_176 = true := by decide +kernel
  private theorem pass18_41_184 : good 18 openCases18_41 set18_41_184 = true := by decide +kernel
  private theorem pass18_41_192 : good 18 openCases18_41 set18_41_192 = true := by decide +kernel
end
def table18_41 := set18_41_0 ++ set18_41_8 ++ set18_41_16 ++ set18_41_24 ++ set18_41_32 ++ set18_41_40 ++ set18_41_48 ++ set18_41_56 ++ set18_41_64 ++ set18_41_72 ++ set18_41_80 ++ set18_41_88 ++ set18_41_96 ++ set18_41_104 ++ set18_41_112 ++ set18_41_120 ++ set18_41_128 ++ set18_41_136 ++ set18_41_144 ++ set18_41_152 ++ set18_41_160 ++ set18_41_168 ++ set18_41_176 ++ set18_41_184 ++ set18_41_192
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_41 : Eliminate 18 Classify.Pack.Term.reps18_41 openCases18_41 := by
  exact Audit.Short.finish table18_41 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_41_0 pass18_41_8) pass18_41_16) pass18_41_24) pass18_41_32) pass18_41_40) pass18_41_48) pass18_41_56) pass18_41_64) pass18_41_72) pass18_41_80) pass18_41_88) pass18_41_96) pass18_41_104) pass18_41_112) pass18_41_120) pass18_41_128) pass18_41_136) pass18_41_144) pass18_41_152) pass18_41_160) pass18_41_168) pass18_41_176) pass18_41_184) pass18_41_192) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_41 : List Nat := [0x67a59a56848a46945738937b2ab27823417913512608b036025014]
theorem final18_41 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_41 retained18_41 :=
  finish18 _ _ _ screened18_41 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_42 : Certificate := ([(0,7),(0,9),(0,10),(1,8),(1,10),(1,11),(2,9),(3,11),(4,11),(5,11),(6,11),(9,10)],[1,8,10,11,0,2,7,9,3,4,5,6],1555092,48)
end Orchard.Orbit
namespace Orchard.Stage
def s18_42_0 : List Triple := Classify.Keys.row 6 0x8b2ab79b016025034
def s18_42_1 : List Triple := Classify.Keys.row 6 0x8b2ab79b012036045
def s18_42_2 : List Triple := Classify.Keys.row 6 0x2b79b8ab27a36a45a
def s18_42_3 : List Triple := Classify.Keys.row 6 0x2b79b8ab26a37a45a
def s18_42_4 : List Triple := Classify.Keys.row 3 0x8b2ab79b
def s18_42_5 : List Triple := Classify.Keys.row 3 0x2b79b8ab
def s18_42_6 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_42_0 : List (List Triple) := [s18_42_0,s18_42_1]
private def maps18_42_0 : List Nat := [946151790397190566559704389255169,946151799464134213669697003716609,946151635409122598777639439433729,946151707944671775655390928437248,946151717011615422765126851493888,946151789547164599642893439991808,946151708228013764627827339296768,946151717861641389681937800757248,946151790397190566559704389255168,946151721828429235292680365539328,946151722395113213237054903943168,946151799464134213669697003716608,946151866899527589048455134445568,946151867466211566992829672849408,946151871716341401575525464670208]
def kids18_42_1 : List (List Triple) := [s18_42_2,s18_42_3]
private def maps18_42_1 : List Nat := [946151639942594422332514950709249,946151785013692776088033028210689,946151789547164599642893439991809,946151640509278400277146180517889,946151785580376754032664258019329,946151790397190566559704389255169,946151645042750223832263283703809,946151799180792224697517284261889,946151799464134213669697003716609,946151862649397754465789541613569,946151871716341401575525464670209,943293231864357108845560891588609,946151790397190566559704389255168,946151799464134213669697003716608,943293231864357108845560891588608]
def kids18_42_2 : List (List Triple) := [s18_42_4,s18_42_5]
private def maps18_42_2 : List Nat := [943293231864357108845560891588609,943293468454917900615626636279808,946151635409122598777639439433728]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_42_0 : allSteps graph18_42.1 kids18_42_0 (starPaths graph18_42.1 s18_42_4 0xba9876543210 8) maps18_42_0 = true := by decide +kernel
  theorem branch18_42_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_42_0, Remainder graph18_42.1 B m keys) :
      Remainder graph18_42.1 s18_42_4 m keys :=
    reduce 0xba9876543210 8 maps18_42_0 pass18_42_0 h
  private theorem pass18_42_1 : allSteps graph18_42.1 kids18_42_1 (starPaths graph18_42.1 s18_42_5 0xb9876543210a 8) maps18_42_1 = true := by decide +kernel
  theorem branch18_42_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_42_1, Remainder graph18_42.1 B m keys) :
      Remainder graph18_42.1 s18_42_5 m keys :=
    reduce 0xb9876543210a 8 maps18_42_1 pass18_42_1 h
  private theorem pass18_42_2 : allSteps graph18_42.1 kids18_42_2 (starPaths graph18_42.1 s18_42_6 0xa9876543210b 6) maps18_42_2 = true := by decide +kernel
  theorem branch18_42_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_42_2, Remainder graph18_42.1 B m keys) :
      Remainder graph18_42.1 s18_42_6 m keys :=
    reduce 0xa9876543210b 6 maps18_42_2 pass18_42_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_42 : List Nat := [0x8ab79b57848946a36935a34727a25623816715912406804502b013,0x8ab79b57a48946a36935834727825623a16715912406804502b013,0x8ab79b56748946a37836935a27a25823415914712606804502b013,0x8ab79b56748946a37a36935827825a23415914712606804502b013,0x8ab79b56748947a37836935a26a25823415914612706804502b013,0x8ab79b67a57848936935a34725624a23815914612706804502b013,0x8ab79b58947846a36735a34927a25623816915712406804502b013,0x8ab79b58947846a37a35634926725a23816915712406804502b013,0x8ab79b56a48946737835934a27a25823616915712406804502b013,0x8ab79b56a48947a37835934626725823a16915712406804502b013,0x79b68957a46a45838a3593472ab27823616714912508b056024013,0x79b68958a46a45737a3593482ab27823616714912508b056024013,0x79b58957a47846a38a3693452ab26823716714912508b056024013,0x79b78a58946a45736935a3482ab26823716714912508b056024013,0x79b67a58946845a38a3573492ab27823616914712508b056024013,0x79b78a58946845a36a3573492ab26723816914712508b056024013,0x79b58957a47846a38a3673492ab26823516914512708b056024013,0x79b58957a48a46737836a3492ab26823516914512708b056024013,0x79b67a57848945a38a3593462ab26823716914712508b056024013,0x79b68a57848945a37a3593462ab26723816914712508b056024013,0x79b67857a48946a38a3593472ab25823616914512708b056024013,0x79b68a57a48946737835934a2ab25823616914512708b056024013,0x79b67858a46a45938937a2ab25724823616914713508b056034012,0x79b67857a48a45938936a2ab25824623716914713508b056034012,0x79b67a58a46845938935734a2ab27823616914712508b056024013,0x79b67a57848a45938935a3462ab26823716914712508b056024013]
theorem sub18_42 : reps18_42 ⊆ reps18_42 := fun _ h => h
private def u18_42_0x0 := Classify.Keys.row 7 0x08b2ab79b016025034123
private def u18_42_0x1 := Classify.Keys.row 7 0x08b2ab79b016025034124
private def u18_42_0x2 := Classify.Keys.row 7 0x08b2ab79b016025034127
private def u18_42_1x0 := Classify.Keys.row 7 0x08b2ab79b012036045139
private def u18_42_1x1 := Classify.Keys.row 7 0x08b2ab79b012036045149
private def u18_42_1x2 := Classify.Keys.row 7 0x08b2ab79b012036045159
private def u18_42_1x3 := Classify.Keys.row 7 0x08b2ab79b012036045169
private def u18_42_2x0 := Classify.Keys.row 7 0x02b79b8ab27a36a45a013
private def u18_42_2x1 := Classify.Keys.row 7 0x02b79b8ab27a36a45a014
private def u18_42_2x2 := Classify.Keys.row 7 0x02b79b8ab27a36a45a015
private def u18_42_2x3 := Classify.Keys.row 7 0x02b79b8ab27a36a45a016
private def u18_42_3x0 := Classify.Keys.row 7 0x02b79b8ab26a37a45a013
private def u18_42_3x1 := Classify.Keys.row 7 0x02b79b8ab26a37a45a014
private def u18_42_3x2 := Classify.Keys.row 7 0x02b79b8ab26a37a45a015
private def u18_42_3x3 := Classify.Keys.row 7 0x02b79b8ab26a37a45a016
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_42_0x0 : Remainder graph18_42.1 u18_42_0x0 18 reps18_42 :=
    close reps18_42 [x18,x13,x14,x22,x24,x25,x35,x36,x31,x32,x33,x42,x48,x53,x43,x49,x54,x58,x38,x45,x46] [946151635692464587750075850293272, 946151635692464587750075850293262, 946151635692464587750075850293267, 946151635692464587750075850293263, 946151635692464587750075850293273, 946151635692464587750075850293266, 946151635692464587750075850293258, 946151635692464587750075850293259, 946151635692464587750075850293261, 946151635692464587750075850293260] sub18_42 (by decide +kernel)
  private theorem end18_42_0x1 : Remainder graph18_42.1 u18_42_0x1 18 reps18_42 :=
    close reps18_42 [x18,x12,x14,x21,x24,x25,x42,x43,x38,x39,x40,x35,x48,x53,x36,x49,x54,x58,x31,x45,x46] [946151635409122598777639439433752, 946151635409122598777639439433742, 946151635409122598777639439433747, 946151635409122598777639439433743, 946151635409122598777639439433753, 946151635409122598777639439433746, 946151635409122598777639439433738, 946151635409122598777639439433739, 946151635409122598777639439433741, 946151635409122598777639439433740] sub18_42 (by decide +kernel)
  private theorem end18_42_0x2 : Remainder graph18_42.1 u18_42_0x2 18 reps18_42 :=
    close reps18_42 [x12,x18,x13,x21,x22,x58,x33,x40,x46,x51,x35,x42,x48,x36,x43,x49,x54] [946151635692464587750075850293265, 946151635692464587750075850293264, 946151635692464587750075850293269, 946151635692464587750075850293268, 946151635409122598777639439433749, 946151635409122598777639439433748, 946151635409122598777639439433745, 946151635409122598777639439433744] sub18_42 (by decide +kernel)
  theorem end18_42_0 : Remainder graph18_42.1 s18_42_0 18 reps18_42 := by
    apply split_at [x11]
    have h : ends graph18_42.1 s18_42_0 [x11] = [u18_42_0x0,u18_42_0x1,u18_42_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_42_0x0,List.forall_mem_cons.mpr ⟨end18_42_0x1,List.forall_mem_cons.mpr ⟨end18_42_0x2,(by simp)⟩⟩⟩
  private theorem end18_42_1x0 : Remainder graph18_42.1 u18_42_1x0 18 reps18_42 :=
    close reps18_42 [x13,x14,x42,x48,x21,x22,x23,x24,x36,x30,x31,x33,x43,x49,x54] [946151789547164599642893439991830, 946151789547164599642893439991831, 946151785013692776088033028210711, 946151785013692776088033028210710] sub18_42 (by decide +kernel)
  private theorem end18_42_1x1 : Remainder graph18_42.1 u18_42_1x1 18 reps18_42 :=
    close reps18_42 [x12,x14,x15,x35,x48,x53,x22,x21,x23,x24,x43,x30,x39,x40,x36,x49,x54] [946151717861641389681937800757270, 946151717861641389681937800757271, 946151640509278400277146180517911, 946151640509278400277146180517910] sub18_42 (by decide +kernel)
  private theorem end18_42_1x2 : Remainder graph18_42.1 u18_42_1x2 18 reps18_42 :=
    close reps18_42 [x12,x13,x15,x35,x42,x53,x23,x21,x22,x24,x49,x31,x45,x46,x36,x43,x54] [946151722395113213237054903943190, 946151722395113213237054903943191, 946151645042750223832263283703831, 946151645042750223832263283703830] sub18_42 (by decide +kernel)
  private theorem end18_42_1x3 : Remainder graph18_42.1 u18_42_1x3 18 reps18_42 :=
    close reps18_42 [x13,x12,x14,x35,x42,x48,x24,x21,x22,x23,x54,x39,x45,x51,x36,x43,x49] [946151866899527589048455134445590, 946151866899527589048455134445591, 946151862366055765493594722664471, 946151862366055765493594722664470] sub18_42 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_42_1 : Remainder graph18_42.1 s18_42_1 18 reps18_42 := by
    apply split_at [x18]
    have h : ends graph18_42.1 s18_42_1 [x18] = [u18_42_1x0,u18_42_1x1,u18_42_1x2,u18_42_1x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_42_1x0,List.forall_mem_cons.mpr ⟨end18_42_1x1,List.forall_mem_cons.mpr ⟨end18_42_1x2,List.forall_mem_cons.mpr ⟨end18_42_1x3,(by simp)⟩⟩⟩⟩
  private theorem end18_42_2x0 : Remainder graph18_42.1 u18_42_2x0 18 reps18_42 :=
    close reps18_42 [x3,x4,x11,x16,x18,x21,x22,x23,x24,x33,x35,x40,x46,x51,x42,x48,x53] [946151799464134213669697003716608, 946151799464134213669697003716614, 946151799464134213669697003716610, 943293313466849932833048303648774, 946151722395113213237054903943176, 943293386002399109710814892146696, 946151790397190566559704389255170, 943293304399906285723312380592134, 946151790397190566559704389255168, 946151790397190566559704389255174, 943293381468927286155954480365576, 946151717861641389681937800757256] sub18_42 (by decide +kernel)
  private theorem end18_42_2x1 : Remainder graph18_42.1 u18_42_2x1 18 reps18_42 :=
    close reps18_42 [x2,x4,x5,x11,x16,x18,x22,x21,x23,x24,x40,x42,x33,x46,x51,x35,x48,x53] [946151871716341401575525464670214, 946151871716341401575525464670208, 946151866899527589048455134445576, 943293314316875899749859252912136, 946151871716341401575525464670210, 943293386852425076627625841410054, 943293232147699097817997302448134, 946151717011615422765126851493890, 943293236964512910345067632672776, 946151789547164599642893439991816, 946151717011615422765126851493888, 946151717011615422765126851493894] sub18_42 (by decide +kernel)
  private theorem end18_42_2x2 : Remainder graph18_42.1 u18_42_2x2 18 reps18_42 :=
    close reps18_42 [x2,x3,x5,x11,x16,x18,x23,x21,x22,x24,x46,x48,x33,x40,x51,x35,x42,x53] [946151862649397754465789541613574, 946151862649397754465789541613568, 946151862366055765493594722664456, 943293318850347723304976356098056, 946151862649397754465789541613570, 943293395919368723737618455871494, 943293241214642744927989916909574, 946151707944671775655390928437250, 943293241497984733900184735858696, 946151785013692776088033028210696, 946151707944671775655390928437248, 946151707944671775655390928437254] sub18_42 (by decide +kernel)
  private theorem end18_42_2x3 : Remainder graph18_42.1 u18_42_2x3 18 reps18_42 :=
    close reps18_42 [x3,x2,x4,x11,x16,x18,x24,x21,x22,x23,x51,x53,x33,x40,x46,x35,x42,x48] [946151645042750223832263283703816, 943293463354762099116376586600456, 946151644759408234860068464754694, 946151644759408234860068464754688, 943293468171575911643446916825094, 946151644759408234860068464754690, 943293458821290275561516174819336, 946151640509278400277146180517896, 943293459104632264533710993768454, 946151635692464587750075850293250, 946151635692464587750075850293254, 946151635692464587750075850293248] sub18_42 (by decide +kernel)
  theorem end18_42_2 : Remainder graph18_42.1 s18_42_2 18 reps18_42 := by
    apply split_at [x0]
    have h : ends graph18_42.1 s18_42_2 [x0] = [u18_42_2x0,u18_42_2x1,u18_42_2x2,u18_42_2x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_42_2x0,List.forall_mem_cons.mpr ⟨end18_42_2x1,List.forall_mem_cons.mpr ⟨end18_42_2x2,List.forall_mem_cons.mpr ⟨end18_42_2x3,(by simp)⟩⟩⟩⟩
  private theorem end18_42_3x0 : Remainder graph18_42.1 u18_42_3x0 18 reps18_42 :=
    close reps18_42 [x3,x4,x11,x16,x18,x13,x14,x21,x25,x22,x23,x35,x30,x31,x32,x40,x46,x42,x48,x53] [946151799464134213669697003716615, 946151799464134213669697003716611, 946151790397190566559704389255171, 946151790397190566559704389255175] sub18_42 (by decide +kernel)
  private theorem end18_42_3x1 : Remainder graph18_42.1 u18_42_3x1 18 reps18_42 :=
    close reps18_42 [x2,x4,x5,x11,x16,x18,x12,x14,x22,x25,x21,x23,x40,x42,x30,x39,x46,x51,x35,x48,x53] [943293314316875899749859252912137, 946151871716341401575525464670212, 943293232147699097817997302448135, 946151717011615422765126851493893] sub18_42 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_42_3x2 : Remainder graph18_42.1 u18_42_3x2 18 reps18_42 :=
    close reps18_42 [x2,x3,x5,x11,x16,x18,x12,x13,x23,x25,x21,x22,x46,x48,x31,x45,x40,x51,x35,x42,x53] [943293318850347723304976356098057, 946151862649397754465789541613572, 943293241214642744927989916909575, 946151707944671775655390928437253] sub18_42 (by decide +kernel)
  private theorem end18_42_3x3 : Remainder graph18_42.1 u18_42_3x3 18 reps18_42 :=
    close reps18_42 [x3,x2,x4,x11,x16,x18,x12,x13,x25,x21,x22,x23,x51,x53,x32,x39,x35,x42,x48] [946151645042750223832263283703817, 946151644759408234860068464754689, 946151640509278400277146180517897, 946151635692464587750075850293249] sub18_42 (by decide +kernel)
  theorem end18_42_3 : Remainder graph18_42.1 s18_42_3 18 reps18_42 := by
    apply split_at [x0]
    have h : ends graph18_42.1 s18_42_3 [x0] = [u18_42_3x0,u18_42_3x1,u18_42_3x2,u18_42_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_42_3x0,List.forall_mem_cons.mpr ⟨end18_42_3x1,List.forall_mem_cons.mpr ⟨end18_42_3x2,List.forall_mem_cons.mpr ⟨end18_42_3x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_42_0 : Remainder graph18_42.1 s18_42_4 18 reps18_42 := by
    apply branch18_42_0
    unfold kids18_42_0
    exact List.forall_mem_cons.mpr ⟨end18_42_0,List.forall_mem_cons.mpr ⟨end18_42_1,(by simp)⟩⟩
  private theorem joined18_42_1 : Remainder graph18_42.1 s18_42_5 18 reps18_42 := by
    apply branch18_42_1
    unfold kids18_42_1
    exact List.forall_mem_cons.mpr ⟨end18_42_2,List.forall_mem_cons.mpr ⟨end18_42_3,(by simp)⟩⟩
  private theorem joined18_42_2 : Remainder graph18_42.1 s18_42_6 18 reps18_42 := by
    apply branch18_42_2
    unfold kids18_42_2
    exact List.forall_mem_cons.mpr ⟨joined18_42_0,List.forall_mem_cons.mpr ⟨joined18_42_1,(by simp)⟩⟩
end
theorem checked18_42 : Pack.Checked graph18_42.1 18 reps18_42 :=
  Orchard.Stage.finish joined18_42_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_42 : passes 18 reps18_42 = true := by decide +kernel
theorem valid18_42 : ∀ k ∈ reps18_42, Packing (Keys.row 18 k) := sound good18_42
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_42 : List Nat := []
def set18_42_0 : List Pair := (Classify.Pack.Term.reps18_42.drop 0).zip [.a 0xb0279915368062301345562a3f3470a27461246724671 0x80000135 4 [0x718020a01040121818080a8200800007578,0x6080882028000038ab],.s 0x10000005080002000a000a031900000300020801000504002100000236,.a 0xb02799153680625013455a367f3420a27461264726471 0x40000135 4 [0x3180c20082018203140c181400007378,0x2080c0810000038ab],.s 0x20010000000000508020a000a000004090201010005200600003c00000623,.s 0x100010300000100010200000000010300360020012500180030011500000c28,.s 0x20004000c000001020201000002040200020105020001003c00000218,.s 0x101040004010e0114010003000203020000090058012a001002750000071a,.s 0x20400000001000a010c010e0303020304240201000901640020006500000732]
def set18_42_8 : List Pair := (Classify.Pack.Term.reps18_42.drop 8).zip [.s 0x300010005000801000012030a0201020400090340003c000100300000001e,.s 0x2000000000c0304003a0309022900000208030911020321021000000427,.a 0xb082aa384691435827457163460523f51200132413240 0xa000013b 13 [0x21c02c50231000c3006180a820100405400008689,0x840060c014200b040180000579b],.a 0xb082aa374691435827347164560523f51200132413240 0x8000013b 3 [0x8020440000258a,0x12180c08030202c00004689],.s 0x4002009000200088201040824021001820209011500080004038102790506042b,.s 0x50000000d000800000006000000030208050400010032000006000008002e,.s 0x2000500000400000a010000040000000300490001000000380000004900020223,.s 0x9000800000000000e050000000302000100050208013000000600001e0008]
def set18_42_16 : List Pair := (Classify.Pack.Term.reps18_42.drop 16).zip [.s 0x900010500009100240496054411080201020208000201003101ee0681003000080123,.a 0xb082aa3648916348263771246f6051514230132413240 0x2000013a 3 [0xc1000157a,0x8203040800003589],.s 0x60000000c0024048204000062021000820809020000010000038100200100040f,.s 0x2000d000c0405030c0400002e00000243060902000440011c00000278000a0c00,.s 0x2000200110224048400020000020801820270050400100c000381005905040026,.s 0x500020502000501000086001400120009018000500005021105ec0300005901060108,.s 0x200010200000900030003000001000000007a05060000005e0000045a01060606,.s 0x50009000800220511000100000000012608000322040a004e00000100115c0506]
def set18_42_24 : List Pair := (Classify.Pack.Term.reps18_42.drop 24).zip [.s 0x220088008d01090000030200120c06180003a1026011200818415409000411000e1034,.s 0x6000004800400000c002400600410008008090200000100000581002140520408]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_42_0 : good 18 openCases18_42 set18_42_0 = true := by decide +kernel
  private theorem pass18_42_8 : good 18 openCases18_42 set18_42_8 = true := by decide +kernel
  private theorem pass18_42_16 : good 18 openCases18_42 set18_42_16 = true := by decide +kernel
  private theorem pass18_42_24 : good 18 openCases18_42 set18_42_24 = true := by decide +kernel
end
def table18_42 := set18_42_0 ++ set18_42_8 ++ set18_42_16 ++ set18_42_24
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_42 : Eliminate 18 Classify.Pack.Term.reps18_42 openCases18_42 := by
  exact Audit.Short.finish table18_42 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_42_0 pass18_42_8) pass18_42_16) pass18_42_24) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_42 : List Nat := []
theorem final18_42 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_42 retained18_42 :=
  finish18 _ _ _ screened18_42 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_43 : Certificate := ([(0,7),(0,9),(0,10),(1,8),(2,9),(2,10),(2,11),(3,10),(4,11),(5,11),(6,11),(9,11)],[11,0,2,3,7,9,10,1,8,4,5,6],2153916,24)
end Orchard.Orbit
namespace Orchard.Stage
def s18_43_0 : List Triple := Classify.Keys.row 6 0x8b1ab37b016025034
def s18_43_1 : List Triple := Classify.Keys.row 6 0x8b1ab37b016023045
def s18_43_2 : List Triple := Classify.Keys.row 6 0x8b1ab37b013026045
def s18_43_3 : List Triple := Classify.Keys.row 6 0x8b1ab37b012036045
def s18_43_4 : List Triple := Classify.Keys.row 6 0x8b13b7ab016025034
def s18_43_5 : List Triple := Classify.Keys.row 6 0x8b13b7ab016023045
def s18_43_6 : List Triple := Classify.Keys.row 6 0x8b13b7ab012036045
def s18_43_7 : List Triple := Classify.Keys.row 3 0x8b1ab37b
def s18_43_8 : List Triple := Classify.Keys.row 3 0x8b13b7ab
def s18_43_9 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_43_0 : List (List Triple) := [s18_43_0,s18_43_1,s18_43_2,s18_43_3]
private def maps18_43_0 : List Nat := [946151790397190566559704389255171,946151799464134213669697003716611,946151867466211566992829672849411,946151790397190566559704389255170,946151799464134213669697003716610,946151867466211566992829672849410,946151790397190566559704389255169,946151717861641389681937800757248,946151790397190566559704389255168,946151799464134213669697003716609,946151722395113213237054903943168,946151799464134213669697003716608,946151867466211566992829672849409,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_43_1 : List (List Triple) := [s18_43_4,s18_43_5,s18_43_6]
private def maps18_43_1 : List Nat := [946151790397190566559704389255170,946151799464134213669697003716610,946151867466211566992829672849410,946151790397190566559704389255169,946151717861641389681937800757248,946151790397190566559704389255168,946151799464134213669697003716609,946151722395113213237054903943168,946151799464134213669697003716608,946151867466211566992829672849409,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_43_2 : List (List Triple) := [s18_43_7,s18_43_8]
private def maps18_43_2 : List Nat := [946013222715799936298399142248448,946013222715799936298399142248449,893222507763865605402362374422529,893083858479982151153056332546049,946151717861641389681937800757249,893083704341940150287288949178368]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_43_0 : allSteps graph18_43.1 kids18_43_0 (starPaths graph18_43.1 s18_43_7 0xba9876543210 8) maps18_43_0 = true := by decide +kernel
  theorem branch18_43_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_43_0, Remainder graph18_43.1 B m keys) :
      Remainder graph18_43.1 s18_43_7 m keys :=
    reduce 0xba9876543210 8 maps18_43_0 pass18_43_0 h
  private theorem pass18_43_1 : allSteps graph18_43.1 kids18_43_1 (starPaths graph18_43.1 s18_43_8 0xba9876543210 8) maps18_43_1 = true := by decide +kernel
  theorem branch18_43_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_43_1, Remainder graph18_43.1 B m keys) :
      Remainder graph18_43.1 s18_43_8 m keys :=
    reduce 0xba9876543210 8 maps18_43_1 pass18_43_1 h
  private theorem pass18_43_2 : allSteps graph18_43.1 kids18_43_2 (starPaths graph18_43.1 s18_43_9 0xa9876543210b 6) maps18_43_2 = true := by decide +kernel
  theorem branch18_43_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_43_2, Remainder graph18_43.1 B m keys) :
      Remainder graph18_43.1 s18_43_9 m keys :=
    reduce 0xa9876543210b 6 maps18_43_2 pass18_43_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_43 : List Nat := [0x8ab67957a49a47838935625824623717b16a15913406804503b012,0x8ab78957a49a46736935825624823717b16a15913406804503b012,0x8ab79a56748946a37835925824723617b16915a13406804503b012,0x8ab79a57848946a36735925624723817b16915a13406804503b012,0x8ab67a57949a47838935625824623717b16915a13406804503b012,0x8ab67a58949a47837935625724623817b16915a13406804503b012,0x8ab79a56947846a38935726725823417b15a14913606804503b012,0x8ab79a57856946a38934726724823517b15a14913606804503b012,0x8ab69a58956747a37934827824623517b15a14913606804503b012,0x8ab78969a56747a35934825824623717b15a14913606804503b012,0x8ab69a57948947a36735827825623417b15a14613906804503b012,0x8ab69a57948947a37835626725823417b15a14613906804503b012,0x8ab78967a56949a35734825824723617b15a14613906804503b012,0x8ab78967a56949a35834725724823617b15a14613906804503b012,0x78b69a58a48947a3673592572462381ab17915613406804503b012,0x78b69a58a48947a3793562572462381ab16715913406804503b012,0x79a78b58a48946a3673592562472381ab16915713406804503b012,0x79a78b58a48946a3693572562472381ab16715913406804503b012,0x79a78b56a48a4693893572672582341ab15914713606804503b012,0x78b69a57a48a4793893562672582341ab15914613706804503b012,0x78b67a59a48a4693893572582472361ab17915613406804503b012,0x79a78b56a48a4693893572582472361ab16715913406804503b012,0x78b67a59a48a4793893562582462371ab16915713406804503b012,0x78b69a57a48a4793893562582462371ab16715913406804503b012,0x7ab58a57948946a37836926824723519a16714513b08b056034012,0x7ab68958a47946a37835925724823619a16714513b08b056034012,0x7ab59a57848a46938936726824723517916a14513b08b056034012,0x7ab67859a48a46938935725824723617916a14513b08b056034012,0x7ab68958a49a46737835925724823617916a14513b08b056034012,0x7ab68958a49a47836735925724623817916a14513b08b056034012,0x89a7ab67946845a37835925824723616a15714913b08b056034012,0x89a7ab67947845a36835925824623716a15714913b08b056034012,0x7ab68959a48a46737935827824523616a15714913b08b056034012,0x7ab78959a48a46736935826824523716a15714913b08b056034012,0x7ab68a59a47945838936727824623516915714a13b08b056034012,0x7ab68a59a48946737935827824523616915714a13b08b056034012,0x89a7ab57846945a37936826724823516a15914713b08b056034012,0x89a7ab67846945a37935825724823616a15914713b08b056034012,0x7ab67958a49a46838935727824523616a15914713b08b056034012,0x7ab78958a49a46836935726724523816a15914713b08b056034012,0x7ab68958a49a45736735934827824617916a13b12508b056023014,0x7ab68959a48a45736735834927824617916a13b12508b056023014,0x7ab59a57848a46938936734526824717916a13b12508b056023014,0x7ab68958a49a45737835934626724817916a13b12508b056023014,0x7ab67958a49a47838935734626824516a15913b12708b056023014,0x7ab78958a49a46736935734826824516a15913b12708b056023014,0x7ab68a56949a46745838935727823417915a13b12608b036025014,0x7ab69a56848a46745938935727823417915a13b12608b036025014,0x7ab68a57856949a46738934524823717915a13b12608b036025014,0x7ab69a67858948a45635734924723817915a13b12608b036025014,0x7ab67958a49a47845638935726823416a15913b12708b036025014,0x7ab68958a56749a47837934524623816a15913b12708b036025014,0x7ab68a58956749a47837934524623816915a13b12708b036025014,0x7ab78968a56749a45835934724623816915a13b12708b036025014,0x69a67857a48a45938937b2582472361ab17914613508b056034012,0x69a67858a47a45938937b2572482361ab17914613508b056034012,0x67a58a57949a46838937b2782452361ab16914713508b056034012,0x79a67858a46a45938937b2572482361ab16914713508b056034012,0x69a58a57947a46838937b2782452361ab16714913508b056034012,0x78a69a57946845a38937b2582472361ab16714913508b056034012,0x68a58957a49a47837b3692672452381ab17914613508b056034012,0x68a59a57848947a37b3692672452381ab17914613508b056034012,0x78968a59a47a45837b3692572462381ab16714913508b056034012,0x79a68a58947845a37b3692572462381ab16714913508b056034012,0x69a58957a48a47937b3682782462351ab16714513908b056034012,0x69a58a57948947a37b3682782462351ab16714513908b056034012,0x78968a59a47a46937b3582572482361ab16714513908b056034012,0x78a68959a47946a37b3582572482361ab16714513908b056034012,0x68967a58a49a45737b3593482782361ab17914612508b056024013,0x68967a59a48a45737b3583492782361ab17914612508b056024013,0x67a58a57949a46838937b3452782361ab16914712508b056024013,0x69a58a57947a46838937b3452782361ab16714912508b056024013,0x79a68958a46a45737b3593482782361ab16714912508b056024013,0x68a58957a49a47837b3693452672381ab17914612508b056024013,0x68a59a57848947a37b3693452672381ab17914612508b056024013,0x78968a57a49a45837b3593462672381ab16914712508b056024013,0x79a68a57848945a37b3593462672381ab16914712508b056024013,0x67a58a57949a47838937b3462682351ab16914512708b056024013,0x67a59a57848a47938937b3462682351ab16914512708b056024013,0x78968a57a49a46737b3593482582361ab16914512708b056024013,0x68967a58a49a45737b3593482782461ab17913612508b056023014,0x68967a59a48a45737b3583492782461ab17913612508b056023014,0x67a59a57848a46938937b3452682471ab17913612508b056023014,0x68a59a57847a46938937b3452672481ab17913612508b056023014,0x69a58957a48a47937b3683452782461ab16713912508b056023014,0x69a58a57948947a37b3683452782461ab16713912508b056023014,0x78969a57a48a45937b3583462682471ab16713912508b056023014,0x67a58a57949a47838937b3462682451ab16913512708b056023014,0x67a59a57848a47938937b3462682451ab16913512708b056023014,0x78967a59a48a45737b3683492582461ab16913512708b056023014,0x68967a58a49a45737b3593482782461ab17915612308b036025014,0x68967a59a48a45737b3583492782461ab17915612308b036025014,0x67a59a57848a46938937b3452682471ab17915612308b036025014,0x68a59a57847a46938937b3452672481ab17915612308b036025014,0x67a59a56848a47938937b3452782461ab16915712308b036025014,0x78967a58a49a45637b3593482682471ab16915712308b036025014,0x78967a59a48a45637b3583492682471ab16915712308b036025014,0x78968a59a47a45637b3583492672481ab16915712308b036025014,0x69a57a56848a47938937b3452782461ab16715912308b036025014,0x78969a57a48a45637b3583492682471ab16715912308b036025014,0x67a58a56949a46845738937b2782341ab17913512608b036025014,0x67a59a56848a46945738937b2782341ab17913512608b036025014,0x68a57a56949a46745838937b2782341ab17913512608b036025014,0x69a57a56848a46745938937b2782341ab17913512608b036025014,0x68a59a56747a46945838937b2782341ab17913512608b036025014,0x69a58a56747a46845938937b2782341ab17913512608b036025014,0x68967a59a57848a45637b3492472381ab17913512608b036025014,0x69a67858957a48a45637b3492472381ab17913512608b036025014,0x68967a59a48a47945637b3582782341ab15713912608b036025014,0x68a67959a48947a45637b3582782341ab15713912608b036025014,0x67a58a57949a47845638937b2682341ab16913512708b036025014,0x67a59a57848a47945638937b2682341ab16913512708b036025014]
theorem sub18_43 : reps18_43 ⊆ reps18_43 := fun _ h => h
private def u18_43_0x0 := Classify.Keys.row 7 0x08b1ab37b016025034123
private def u18_43_0x0x0 := Classify.Keys.row 8 0x08b1ab37b016025034123145
private def u18_43_0x0x1 := Classify.Keys.row 8 0x08b1ab37b016025034123147
private def u18_43_0x0x2 := Classify.Keys.row 8 0x08b1ab37b016025034123149
private def u18_43_0x1 := Classify.Keys.row 7 0x08b1ab37b016025034124
private def u18_43_0x1x0 := Classify.Keys.row 8 0x08b1ab37b016025034124135
private def u18_43_0x1x1 := Classify.Keys.row 8 0x08b1ab37b016025034124139
private def u18_43_0x2 := Classify.Keys.row 7 0x08b1ab37b016025034127
private def u18_43_0x2x0 := Classify.Keys.row 8 0x08b1ab37b016025034127135
private def u18_43_0x2x1 := Classify.Keys.row 8 0x08b1ab37b016025034127139
private def u18_43_1x0 := Classify.Keys.row 7 0x08b1ab37b016023045124
private def u18_43_1x1 := Classify.Keys.row 7 0x08b1ab37b016023045125
private def u18_43_1x2 := Classify.Keys.row 7 0x08b1ab37b016023045127
private def u18_43_2x0 := Classify.Keys.row 7 0x08b1ab37b013026045124
private def u18_43_2x1 := Classify.Keys.row 7 0x08b1ab37b013026045125
private def u18_43_2x2 := Classify.Keys.row 7 0x08b1ab37b013026045127
private def u18_43_3x0 := Classify.Keys.row 7 0x08b1ab37b012036045134
private def u18_43_3x1 := Classify.Keys.row 7 0x08b1ab37b012036045135
private def u18_43_3x2 := Classify.Keys.row 7 0x08b1ab37b012036045139
private def u18_43_4x0 := Classify.Keys.row 7 0x08b13b7ab016025034124
private def u18_43_4x1 := Classify.Keys.row 7 0x08b13b7ab016025034127
private def u18_43_5x0 := Classify.Keys.row 7 0x08b13b7ab016023045124
private def u18_43_5x1 := Classify.Keys.row 7 0x08b13b7ab016023045125
private def u18_43_5x2 := Classify.Keys.row 7 0x08b13b7ab016023045127
private def u18_43_6x0 := Classify.Keys.row 7 0x08b13b7ab01203604514a
private def u18_43_6x1 := Classify.Keys.row 7 0x08b13b7ab01203604515a
private def u18_43_6x2 := Classify.Keys.row 7 0x08b13b7ab01203604516a
private def u18_43_6x3 := Classify.Keys.row 7 0x08b13b7ab01203604519a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_43_0x0x0 : Remainder graph18_43.1 u18_43_0x0x0 18 reps18_43 :=
    close reps18_43 [x16,x22,x24,x25,x31,x32,x34,x43,x39,x40,x41,x49,x45,x46,x47,x54,x58,x61] [946151717861641389681937800757339, 946151717861641389681937800757338, 946151717861641389681937800757341, 893083853946510327598180821270603, 946151717861641389681937800757340, 893083858479982151153056332546110] sub18_43 (by decide +kernel)
  private theorem end18_43_0x0x1 : Remainder graph18_43.1 u18_43_0x0x1 18 reps18_43 :=
    close reps18_43 [x14,x22,x25,x31,x32,x34,x43,x38,x39,x41,x58,x46,x51,x56,x54] [946151717861641389681937800757346, 893083708875411973842406052364374, 893083704341940150287288949178457, 946151717861641389681937800757347] sub18_43 (by decide +kernel)
  private theorem end18_43_0x0x2 : Remainder graph18_43.1 u18_43_0x0x2 18 reps18_43 :=
    close reps18_43 [x14,x22,x24,x25,x35,x31,x32,x43,x38,x39,x40,x63,x48,x53,x57,x49,x54,x58] [893083858479982151153056332546114, 946151717861641389681937800757342, 946151717861641389681937800757345, 893083853946510327598180821270607, 946151717861641389681937800757343, 946151717861641389681937800757344] sub18_43 (by decide +kernel)
  private theorem end18_43_0x0 : Remainder graph18_43.1 u18_43_0x0 18 reps18_43 := by
    apply split_at [x13]
    have h : ends graph18_43.1 u18_43_0x0 [x13] = [u18_43_0x0x0,u18_43_0x0x1,u18_43_0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_0x0x0,List.forall_mem_cons.mpr ⟨end18_43_0x0x1,List.forall_mem_cons.mpr ⟨end18_43_0x0x2,(by simp)⟩⟩⟩
  private theorem end18_43_0x1x0 : Remainder graph18_43.1 u18_43_0x1x0 18 reps18_43 :=
    close reps18_43 [x16,x21,x24,x25,x32,x34,x38,x43,x39,x40,x41,x49,x45,x46,x47,x54,x58,x61] [946151717861641389681937800757352, 946151717861641389681937800757353, 946151717861641389681937800757349, 946151717861641389681937800757351, 946151717861641389681937800757348, 946151717861641389681937800757350, 946151717861641389681937800757354, 946151717861641389681937800757355, 893083853946510327598180821270601, 893083858479982151153056332546122, 893083853946510327598180821270588, 893083858479982151153056332546109] sub18_43 (by decide +kernel)
  private theorem end18_43_0x1x1 : Remainder graph18_43.1 u18_43_0x1x1 18 reps18_43 :=
    close reps18_43 [x14,x21,x24,x25,x31,x42,x43,x38,x39,x40,x63,x48,x53,x57,x49,x54,x58] [893083785944432974275048152137793, 893083785944432974275048152137813, 893083708875411973842406052364352, 946151717861641389681937800757357, 893083708875411973842406052364372, 946151717861641389681937800757356, 893083776877489327165055537676368, 893083776877489327165055537676378, 893083704341940150287288949178449, 893083704341940150287288949178459, 893083704341940150287288949178437, 893083776877489327165055537676356] sub18_43 (by decide +kernel)
  private theorem end18_43_0x1 : Remainder graph18_43.1 u18_43_0x1 18 reps18_43 := by
    apply split_at [x12]
    have h : ends graph18_43.1 u18_43_0x1 [x12] = [u18_43_0x1x0,u18_43_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_0x1x0,List.forall_mem_cons.mpr ⟨end18_43_0x1x1,(by simp)⟩⟩
  private theorem end18_43_0x2x0 : Remainder graph18_43.1 u18_43_0x2x0 18 reps18_43 :=
    close reps18_43 [x13,x21,x22,x32,x34,x46,x49,x38,x45,x47,x58,x40,x51,x56,x43,x54,x61] [893083776877489327165055537676375, 893083776877489327165055537676365, 893083704341940150287288949178456, 946151717861641389681937800757359, 893083704341940150287288949178446, 946151717861641389681937800757358, 893083858479982151153056332546131, 893083858479982151153056332546141, 893083704341940150287288949178450, 893083704341940150287288949178460, 893083708875411973842406052364342, 893083785944432974275048152137783] sub18_43 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_43_0x2x1 : Remainder graph18_43.1 u18_43_0x2x1 18 reps18_43 :=
    close reps18_43 [x13,x21,x22,x31,x57,x58,x40,x46,x51,x63,x42,x48,x53,x43,x49,x54] [893083776877489327165055537676344, 893083776877489327165055537676358, 893083785944432974275048152137786, 893083785944432974275048152137799, 893083704341940150287288949178462, 893083708875411973842406052364386, 893083785944432974275048152137833, 893083858479982151153056332546152, 893083776877489327165055537676388, 893083853946510327598180821270630, 893083704341940150287288949178469, 893083708875411973842406052364391] sub18_43 (by decide +kernel)
  private theorem end18_43_0x2 : Remainder graph18_43.1 u18_43_0x2 18 reps18_43 := by
    apply split_at [x12]
    have h : ends graph18_43.1 u18_43_0x2 [x12] = [u18_43_0x2x0,u18_43_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_0x2x0,List.forall_mem_cons.mpr ⟨end18_43_0x2x1,(by simp)⟩⟩
  theorem end18_43_0 : Remainder graph18_43.1 s18_43_0 18 reps18_43 := by
    apply split_at [x11]
    have h : ends graph18_43.1 s18_43_0 [x11] = [u18_43_0x0,u18_43_0x1,u18_43_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_0x0,List.forall_mem_cons.mpr ⟨end18_43_0x1,List.forall_mem_cons.mpr ⟨end18_43_0x2,(by simp)⟩⟩⟩
  private theorem end18_43_1x0 : Remainder graph18_43.1 u18_43_1x0 18 reps18_43 :=
    close reps18_43 [x12,x14,x16,x23,x24,x25,x30,x31,x32,x34,x43,x39,x40,x41,x49,x54,x58,x61,x45,x47,x51,x52,x56] [946151722395113213237054903943249, 946151722395113213237054903943248, 946151722395113213237054903943251, 893083858479982151153056332546124, 946151722395113213237054903943250, 893083853946510327598180821270591, 946151722395113213237054903943252, 946151722395113213237054903943253, 893083776877489327165055537676360, 946151722395113213237054903943254] sub18_43 (by decide +kernel)
  private theorem end18_43_1x1 : Remainder graph18_43.1 u18_43_1x1 18 reps18_43 :=
    close reps18_43 [x12,x13,x16,x22,x24,x25,x31,x30,x32,x34,x49,x45,x46,x47,x43,x54,x58,x61,x39,x41,x51,x52,x56] [946151717861641389681937800757329, 946151717861641389681937800757328, 946151717861641389681937800757331, 893083853946510327598180821270604, 946151717861641389681937800757330, 893083858479982151153056332546111, 946151717861641389681937800757332, 946151717861641389681937800757333, 893083785944432974275048152137800, 946151717861641389681937800757334] sub18_43 (by decide +kernel)
  private theorem end18_43_1x2 : Remainder graph18_43.1 u18_43_1x2 18 reps18_43 :=
    close reps18_43 [x13,x12,x14,x22,x23,x30,x31,x32,x34,x58,x40,x46,x51,x56,x43,x49,x54,x61] [946151722395113213237054903943256, 946151722395113213237054903943255, 946151722395113213237054903943257, 893083776877489327165055537676345, 946151717861641389681937800757337, 893083785944432974275048152137785, 946151717861641389681937800757336, 946151717861641389681937800757335] sub18_43 (by decide +kernel)
  theorem end18_43_1 : Remainder graph18_43.1 s18_43_1 18 reps18_43 := by
    apply split_at [x11]
    have h : ends graph18_43.1 s18_43_1 [x11] = [u18_43_1x0,u18_43_1x1,u18_43_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_1x0,List.forall_mem_cons.mpr ⟨end18_43_1x1,List.forall_mem_cons.mpr ⟨end18_43_1x2,(by simp)⟩⟩⟩
  private theorem end18_43_2x0 : Remainder graph18_43.1 u18_43_2x0 18 reps18_43 :=
    close reps18_43 [x21,x14,x15,x16,x23,x25,x30,x31,x32,x34,x43,x39,x40,x41,x49,x54,x58,x61,x45,x47,x51,x52,x56] [946151722395113213237054903943237, 946151722395113213237054903943236, 946151722395113213237054903943239, 946151722395113213237054903943240, 946151722395113213237054903943238, 893083776877489327165055537676355, 946151722395113213237054903943241, 946151722395113213237054903943242, 946151722395113213237054903943244, 946151722395113213237054903943243] sub18_43 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_43_2x1 : Remainder graph18_43.1 u18_43_2x1 18 reps18_43 :=
    close reps18_43 [x21,x13,x15,x16,x22,x25,x31,x30,x32,x34,x49,x45,x46,x47,x43,x54,x58,x61,x39,x41,x51,x52,x56] [946151717861641389681937800757317, 946151717861641389681937800757316, 946151717861641389681937800757319, 946151717861641389681937800757320, 946151717861641389681937800757318, 893083785944432974275048152137795, 946151717861641389681937800757321, 946151717861641389681937800757322, 946151717861641389681937800757324, 946151717861641389681937800757323] sub18_43 (by decide +kernel)
  private theorem end18_43_2x2 : Remainder graph18_43.1 u18_43_2x2 18 reps18_43 :=
    close reps18_43 [x13,x14,x21,x22,x23,x30,x31,x32,x34,x58,x40,x46,x51,x56,x43,x49,x54,x61] [946151722395113213237054903943246, 946151722395113213237054903943245, 946151722395113213237054903943247, 893083858479982151153056332546107, 946151717861641389681937800757327, 893083853946510327598180821270587, 946151717861641389681937800757326, 946151717861641389681937800757325] sub18_43 (by decide +kernel)
  theorem end18_43_2 : Remainder graph18_43.1 s18_43_2 18 reps18_43 := by
    apply split_at [x11]
    have h : ends graph18_43.1 s18_43_2 [x11] = [u18_43_2x0,u18_43_2x1,u18_43_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_2x0,List.forall_mem_cons.mpr ⟨end18_43_2x1,List.forall_mem_cons.mpr ⟨end18_43_2x2,(by simp)⟩⟩⟩
  private theorem end18_43_3x0 : Remainder graph18_43.1 u18_43_3x0 18 reps18_43 :=
    close reps18_43 [x21,x14,x15,x16,x31,x34,x22,x23,x24,x25,x43,x39,x40,x41,x49,x54,x58,x45,x46,x51,x52,x56] [946151722395113213237054903943223, 946151722395113213237054903943222, 946151722395113213237054903943226, 946151722395113213237054903943227, 946151722395113213237054903943224, 946151722395113213237054903943225, 946151722395113213237054903943228, 946151722395113213237054903943229, 946151722395113213237054903943231, 946151722395113213237054903943230] sub18_43 (by decide +kernel)
  private theorem end18_43_3x1 : Remainder graph18_43.1 u18_43_3x1 18 reps18_43 :=
    close reps18_43 [x21,x13,x15,x16,x30,x34,x23,x22,x24,x25,x49,x45,x46,x47,x43,x54,x58,x39,x40,x51,x52,x56] [946151717861641389681937800757303, 946151717861641389681937800757302, 946151717861641389681937800757306, 946151717861641389681937800757307, 946151717861641389681937800757304, 946151717861641389681937800757305, 946151717861641389681937800757308, 946151717861641389681937800757309, 946151717861641389681937800757311, 946151717861641389681937800757310] sub18_43 (by decide +kernel)
  private theorem end18_43_3x2 : Remainder graph18_43.1 u18_43_3x2 18 reps18_43 :=
    close reps18_43 [x13,x14,x21,x30,x31,x22,x23,x24,x25,x63,x42,x48,x53,x57,x43,x49,x54,x58] [946151722395113213237054903943233, 946151722395113213237054903943232, 946151722395113213237054903943234, 946151722395113213237054903943235, 946151717861641389681937800757314, 946151717861641389681937800757315, 946151717861641389681937800757313, 946151717861641389681937800757312] sub18_43 (by decide +kernel)
  theorem end18_43_3 : Remainder graph18_43.1 s18_43_3 18 reps18_43 := by
    apply split_at [x12]
    have h : ends graph18_43.1 s18_43_3 [x12] = [u18_43_3x0,u18_43_3x1,u18_43_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_3x0,List.forall_mem_cons.mpr ⟨end18_43_3x1,List.forall_mem_cons.mpr ⟨end18_43_3x2,(by simp)⟩⟩⟩
  private theorem end18_43_4x0 : Remainder graph18_43.1 u18_43_4x0 18 reps18_43 :=
    close reps18_43 [x19,x14,x16,x21,x24,x25,x31,x32,x33,x34,x43,x38,x39,x40,x41,x49,x54,x61,x45,x46,x47,x51,x52,x56] [946151717861641389681937800757294, 946151717861641389681937800757295, 946151717861641389681937800757296, 893083785944432974275048152137743, 893083785944432974275048152137742, 946151717861641389681937800757297, 893222503230393781847486863147008, 893222426161372781414361579552772, 893222435228316428524354194014216, 893222426161372781414361579552773, 893222503230393781847486863147009, 893222435228316428524354194014217] sub18_43 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_43_4x1 : Remainder graph18_43.1 u18_43_4x1 18 reps18_43 :=
    close reps18_43 [x21,x19,x13,x14,x22,x33,x31,x32,x34,x40,x46,x51,x56,x43,x49,x54,x61,x38,x39,x41,x45,x47,x52] [946151717861641389681937800757298, 893083704341940150287288949178390, 893083708875411973842406052364307, 893083708875411973842406052364311, 893222435228316428524354194014218, 893222435228316428524354194014219, 893083704341940150287288949178388, 946151717861641389681937800757299, 946151717861641389681937800757301, 946151717861641389681937800757300, 893222426161372781414361579552781, 893222426161372781414361579552780] sub18_43 (by decide +kernel)
  theorem end18_43_4 : Remainder graph18_43.1 s18_43_4 18 reps18_43 := by
    apply split_at [x11]
    have h : ends graph18_43.1 s18_43_4 [x11] = [u18_43_4x0,u18_43_4x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_4x0,List.forall_mem_cons.mpr ⟨end18_43_4x1,(by simp)⟩⟩
  private theorem end18_43_5x0 : Remainder graph18_43.1 u18_43_5x0 18 reps18_43 :=
    close reps18_43 [x19,x14,x16,x23,x24,x25,x30,x31,x32,x33,x34,x43,x39,x40,x41,x49,x54,x61,x45,x47,x51,x52,x56] [946151722395113213237054903943209, 946151722395113213237054903943208, 946151722395113213237054903943211, 893083785944432974275048152137745, 946151722395113213237054903943210, 893083785944432974275048152137744, 893222435228316428524354194014215, 893222435228316428524354194014214, 893222426161372781414361579552770, 893222426161372781414361579552771] sub18_43 (by decide +kernel)
  private theorem end18_43_5x1 : Remainder graph18_43.1 u18_43_5x1 18 reps18_43 :=
    close reps18_43 [x19,x13,x16,x22,x24,x25,x31,x30,x32,x33,x34,x49,x45,x46,x47,x43,x54,x61,x39,x41,x51,x52,x56] [946151717861641389681937800757289, 946151717861641389681937800757288, 946151717861641389681937800757291, 893083776877489327165055537676305, 946151717861641389681937800757290, 893083776877489327165055537676304, 893222426161372781414361579552775, 893222426161372781414361579552774, 893222435228316428524354194014210, 893222435228316428524354194014211] sub18_43 (by decide +kernel)
  private theorem end18_43_5x2 : Remainder graph18_43.1 u18_43_5x2 18 reps18_43 :=
    close reps18_43 [x13,x19,x14,x22,x23,x33,x30,x31,x32,x34,x40,x46,x51,x56,x43,x49,x54,x61] [946151722395113213237054903943212, 946151722395113213237054903943213, 893083708875411973842406052364309, 893083708875411973842406052364306, 893083704341940150287288949178389, 893083704341940150287288949178386, 946151717861641389681937800757292, 946151717861641389681937800757293] sub18_43 (by decide +kernel)
  theorem end18_43_5 : Remainder graph18_43.1 s18_43_5 18 reps18_43 := by
    apply split_at [x11]
    have h : ends graph18_43.1 s18_43_5 [x11] = [u18_43_5x0,u18_43_5x1,u18_43_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_5x0,List.forall_mem_cons.mpr ⟨end18_43_5x1,List.forall_mem_cons.mpr ⟨end18_43_5x2,(by simp)⟩⟩⟩
  private theorem end18_43_6x0 : Remainder graph18_43.1 u18_43_6x0 18 reps18_43 :=
    close reps18_43 [x14,x15,x16,x49,x54,x61,x21,x22,x23,x24,x25,x30,x31,x33,x34,x39,x40,x41,x46,x51,x56] [946151717861641389681937800757276, 946151717861641389681937800757277, 946151717861641389681937800757275, 946151717861641389681937800757274, 946151717861641389681937800757278, 946151717861641389681937800757279, 946151717861641389681937800757280, 946151717861641389681937800757281, 946151717861641389681937800757285, 946151717861641389681937800757284, 946151717861641389681937800757286, 946151717861641389681937800757287] sub18_43 (by decide +kernel)
  private theorem end18_43_6x1 : Remainder graph18_43.1 u18_43_6x1 18 reps18_43 :=
    close reps18_43 [x13,x15,x16,x43,x54,x61,x21,x23,x22,x24,x25,x31,x30,x33,x34,x45,x46,x47,x40,x51,x56] [946151722395113213237054903943196, 946151722395113213237054903943197, 946151722395113213237054903943194, 946151722395113213237054903943195, 946151722395113213237054903943198, 946151722395113213237054903943199, 946151722395113213237054903943200, 946151722395113213237054903943201, 946151722395113213237054903943204, 946151722395113213237054903943205, 946151722395113213237054903943206, 946151722395113213237054903943207] sub18_43 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_43_6x2 : Remainder graph18_43.1 u18_43_6x2 18 reps18_43 :=
    close reps18_43 [x13,x14,x43,x49,x21,x24,x22,x23,x25,x30,x31,x33,x34,x39,x45,x51,x52] [946151722395113213237054903943202, 946151722395113213237054903943203, 946151717861641389681937800757283, 946151717861641389681937800757282] sub18_43 (by decide +kernel)
  private theorem end18_43_6x3 : Remainder graph18_43.1 u18_43_6x3 18 reps18_43 :=
    close reps18_43 [x13,x14,x43,x49,x21,x22,x23,x24,x35,x30,x31,x33,x42,x48,x53] [946151722395113213237054903943192, 946151722395113213237054903943193, 946151717861641389681937800757273, 946151717861641389681937800757272] sub18_43 (by decide +kernel)
  theorem end18_43_6 : Remainder graph18_43.1 s18_43_6 18 reps18_43 := by
    apply split_at [x19]
    have h : ends graph18_43.1 s18_43_6 [x19] = [u18_43_6x0,u18_43_6x1,u18_43_6x2,u18_43_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_43_6x0,List.forall_mem_cons.mpr ⟨end18_43_6x1,List.forall_mem_cons.mpr ⟨end18_43_6x2,List.forall_mem_cons.mpr ⟨end18_43_6x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_43_0 : Remainder graph18_43.1 s18_43_7 18 reps18_43 := by
    apply branch18_43_0
    unfold kids18_43_0
    exact List.forall_mem_cons.mpr ⟨end18_43_0,List.forall_mem_cons.mpr ⟨end18_43_1,List.forall_mem_cons.mpr ⟨end18_43_2,List.forall_mem_cons.mpr ⟨end18_43_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_43_1 : Remainder graph18_43.1 s18_43_8 18 reps18_43 := by
    apply branch18_43_1
    unfold kids18_43_1
    exact List.forall_mem_cons.mpr ⟨end18_43_4,List.forall_mem_cons.mpr ⟨end18_43_5,List.forall_mem_cons.mpr ⟨end18_43_6,(by simp)⟩⟩⟩
  private theorem joined18_43_2 : Remainder graph18_43.1 s18_43_9 18 reps18_43 := by
    apply branch18_43_2
    unfold kids18_43_2
    exact List.forall_mem_cons.mpr ⟨joined18_43_0,List.forall_mem_cons.mpr ⟨joined18_43_1,(by simp)⟩⟩
end
theorem checked18_43 : Pack.Checked graph18_43.1 18 reps18_43 :=
  Orchard.Stage.finish joined18_43_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_43LLL : passes 18 (((reps18_43.take 56).take 28).take 14) = true := by decide +kernel
  private theorem good18_43LLR : passes 18 (((reps18_43.take 56).take 28).drop 14) = true := by decide +kernel
  private theorem good18_43LL : passes 18 ((reps18_43.take 56).take 28) = true := divide 14 good18_43LLL good18_43LLR
  private theorem good18_43LRL : passes 18 (((reps18_43.take 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_43LRR : passes 18 (((reps18_43.take 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_43LR : passes 18 ((reps18_43.take 56).drop 28) = true := divide 14 good18_43LRL good18_43LRR
  private theorem good18_43L : passes 18 (reps18_43.take 56) = true := divide 28 good18_43LL good18_43LR
  private theorem good18_43RLL : passes 18 (((reps18_43.drop 56).take 28).take 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_43RLR : passes 18 (((reps18_43.drop 56).take 28).drop 14) = true := by decide +kernel
  private theorem good18_43RL : passes 18 ((reps18_43.drop 56).take 28) = true := divide 14 good18_43RLL good18_43RLR
  private theorem good18_43RRL : passes 18 (((reps18_43.drop 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_43RRR : passes 18 (((reps18_43.drop 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_43RR : passes 18 ((reps18_43.drop 56).drop 28) = true := divide 14 good18_43RRL good18_43RRR
  private theorem good18_43R : passes 18 (reps18_43.drop 56) = true := divide 28 good18_43RL good18_43RR
  private theorem good18_43 : passes 18 reps18_43 = true := divide 56 good18_43L good18_43R
end
theorem valid18_43 : ∀ k ∈ reps18_43, Packing (Keys.row 18 k) := sound good18_43
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_43 : List Nat := []
def set18_43_0 : List Pair := (Classify.Pack.Term.reps18_43.drop 0).zip [.s 0x100030901002303210509000103060072001a0020013a022810700142096a0020060d,.s 0x100110000001100030509100103000108048201220422121805780140001001300b14,.s 0x10012000100020102030a1000030201700102002000001028010c0046006e0020031e,.s 0x1000060083001204020049001800060164000e080006002000050c054600580030011c,.s 0x10001030500000102000a00010306010004a6012200180028010e0056010201300b00,.s 0x6020400020000000a004a0006006a042400000100020001020022016200000401,.a 0xb0317a154691438120363425772684f25800456845680 0x120040000 11 [0x28c400370c0ea4203430403fc00005569,0x79c100018ab],.s 0x505000111000100000041012108000000010400220024025601140812002a20000006]
def set18_43_8 : List Pair := (Classify.Pack.Term.reps18_43.drop 8).zip [.s 0x100010102000000000006011203000102013000200022022201620066002200200904,.s 0x10112000101000000100601011106001004b4012200220222007c0174032601300a00,.s 0x3000200010001010a0010020802720100000001000058000a0116006e00000216,.s 0x400070307020106010042005b03620220081c00020200015a0c1e0264007a2020051d,.a 0xb0317a154991356724353624880625f61400124512450 0xc0040000 11 [0x70503306007080ae200541000567a,0x1c080ae08048000038ab],.s 0x5000005000500020142010000020d0000000014000e06060002000a00000213,.s 0x3000100020002000a010002060064000a00000000037001000100007a00000203,.s 0x4080402210020050a006901060008052200000300001209300060114800000606]
def set18_43_16 : List Pair := (Classify.Pack.Term.reps18_43.drop 16).zip [.s 0x410000200320000200000a00090146100600060000020a136000000060001c00000005,.s 0x3010101020103020201000008024400680006005003c8003a0122006601460030040a,.s 0x101000203010001000900020002024a011200440206008001120102017600300019,.a 0xb031aa485791538806257132661435f34200124512450 0xe0040000 59 [0xf0400502017c1014c30004479,0x280102640000269a,0xf01014c0000278b],.s 0x3000502060201020241012100620162010e000003420128100c0026006e00000b1e,.s 0x30000010202020003000000030040006200060000004a00120024004000400000001b,.s 0x1010000000303000303020300000064002001200048010000a20032002001000030041e,.s 0x4000602000000010900620344010205040000000200220106006601020000030d]
def set18_43_24 : List Pair := (Classify.Pack.Term.reps18_43.drop 24).zip [.s 0x505000002031000000050070206260002102800500240001010100002002a0530001d,.a 0xb0813a194693547824377162560523f51400123412340 0x20040128 1 [0x81000158a,0x810001689,0x20408000027ab],.s 0x200063091101230c1003210300002a101803140424101800000000006011220c09,.s 0x104010200060200000003090042026400000118002200120100108000a2001200120110,.s 0x101000b01050500002102080152000608120132060000660162009000a0003220120105,.s 0x2000100030003000a010003060064000a00000100007a00000000037001000607,.s 0x6000500000008020900420321066200020004040c004000061010000201420116001d,.a 0xb0813a164591435120577238482536f24600345634560 0xa0060000 5 [0x250c0d420002679,0xdc000017ab,0x1c0000189a]]
def set18_43_32 : List Pair := (Classify.Pack.Term.reps18_43.drop 32).zip [.a 0xb0813a164891437827357154660523f52400123412340 0x20080000 2 [0x81000159a,0x2040c00002689],.s 0xa0002001200120103000000060160003204000004110a00000000006201020009,.s 0x303030009000a00110011001206c001600104030a0006053c00300100010200040411,.s 0x500080502000200330549010005040068010204060330095010100002007209300b1f,.a 0xb0813a164591537120477268582436f23500345634560 0x60060000 8 [0x143024201010003469,0x8000017ab,0x2c0000189a],.a 0xb0813a164591537120477258682435f23600345634560 0xc0060000 19 [0x805038080780c02a1008c10005469,0x104000017ab],.s 0x5000800050000002205090141000401020006000c0222094610100002012810020018,.s 0x500030004001102030600004200200000041a0400000000701010000200500504001c]
def set18_43_40 : List Pair := (Classify.Pack.Term.reps18_43.drop 40).zip [.s 0x900080002000005000600000500010001000100000271000000010100006a,.a 0xb0813a164891734827357364560524f51200142314230 0x20060237 1 [0x800001689],.s 0x2400400904000600000200106501000028090000200000000d0000021904061153,.a 0xb0813a164991735824377264560534f51200142314230 0xe0020148 55 [0x3401016c0000258a,0x13c4006c202281013030004689,0x13810134000027ab],.s 0x400020006000600000101007902000070020001000000020500000079040c0101,.s 0xc050100140126000c0125125401040001042800000000020d00000258011a0009,.s 0x3031100000008000809320500010305c1101800200c3100301044010000010309007f,.s 0x5001801080010001a092a0503044105011220002a0a1010100210000200110319027e]
def set18_43_48 : List Pair := (Classify.Pack.Term.reps18_43.drop 48).zip [.s 0x110014001100040004000600510003062109080a0100000051000002000101016c,.s 0x28006012091108105401030c0300020020000a00200000000000000001110d1154,.s 0xa05000500000a0138034b0000052220140028066200000a000000000100042005,.a 0xb0813a164991537823477125660324f34500142514250 0x40080000 2 [0x100000158a,0x21006180c20003689,0xc100017ab],.s 0x500030305002405020002094200220060042a09210049100103e00002050010012078,.s 0x412103100821020900000424020062000901090068000001300000002900092261,.s 0x81030a028b00000000110004400542080204200000011800081480001000040014,.s 0x80028b030a00010001110004420440080208200006010001121880000801360116]
def set18_43_56 : List Pair := (Classify.Pack.Term.reps18_43.drop 56).zip [.s 0x4a300600c0300220c43012002022050002608040506008201140aa2010031020417,.s 0x30100000300000200000301010160010600240006010600fa015c0022012801120701,.s 0x802a200020a120110000000210f400860000c08020112090001440a80017800120d1b,.a 0xb081aa456991438825467162460523f51300123412340 0xa0020000 28 [0x741000137b,0xe1009c300d080a010004579,0xfc0000178a],.s 0x100020002000300030000010001000068000600000000007a01000000007a01000407,.s 0x100020002000300030000010001000068000600000000007a01000000007a01000407,.s 0x300070502030301000000014100620040091800000054005a2132000000720002000f,.s 0x10301010101000101010300000102002400120090002801620022007001160104]
def set18_43_64 : List Pair := (Classify.Pack.Term.reps18_43.drop 64).zip [.s 0x200010001000300030000011203060062000200000210015a00060000007a00020907,.s 0x200010001000300030000011203060062000200000210015a00060000007a00020907,.s 0x3060100070303010100000140006401501010000000520152041e000000720032000f,.a 0xb081aa465991347824357162560523f51400123412340 0x60060000 2 [0x81000137b,0xc401c302420003689,0xc0000178a],.a 0xb081aa49589173582734f745056012614230132413240 0x20040000 2 [0x800001689],.s 0x3006111081088011401080092051216000038042012411071012e06a0204809060182,.s 0x80040400040505000400461100006a00020a21100401400280010000800069001c0930,.s 0x102a103250a0001100a040120083a0762000008100494001919300aa00078011208a1]
def set18_43_72 : List Pair := (Classify.Pack.Term.reps18_43.drop 72).zip [.s 0x50001008100000404018401100082010300090a1001d4001900300a20003801084a38,.s 0x100040004000500050000010000680100060000000000007901000000007901000407,.s 0x100040004000500050000010000680100060000000000007901000000007901000407,.s 0x3000000000000000100000004002c03230010000003040239000600000201001a0525,.s 0x5080001880005002108820014100c02030080020000000670000c09a002180004410b,.s 0x30600002205000900094600000010034100350000006408040c180000010000021035,.s 0x2002001e10a0005050920082000200143180500000225101509300a200178100214a5,.s 0x900000000000000240000000210000001022400000501000500300000010001100027]
def set18_43_80 : List Pair := (Classify.Pack.Term.reps18_43.drop 80).zip [.s 0x621089110a012401040000048010012041082014400008001c0aa1104800802a16,.a 0xb081aa48599173482735f745056012613240142314230 0x20040000 2 [0x800001689],.a 0xb081aa48599173882657f724060513512340142314230 0x20000000 2 [0x800001469],.s 0x240221090400060a000100087101040231002000000209081900200009110c085b,.s 0x1000403040284000400100190005803440008040001510608080906810078089e4129,.s 0x100200304030409000000010508080924020900000152063800090000007901061936,.s 0x3000000000000000200000004001c030402390000031300100204000002010514002b,.s 0x1002005620900018609240420002001052025000002611805063d0621017800942803]
def set18_43_88 : List Pair := (Classify.Pack.Term.reps18_43.drop 88).zip [.s 0x30500002106000900094100000010034408040000006330350a2c0000010004040803,.s 0x900000000000000140000000110000501000500000001021400300000010100160121,.s 0xc3040c140e002410000041065002042048100014010001092600a0080000100864,.s 0x3050504860100010800d1004102050049042000410049083a06a2000100084352,.s 0x9050500800494010000400900004804000a0104200048006801080c80003100084454,.s 0x9000502810014001000240820006800050a1000000608005101080a22000008190825,.s 0x12000500400886000400000120106902040048040800080a80080806a200010014417b,.s 0x50500000000000000200000051500200100000100000421022100220000003100090407]
def set18_43_96 : List Pair := (Classify.Pack.Term.reps18_43.drop 96).zip [.a 0xb081aa4859916348263560345f3120715240142514250 0x2000456b 1 [],.s 0x300000000000000080000010000010525001000000109043900220000002100190307,.s 0x39500450a840020050009201051064500000c1008c10020081e060204090814413a,.s 0x300000000000001020000000102000105003000000018001001120000001002050225,.s 0x4810000050000020102004201200200201908200040101902000aa200010209221d,.s 0x50000000480000201020042012002001029042000402029020006a200010209427d,.s 0x8100810118000009000122052008200101101018000a210810003c1222003102150603,.a 0xb081aa48579173882756f746060312351420142514250 0x20040000 2 [0xc00001459]]
def set18_43_104 : List Pair := (Classify.Pack.Term.reps18_43.drop 104).zip [.s 0x81000901090088000a0102000304210201083114020000007902181220001802144211,.s 0x200001003800908002205030500094118290420002200010010008000011a1c4c5c,.s 0x2800091089108008520801040008000100040200020a7900000ca200010204417d,.s 0x280000000011880080084209030811020300800c22120208490209050002000205416a,.s 0xa900001008000000581000000010000001100004000000080900a0080100080246,.s 0x280000090000281148005a0101001016000008000a02c100440a000022000002090800,.s 0x9002800690900000000580900000005000005000000621021000c0000010000012006,.a 0xb081aa48599163882657f712060345351420142514250 0x6004014a 6 [0x820240000237b,0xc30102000267a]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_43_0 : good 18 openCases18_43 set18_43_0 = true := by decide +kernel
  private theorem pass18_43_8 : good 18 openCases18_43 set18_43_8 = true := by decide +kernel
  private theorem pass18_43_16 : good 18 openCases18_43 set18_43_16 = true := by decide +kernel
  private theorem pass18_43_24 : good 18 openCases18_43 set18_43_24 = true := by decide +kernel
  private theorem pass18_43_32 : good 18 openCases18_43 set18_43_32 = true := by decide +kernel
  private theorem pass18_43_40 : good 18 openCases18_43 set18_43_40 = true := by decide +kernel
  private theorem pass18_43_48 : good 18 openCases18_43 set18_43_48 = true := by decide +kernel
  private theorem pass18_43_56 : good 18 openCases18_43 set18_43_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_43_64 : good 18 openCases18_43 set18_43_64 = true := by decide +kernel
  private theorem pass18_43_72 : good 18 openCases18_43 set18_43_72 = true := by decide +kernel
  private theorem pass18_43_80 : good 18 openCases18_43 set18_43_80 = true := by decide +kernel
  private theorem pass18_43_88 : good 18 openCases18_43 set18_43_88 = true := by decide +kernel
  private theorem pass18_43_96 : good 18 openCases18_43 set18_43_96 = true := by decide +kernel
  private theorem pass18_43_104 : good 18 openCases18_43 set18_43_104 = true := by decide +kernel
end
def table18_43 := set18_43_0 ++ set18_43_8 ++ set18_43_16 ++ set18_43_24 ++ set18_43_32 ++ set18_43_40 ++ set18_43_48 ++ set18_43_56 ++ set18_43_64 ++ set18_43_72 ++ set18_43_80 ++ set18_43_88 ++ set18_43_96 ++ set18_43_104
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_43 : Eliminate 18 Classify.Pack.Term.reps18_43 openCases18_43 := by
  exact Audit.Short.finish table18_43 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_43_0 pass18_43_8) pass18_43_16) pass18_43_24) pass18_43_32) pass18_43_40) pass18_43_48) pass18_43_56) pass18_43_64) pass18_43_72) pass18_43_80) pass18_43_88) pass18_43_96) pass18_43_104) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_43 : List Nat := []
theorem final18_43 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_43 retained18_43 :=
  finish18 _ _ _ screened18_43 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_44 : Certificate := ([(0,7),(0,9),(0,10),(1,8),(2,9),(2,10),(2,11),(3,11),(4,11),(5,11),(6,11),(9,10)],[0,2,7,11,1,8,9,10,3,4,5,6],2204508,96)
end Orchard.Orbit
namespace Orchard.Stage
def s18_44_0 : List Triple := Classify.Keys.row 6 0x8b1ab79b016025034
def s18_44_1 : List Triple := Classify.Keys.row 6 0x8b1ab79b012036045
def s18_44_2 : List Triple := Classify.Keys.row 3 0x8b1ab79b
def s18_44_3 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_44_0 : List (List Triple) := [s18_44_0,s18_44_1]
private def maps18_44_0 : List Nat := [946151790397190566559704389255169,946151799464134213669697003716609,946151635409122598777639439433729,946151707944671775655390928437248,946151717011615422765126851493888,946151789547164599642893439991808,946151708228013764627827339296768,946151717861641389681937800757248,946151790397190566559704389255168,946151721828429235292680365539328,946151722395113213237054903943168,946151799464134213669697003716608,946151866899527589048455134445568,946151867466211566992829672849408,946151871716341401575525464670208]
def kids18_44_1 : List (List Triple) := [s18_44_2]
private def maps18_44_1 : List Nat := [946013222715799936298399142248448,941259532964944059154287902588928,941398182248827513403593944465408,946151635409122598777639439433728]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_44_0 : allSteps graph18_44.1 kids18_44_0 (starPaths graph18_44.1 s18_44_2 0xba9876543210 8) maps18_44_0 = true := by decide +kernel
  theorem branch18_44_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_44_0, Remainder graph18_44.1 B m keys) :
      Remainder graph18_44.1 s18_44_2 m keys :=
    reduce 0xba9876543210 8 maps18_44_0 pass18_44_0 h
  private theorem pass18_44_1 : allSteps graph18_44.1 kids18_44_1 (starPaths graph18_44.1 s18_44_3 0xa9876543210b 6) maps18_44_1 = true := by decide +kernel
  theorem branch18_44_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_44_1, Remainder graph18_44.1 B m keys) :
      Remainder graph18_44.1 s18_44_3 m keys :=
    reduce 0xa9876543210b 6 maps18_44_1 pass18_44_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_44 : List Nat := [0x79b68957a46a45838a3593472782361ab16714912508b056024013,0x79b68958a46a45737a3593482782361ab16714912508b056024013,0x79b58957a47846a38a3693452682371ab16714912508b056024013,0x79b78a58946a45736935a3482682371ab16714912508b056024013,0x79b67a58946845a38a3573492782361ab16914712508b056024013,0x79b78a58946845a36a3573492672381ab16914712508b056024013,0x79b58957a47846a38a3673492682351ab16914512708b056024013,0x79b58957a48a46737836a3492682351ab16914512708b056024013,0x79b67a57848945a38a3593462682371ab16914712508b056024013,0x79b68a57848945a37a3593462672381ab16914712508b056024013,0x79b67857a48946a38a3593472582361ab16914512708b056024013,0x79b68a57a48946737835934a2582361ab16914512708b056024013,0x79b67858a46a45938937a2572482361ab16914713508b056034012,0x79b67857a48a45938936a2582462371ab16914713508b056034012,0x79b67a58a46845938935734a2782361ab16914712508b056024013,0x79b67a57848a45938935a3462682371ab16914712508b056024013]
theorem sub18_44 : reps18_44 ⊆ reps18_44 := fun _ h => h
private def u18_44_0x0 := Classify.Keys.row 7 0x08b1ab79b016025034123
private def u18_44_0x1 := Classify.Keys.row 7 0x08b1ab79b016025034124
private def u18_44_0x2 := Classify.Keys.row 7 0x08b1ab79b016025034127
private def u18_44_1x0 := Classify.Keys.row 7 0x08b1ab79b012036045139
private def u18_44_1x1 := Classify.Keys.row 7 0x08b1ab79b012036045149
private def u18_44_1x2 := Classify.Keys.row 7 0x08b1ab79b012036045159
private def u18_44_1x3 := Classify.Keys.row 7 0x08b1ab79b012036045169
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_44_0x0 : Remainder graph18_44.1 u18_44_0x0 18 reps18_44 :=
    close reps18_44 [x18,x13,x14,x22,x24,x25,x35,x36,x31,x32,x33,x42,x48,x53,x43,x49,x54,x58,x38,x45,x46] [946151635692464587750075850293262, 946151635692464587750075850293252, 946151635692464587750075850293257, 946151635692464587750075850293253, 946151635692464587750075850293263, 946151635692464587750075850293256, 946151635692464587750075850293248, 946151635692464587750075850293249, 946151635692464587750075850293251, 946151635692464587750075850293250] sub18_44 (by decide +kernel)
  private theorem end18_44_0x1 : Remainder graph18_44.1 u18_44_0x1 18 reps18_44 :=
    close reps18_44 [x18,x12,x14,x21,x24,x25,x42,x43,x38,x39,x40,x35,x48,x53,x36,x49,x54,x58,x31,x45,x46] [946151635409122598777639439433742, 946151635409122598777639439433732, 946151635409122598777639439433737, 946151635409122598777639439433733, 946151635409122598777639439433743, 946151635409122598777639439433736, 946151635409122598777639439433728, 946151635409122598777639439433729, 946151635409122598777639439433731, 946151635409122598777639439433730] sub18_44 (by decide +kernel)
  private theorem end18_44_0x2 : Remainder graph18_44.1 u18_44_0x2 18 reps18_44 :=
    close reps18_44 [x12,x18,x13,x21,x22,x58,x33,x40,x46,x51,x35,x42,x48,x36,x43,x49,x54] [946151635692464587750075850293255, 946151635692464587750075850293254, 946151635692464587750075850293259, 946151635692464587750075850293258, 946151635409122598777639439433739, 946151635409122598777639439433738, 946151635409122598777639439433735, 946151635409122598777639439433734] sub18_44 (by decide +kernel)
  theorem end18_44_0 : Remainder graph18_44.1 s18_44_0 18 reps18_44 := by
    apply split_at [x11]
    have h : ends graph18_44.1 s18_44_0 [x11] = [u18_44_0x0,u18_44_0x1,u18_44_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_44_0x0,List.forall_mem_cons.mpr ⟨end18_44_0x1,List.forall_mem_cons.mpr ⟨end18_44_0x2,(by simp)⟩⟩⟩
  private theorem end18_44_1x0 : Remainder graph18_44.1 u18_44_1x0 18 reps18_44 :=
    close reps18_44 [x13,x14,x42,x48,x21,x22,x23,x24,x36,x30,x31,x33,x43,x49,x54] [946151789547164599642893439991820, 946151789547164599642893439991821, 946151785013692776088033028210701, 946151785013692776088033028210700] sub18_44 (by decide +kernel)
  private theorem end18_44_1x1 : Remainder graph18_44.1 u18_44_1x1 18 reps18_44 :=
    close reps18_44 [x12,x14,x15,x35,x48,x53,x22,x21,x23,x24,x43,x30,x39,x40,x36,x49,x54] [946151717861641389681937800757260, 946151717861641389681937800757261, 946151640509278400277146180517901, 946151640509278400277146180517900] sub18_44 (by decide +kernel)
  private theorem end18_44_1x2 : Remainder graph18_44.1 u18_44_1x2 18 reps18_44 :=
    close reps18_44 [x12,x13,x15,x35,x42,x53,x23,x21,x22,x24,x49,x31,x45,x46,x36,x43,x54] [946151722395113213237054903943180, 946151722395113213237054903943181, 946151645042750223832263283703821, 946151645042750223832263283703820] sub18_44 (by decide +kernel)
  private theorem end18_44_1x3 : Remainder graph18_44.1 u18_44_1x3 18 reps18_44 :=
    close reps18_44 [x13,x12,x14,x35,x42,x48,x24,x21,x22,x23,x54,x39,x45,x51,x36,x43,x49] [946151866899527589048455134445580, 946151866899527589048455134445581, 946151862366055765493594722664461, 946151862366055765493594722664460] sub18_44 (by decide +kernel)
  theorem end18_44_1 : Remainder graph18_44.1 s18_44_1 18 reps18_44 := by
    apply split_at [x18]
    have h : ends graph18_44.1 s18_44_1 [x18] = [u18_44_1x0,u18_44_1x1,u18_44_1x2,u18_44_1x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_44_1x0,List.forall_mem_cons.mpr ⟨end18_44_1x1,List.forall_mem_cons.mpr ⟨end18_44_1x2,List.forall_mem_cons.mpr ⟨end18_44_1x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_44_0 : Remainder graph18_44.1 s18_44_2 18 reps18_44 := by
    apply branch18_44_0
    unfold kids18_44_0
    exact List.forall_mem_cons.mpr ⟨end18_44_0,List.forall_mem_cons.mpr ⟨end18_44_1,(by simp)⟩⟩
  private theorem joined18_44_1 : Remainder graph18_44.1 s18_44_3 18 reps18_44 := by
    apply branch18_44_1
    unfold kids18_44_1
    exact List.forall_mem_cons.mpr ⟨joined18_44_0,(by simp)⟩
end
theorem checked18_44 : Pack.Checked graph18_44.1 18 reps18_44 :=
  Orchard.Stage.finish joined18_44_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_44 : passes 18 reps18_44 = true := by decide +kernel
theorem valid18_44 : ∀ k ∈ reps18_44, Packing (Keys.row 18 k) := sound good18_44
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_44 : List Nat := []
def set18_44_0 : List Pair := (Classify.Pack.Term.reps18_44.drop 0).zip [.a 0xb081aa384691435827457163460523f51200132413240 0x80020247 14 [0xc500e20020c0b0406010005689,0x1020100000279b],.s 0x303010285010c0448060c0100010400e2021008100484003910300980007801160316,.s 0x40020090002000a0001040824014202090000011500080004000002790506042b,.s 0x50000000d000800000006000302080000050400010032000006000008002e,.s 0x2000500000400000a010000040003004900000001000000380000004900020223,.s 0x9000800000000000e050003020001000000050208013000000600001e0008,.a 0xb081aa3846916348264771236f6051514230132413240 0xa000013a 14 [0x2460181401c402b0c0c020030406c00007589,0x50c01820020400c0000479b],.s 0x500010500029500140596061400180243080404010205003500f40680013010000c12]
def set18_44_8 : List Pair := (Classify.Pack.Term.reps18_44.drop 8).zip [.s 0x60000000c0024060004000062004208090000020000010000000000200100040f,.s 0x2000d000c0405030c0400002e02430609000002000440011c00000278000a0c00,.s 0x2000200110224060600020000014202700000050400100c000000005905040026,.a 0xb081aa345791635825377124660523f51400132413240 0x60040000 7 [0xc300c2008102800004489,0x14102c0000268a,0xc0000179b],.s 0x20001020000090003000301000000007a000005060000005e0000045a01060606,.s 0x50009000800220511000100000126080000000322040a004e00000100115c0506,.s 0x21008304080008040c000e01040522000200691004150402a1000800800069011e0238,.s 0x6000006000400000c002400600040080900000200000100000000002110020408]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_44_0 : good 18 openCases18_44 set18_44_0 = true := by decide +kernel
  private theorem pass18_44_8 : good 18 openCases18_44 set18_44_8 = true := by decide +kernel
end
def table18_44 := set18_44_0 ++ set18_44_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_44 : Eliminate 18 Classify.Pack.Term.reps18_44 openCases18_44 := by
  exact Audit.Short.finish table18_44 (Audit.Short.merge pass18_44_0 pass18_44_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_44 : List Nat := []
theorem final18_44 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_44 retained18_44 :=
  finish18 _ _ _ screened18_44 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_45 : Certificate := ([(0,7),(0,9),(0,11),(1,8),(1,10),(1,11),(2,9),(3,10),(4,10),(5,11),(6,11),(9,11)],[1,8,10,11,0,2,7,9,3,4,5,6],1932172,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_45_0 : List Triple := Classify.Keys.row 6 0x2ab38b47b08a59a67a
def s18_45_1 : List Triple := Classify.Keys.row 6 0x2ab38b47b08a56a79a
def s18_45_2 : List Triple := Classify.Keys.row 6 0x2ab38b47b06a59a78a
def s18_45_3 : List Triple := Classify.Keys.row 6 0x2ab38b47b06a58a79a
def s18_45_4 : List Triple := Classify.Keys.row 6 0x2ab38b47b06a57a89a
def s18_45_5 : List Triple := Classify.Keys.row 6 0x2ab34b78b08a59a67a
def s18_45_6 : List Triple := Classify.Keys.row 6 0x2ab34b78b08a56a79a
def s18_45_7 : List Triple := Classify.Keys.row 6 0x2ab34b78b06a58a79a
def s18_45_8 : List Triple := Classify.Keys.row 6 0x2ab34b78b06a57a89a
def s18_45_9 : List Triple := Classify.Keys.row 6 0x27b34b8ab06a25a79a
def s18_45_10 : List Triple := Classify.Keys.row 6 0x27b34b8ab02a56a79a
def s18_45_11 : List Triple := Classify.Keys.row 6 0x24b37b8ab06a27a59a
def s18_45_12 : List Triple := Classify.Keys.row 6 0x24b37b8ab06a25a79a
def s18_45_13 : List Triple := Classify.Keys.row 6 0x24b37b8ab02a56a79a
def s18_45_14 : List Triple := Classify.Keys.row 3 0x2ab38b47b
def s18_45_15 : List Triple := Classify.Keys.row 3 0x2ab34b78b
def s18_45_16 : List Triple := Classify.Keys.row 3 0x27b34b8ab
def s18_45_17 : List Triple := Classify.Keys.row 3 0x24b37b8ab
def s18_45_18 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_45_0 : List (List Triple) := [s18_45_0,s18_45_1,s18_45_2,s18_45_3,s18_45_4]
private def maps18_45_0 : List Nat := [946151799464134213669697003716612,946151799464134213669697003716611,946151799464134213669697003716610,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_45_1 : List (List Triple) := [s18_45_5,s18_45_6,s18_45_7,s18_45_8]
private def maps18_45_1 : List Nat := [946151799464134213669697003716611,946151799464134213669697003716610,946151871716341401575525464670211,946151871716341401575525464670210,946151799180792224697517284261889,946151799464134213669697003716608,946151871716341401575525464670208]
def kids18_45_2 : List (List Triple) := [s18_45_9,s18_45_10]
private def maps18_45_2 : List Nat := [943293395636026734765438736416769,943293468454917900615626636279808,943293395919368723737618455871488,946151799464134213669697003716608,946151871716341401575525464670208]
def kids18_45_3 : List (List Triple) := [s18_45_11,s18_45_12,s18_45_13]
private def maps18_45_3 : List Nat := [943293395636026734765438736416770,943293468171575911643446916825089,943293395636026734765438736416769,946151799464134213669697003716609,943293468171575911643446916825088,946151871999683390547705184124929,943293395636026734765438736416768]
def kids18_45_4 : List (List Triple) := [s18_45_14,s18_45_15,s18_45_16,s18_45_17]
private def maps18_45_4 : List Nat := [946151871716341401575525464670211,943293468171575911643446916825088,943293395636026734765438736416771,943293468454917900615626636279808,943293395636026734765438736416770,943293468454917900615626636279809,946151799180792224697517284261889,946151871716341401575525464670208,946151799464134213669697003716608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_45_0 : allSteps graph18_45.1 kids18_45_0 (starPaths graph18_45.1 s18_45_14 0xb9876543210a 8) maps18_45_0 = true := by decide +kernel
  theorem branch18_45_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_45_0, Remainder graph18_45.1 B m keys) :
      Remainder graph18_45.1 s18_45_14 m keys :=
    reduce 0xb9876543210a 8 maps18_45_0 pass18_45_0 h
  private theorem pass18_45_1 : allSteps graph18_45.1 kids18_45_1 (starPaths graph18_45.1 s18_45_15 0xb9876543210a 8) maps18_45_1 = true := by decide +kernel
  theorem branch18_45_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_45_1, Remainder graph18_45.1 B m keys) :
      Remainder graph18_45.1 s18_45_15 m keys :=
    reduce 0xb9876543210a 8 maps18_45_1 pass18_45_1 h
  private theorem pass18_45_2 : allSteps graph18_45.1 kids18_45_2 (starPaths graph18_45.1 s18_45_16 0xb9876543210a 8) maps18_45_2 = true := by decide +kernel
  theorem branch18_45_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_45_2, Remainder graph18_45.1 B m keys) :
      Remainder graph18_45.1 s18_45_16 m keys :=
    reduce 0xb9876543210a 8 maps18_45_2 pass18_45_2 h
  private theorem pass18_45_3 : allSteps graph18_45.1 kids18_45_3 (starPaths graph18_45.1 s18_45_17 0xb9876543210a 8) maps18_45_3 = true := by decide +kernel
  theorem branch18_45_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_45_3, Remainder graph18_45.1 B m keys) :
      Remainder graph18_45.1 s18_45_17 m keys :=
    reduce 0xb9876543210a 8 maps18_45_3 pass18_45_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_45_4 : allSteps graph18_45.1 kids18_45_4 (starPaths graph18_45.1 s18_45_18 0xa9876543210b 6) maps18_45_4 = true := by decide +kernel
  theorem branch18_45_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_45_4, Remainder graph18_45.1 B m keys) :
      Remainder graph18_45.1 s18_45_18 m keys :=
    reduce 0xa9876543210b 6 maps18_45_4 pass18_45_4 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_45 : List Nat := [0x89a78b57a56846937934b2ab26724523815914713606a048035012,0x89a78b57a56847936934b2ab26724523815914613706a048035012,0x89a78b57a56947936834b2ab25824623716714513906a048035012,0x89a78b67957a45936834b2ab25824623715614713906a048035012,0x89a78b57a46845937935634b2ab26723816914712506a058024013,0x89a78b57a47946836735934b2ab25623816914512706a058024013,0x89a78b57a56847936735934b2ab24623816914512706a048025013,0x89a78b57a47945636935834b2ab26823716715912406a048025013,0x89a78b57a47946836935834b2ab25623716715912406a045028013,0x79a78b58a48946736835934b2ab25623716915712406a045028013,0x79a78b58a56748936835934b2ab24623716914712506a045028013,0x79a78b58a56946838935734b2ab24723616714912506a045028013,0x79a78b58a56946838936734b2ab24723515714912606a045028013,0x79a78b68958a45936734b2ab25624723815714613906a048035012,0x79a78b68958a45936734b2ab25724623815614713906a048035012,0x79a78b68958a45636735934b2ab24723815714912606a048025013,0x79a78b68958a45736735934b2ab24623815614912706a048025013,0x79a78b58a56746938934b2ab26824523715914713606a048035012,0x79a78b58a56946738934b2ab26824523715714913606a048035012,0x79a78b58a46745938935634b2ab26823716915712406a048025013,0x79a78b58a46945738935634b2ab26823716715912406a048025013,0x79a78b58a46745938935634b2ab26825716913712406a048023015,0x79a67858a48b46938937b3562ab25723415914712606a045028013,0x89a67857a48b47937b3693582ab25623415914612706a045028013,0x78a59a56848b47938937b3462ab26723516915712406a045028013,0x79a67858a56948b38937b3462ab24723515714912606a045028013,0x79a67858a48b45938937b3562ab25724616914712306a034028015,0x89a67857a48b45937b3692ab25624723817914613506a058034012,0x89a67857a48b47937b3593462ab25623816914512706a058024013,0x89a67857a48b47937b3693452ab25623815914612706a058024013,0x89a67957a48b45637b3683492ab27823515914712606a058024013,0x78a67959a48b45638937b2ab26824723515714913606a058034012,0x78a59a56748b47938937b3462ab26823516914512706a058024013,0x78a67959a48b45738937b3462ab26823515614912706a058024013,0x78a59a56848947b38b3793462ab26723516915712406a045028013,0x79a67858a48947b38b3593462ab25623716915712406a045028013,0x79a67858a48947b38b3693572ab25623415914612706a045028013,0x78a68959a47b45638b3792ab26725823415714913606a048035012,0x79a68958a47b45938b3672ab27825623415714613906a048035012,0x89a57a56847b46938b3792ab27824523616715913406a048035012,0x79a68958a56747b38b3492ab27824523615914613706a048035012,0x89a67957a56847b38b3492ab27824523615914613706a048035012,0x89a57a56847b46938b3793452ab27823616715912406a048025013,0x79a68958a47b45638b3573492ab27823616715912406a048025013,0x79a68958a47b45638b3673592ab27823415714912606a048025013,0x89a67857a47b45938b3692ab25624823717914613506a058034012,0x89a57a56947b46838b3792ab27824523616714913506a058034012,0x89a67957a47b46838b3592ab27824523615614913706a058034012,0x78a68959a47b45638b3792ab25724823616714913506a058034012,0x78a68959a47b45638b3792ab26724823515714913606a058034012,0x78a59a56748947b38b3692ab26824523717914613506a058034012,0x78a59a56748947b38b3793462ab26823516914512706a058024013,0x79a78b56a48945736935834b2ab26823716715912408a046025013,0x79a78b68956a45836735934b2ab24723815714912608a046025013,0x79a78b56a48945736835934b2ab26725816913712408a046023015,0x78b69a57a56848937934b2ab26724523815914713608a046035012,0x78b69a57a47945838935634b2ab26823716715912408a046025013,0x78b68967a59a45837934b2ab25624723815714913608a046035012,0x78b67a59a47945838935634b2ab26823716915712408a046025013,0x78b67a59a47945838935634b2ab26825716913712408a046023015,0x78b67a59a47946838935734b2ab25823616914512708a056024013,0x78b67a59a56847938935734b2ab24823616914512708a046025013,0x79a68956a48b45737b3583492ab27823616715912408a046025013,0x79a68957856a48b37b3492ab26724523815914713608a046035012,0x79a67858956a48b37b3693452ab24723815714912608a046025013,0x79a67856a48b45938937b2ab25824723616915713408a046035012,0x69a57a56848b47938937b3452ab27823616715912408a046025013,0x69a67857a48b45938937b2ab25824723617914613508a056034012,0x69a67857a48b45938937b2ab25824723617915613408a046035012,0x78969a57a56848b37b3492ab26724523815914713608a046035012,0x67a59a56848b47938937b2ab27824523616915713408a046035012,0x67a59a56848b47938937b3452ab27823616915712408a046025013,0x67a59a57848b47938937b3462ab26823516914512708a056024013,0x67a59a57848b47938937b3562ab26823416914512708a046025013,0x67a59a57848b47938937b3562ab26824516913412708a046023015,0x78967a59a48b45737b3693582ab26823415614912708a046025013,0x78967a59a56848b37b3693452ab24723815714912608a046025013,0x79a68956a47b45838b3673592ab27823415714912608a046025013,0x79a68956a47b45838b3573492ab27823616715912408a046025013,0x79a57856a48947b38b3673592ab26823416914512708a046025013,0x79a57856a48947b38b3673592ab26824516913412708a046023015,0x79a57856a48947b38b3693452ab26823716715912408a046025013,0x79a67858956a47b38b3573492ab24823616914512708a046025013,0x79a67858956a47b38b3693452ab24823715714912608a046025013,0x69a58957a47b46838b3792ab27824523616714913508a056034012,0x69a58957a47b46838b3793452ab27823616714912508a056024013,0x69a57a56848947b38b3793452ab27823616715912408a046025013,0x78969a57a47b45838b3673592ab26823415614912708a046025013,0x78969a57a47b45838b3563492ab26823716715912408a046025013,0x78969a57a47b45838b3593462ab26823716714912508a056024013,0x68967a59a47b45838b3792ab27825623415714913608a046035012,0x67a59a56848947b38b3792ab27824523616915713408a046035012,0x67a59a56848947b38b3793452ab27823616915712408a046025013,0x67a59a57848947b38b3793462ab26823516914512708a056024013,0x67a59a57848947b38b3793562ab26823416914512708a046025013,0x67a59a57848947b38b3793562ab26824516913412708a046023015,0x78967a59a47b46838b3573492ab25823616914512708a056024013,0x78967a59a56847b38b3573492ab24823616914512708a046025013,0x78967a59a47b45838b3693572ab26823415614912708a046025013,0x78967a59a47b45838b3692ab26825723415614913708a046035012,0x78967a59a47b45838b3563492ab26825716913712408a046023015,0x78967a59a47b45838b3563492ab26823716915712408a046025013,0x78967a59a56847b38b3693452ab24823715714912608a046025013,0x7ab78959a48b45636835734928a26723b16914712506a058024013,0x7ab67859a48b47938935734628a25623b16914512706a058024013,0x7ab78959a48b46736835734928a25623b16914512706a058024013,0x7ab67859a48b47938935734626a25823b16914512708a056024013,0x7ab78959a48b46736835734926a25823b16914512708a056024013,0x7ab68959a48b45737935834627826a23b16714912508a056024013,0x7ab59a56848b47938936727826a24523b16915713408a046035012,0x7ab67959a56848b38934727826a24523b15714913608a046035012,0x7ab59a56848b47938936734527826a23b16915712408a046025013,0x7ab69a58a48b47938935734627825623b16715912406804502a013,0x7ab69a58948b45737936827825a24623b16714913508a056034012,0x89a7ab56a48b47937835934626725823b16915712406804502a013,0x89a7ab57956a48b36735834927824623b16914712506804502a013,0x89a7ab56748b45937936827825a24623b16914713506a058034012,0x89a7ab56948b45737936827825a24623b16714913506a058034012,0x89a7ab67948b45736835927825a24623b15614913706a058034012,0x89a7ab56748b45937836926825a24723b17914613506a058034012,0x89a7ab57948b45637836926825a24723b16714913506a058034012,0x89a7ab67948b45637835926825a24723b15714913606a058034012,0x89a7ab56748b46937936834527825a23b15914712606a058024013,0x89a7ab67948b45636835734927825a23b15914712606a058024013,0x89a7ab67948b45636835934727825a23b15714912606a058024013,0x89a7ab56748b47937835934626825a23b16914512706a058024013,0x89a7ab57948b46737835634926825a23b16914512706a058024013,0x89a7ab56748b47937836934526825a23b15914612706a058024013,0x89a7ab67948b45737835634926825a23b15914612706a058024013,0x89a7ab57948b46737836934526825a23b15614912706a058024013,0x89a7ab67948b45737835934626825a23b15614912706a058024013,0x89a7ab56848b47937835934626725a23b16915712406a045028013,0x7ab78968a59a46738b35734925824b23616914512705604802a013,0x7ab78959a56846738b34928a25724b23616914513706a048035012,0x7ab78959a56846938b34728a25724b23616714513906a048035012,0x7ab78959a56846738b36934528a24b23715714912606a048025013,0x7ab78959a56846738b35734928a24b23616914512706a048025013,0x7ab68959a57847938b34628a25624b23716714513906a048035012,0x7ab68959a47845638b37928a26724b23515714913606a058034012,0x7ab78959a46845738b36928a26724b23515614913706a058034012,0x7ab67859a48945638b37928a25724b23616914713506a058034012,0x7ab68959a47845638b37928a25724b23616714913506a058034012,0x7ab67859a48945738b36928a25624b23717914613506a058034012,0x7ab78959a46845738b36928a25624b23716714913506a058034012,0x7ab67859a48945738b36926a25824b23717914613508a056034012,0x7ab78959a46845738b36926a25824b23716714913508a056034012,0x7ab67859a48945738b36926a25824b23717915613408a046035012,0x7ab67859a48945738b37935626a25824b16913412708a046023015,0x7ab69a58a56748938b37934627824b23515914712606804502a013,0x7ab78969a56745838b34926825a24b23715914713608a046035012,0x7ab69a58946845738b37927825a24b23616714913508a056034012,0x89a7ab67956a47838b35734925824b23615914612706804502a013,0x89a7ab56746845938b37927825a24b23616914713506a058034012,0x89a7ab56946845738b37927825a24b23616714913506a058034012,0x89a7ab67946845738b35927825a24b23615614913706a058034012,0x89a7ab56747845938b36926825a24b23717914613506a058034012,0x89a7ab57947845638b36926825a24b23716714913506a058034012,0x89a7ab67947845638b35926825a24b23715714913606a058034012,0x89a7ab56846745938b37927825a24b23616915713406a048035012,0x89a7ab56846945738b37927825a24b23616715913406a048035012,0x89a7ab57956846738b34927825a24b23616914513706a048035012,0x89a7ab67956845738b34927825a24b23615914613706a048035012,0x89a7ab57956846938b34727825a24b23616714513906a048035012,0x89a7ab67956845938b34727825a24b23615714613906a048035012,0x89a7ab57847945638b36926825a24b23716715913406a048035012,0x89a7ab67957845638b34926825a24b23715914713606a048035012,0x89a7ab57856947938b34626825a24b23716714513906a048035012,0x89a7ab67957845938b34626825a24b23715614713906a048035012,0x89a7ab67957846838b35634925a24b23715914712606a045028013,0x89a7ab67956847838b35734925a24b23615914612706a045028013,0x89a7ab56a47846937935834b28b25723616715912406804502a013,0x7ab68a59a57847938936734b28b24623516914512705604802a013,0x89a7ab57956846937834b28b25a24723616714513906a048035012,0x89a7ab67956845937834b28b25a24723615714613906a048035012,0x89a7ab57856947936834b28b25a24623716714513906a048035012,0x89a7ab67957845936834b28b25a24623715614713906a048035012,0x89a7ab67947845636835934b28b25a23715714912606a058024013,0x89a7ab56747946837835934b28b25a23616914512706a058024013,0x89a7ab67946845737835934b28b25a23615614912706a058024013,0x7ab69a67857945838934b28b25a24723615614913708a046035012,0x7ab67959a56847838934b28b26a24523715714913608a046035012,0x7ab67859a47945838935634b28b26a25716913712408a046023015,0x7ab78959a46845736935834b28b26a23716714912508a056024013,0x7ab59a57847946838936734b28b26a23516914512708a056024013,0x7ab59a57848946737936834b28b26a23516914512708a056024013,0x7ab67859a47945838935634b28b26a23716915712408a046025013,0x8ab79a56a48947b37835934626725823b16915712406804502a013,0x8ab79a58956a47b36935734827824623b16714912506804502a013,0x8ab79a67856a47b45938935725824623b16913412704803602a015,0x8ab78969a57a47b36735834925624823b15914612706804502a013,0x8ab69a57a48947b37935834627825623b16715912406804502a013,0x8ab78967a59a47b36835734925824623b16914512705604802a013,0x8ab67a59a48947b37935834627825623b16915712406804502a013,0x8ab79a57856a48937b35934626724b23816914712506804502a013,0x8ab79a58956a46737b36934827824b23515714912606804502a013,0x8ab79a57856a46745938937b26824b23516913412704803602a015,0x8ab67a59a57847938937b34626824b23516914512705604802a013,0x8ab79a56a48946737835934b27b25823616915712406804502a013,0x8ab79a56a47846938935734b27b25823616715912406804502a013,0x8ab79a57856a48936735934b27b24623816914712506804502a013,0x8ab79a58956a47836935734b27b24623816714912506804502a013,0x8ab79a57856a46938936734b27b24823515914712606804502a013,0x8ab79a58956a46737836934b27b24823515714912606804502a013,0x8ab79a67856a45938935734b27b25824616914712304803602a015,0x8ab79a57856a46745938934b27b26823516913712404803602a015,0x8ab67a59a57848937935634b27b24623816914712506804502a013,0x8ab79a56847b45938936727825a24623b16915713406a048035012,0x8ab79a58956747b36834927825a24623b16914513706a048035012,0x8ab79a68947b45637835926725a24823b15714913606a058034012,0x8ab79a56947b46838936734527825a23b15714912606a058024013,0x8ab79a68947b45636735934827825a23b15714912606a058024013,0x8ab79a56748947b37835934626825a23b16914512706a058024013,0x8ab79a56748947b37836934526825a23b15914612706a058024013,0x8ab79a56848947b37835934626725a23b16915712406a045028013,0x8ab79a58947b46837835634926725a23b16915712406a045028013,0x8ab79a67858947b36935734825a24623b15614912706a045028013,0x8ab79a68957847b36735934825a24623b15614912706a045028013,0x8ab79a56746845938937b27825a24b23616914713506a058034012,0x8ab79a56946845738937b27825a24b23616714913506a058034012,0x8ab79a56846745938937b27825a24b23616915713406a048035012,0x8ab79a56846945738937b27825a24b23616715913406a048035012,0x8ab79a68947845637b35926725a24b23815714913606a058034012,0x8ab79a68957845637b34926725a24b23815914713606a048035012,0x8ab79a68957845937b34626725a24b23815614713906a048035012,0x8ab79a57846745938937b35626825a24b16913412706a048023015,0x8ab79a57846845938937b35626725a24b16914712306a034028015,0x8ab79a57848945637b36835926725a24b16914712306a034028015,0x8ab79a68956747837b35834925a24b23615914612706a045028013,0x8ab79a68957846737b35934825a24b23615614912706a045028013,0x8ab79a67858945736934b27b25a24623815614913706a048035012,0x8ab79a68957845936734b27b25a24623815614713906a048035012,0x8ab79a67848945636935734b27b25a23815914712606a058024013,0x8ab79a68947845636735934b27b25a23815714912606a058024013,0x8ab79a56848946737835934b27b25a23616915712406a045028013,0x8ab79a56847846938935734b27b25a23616715912406a045028013,0x8ab79a57846745938935634b27b26825a16913712406a048023015,0x8ab59a56748947b37836927a26824523b17914613506a058034012,0x8ab59a57847b46938936727a26824523b17915613406a048035012,0x8ab67959a57847b38934627a26824523b15614913706a048035012,0x8ab78959a56747b36834927a25824623b16914513706a048035012,0x8ab78959a47b45636935734827a26823b16714912506a058024013,0x8ab78959a47b45636735834927a26823b16915712406a048025013,0x8ab67859a48947b37935834627a25623b16915712406a045028013,0x8ab78959a47b46836735834927a25623b16915712406a045028013,0x8ab78959a56847b36935734827a24623b16714912506a045028013,0x8ab67959a47845638937b27a26824b23515714913606a058034012,0x8ab67859a48945737b36927a25624b23817914613506a058034012,0x8ab78959a46845737b36927a25624b23816714913506a058034012,0x8ab67859a46945738937b27a25824b23617915613406a048035012,0x8ab67859a47945638937b27a25824b23616915713406a048035012,0x8ab68959a57847937b34627a25624b23816714513906a048035012,0x8ab78959a56846737b36934527a24b23815714912606a048025013,0x8ab78959a56746837b35834927a24b23616914712506a045028013,0x8ab78959a56846737b36934827a24b23515714912606a045028013]
theorem sub18_45 : reps18_45 ⊆ reps18_45 := fun _ h => h
private def u18_45_0x0 := Classify.Keys.row 7 0x2ab38b47b08a59a67a278
private def u18_45_0x0x0 := Classify.Keys.row 8 0x2ab38b47b08a59a67a278179
private def u18_45_0x0x1 := Classify.Keys.row 8 0x2ab38b47b08a59a67a278379
private def u18_45_0x1 := Classify.Keys.row 7 0x2ab38b47b08a59a67a578
private def u18_45_0x1x0 := Classify.Keys.row 8 0x2ab38b47b08a59a67a578179
private def u18_45_0x1x1 := Classify.Keys.row 8 0x2ab38b47b08a59a67a578379
private def u18_45_0x2 := Classify.Keys.row 7 0x2ab38b47b08a59a67a789
private def u18_45_0x2x0 := Classify.Keys.row 8 0x2ab38b47b08a59a67a789127
private def u18_45_0x2x1 := Classify.Keys.row 8 0x2ab38b47b08a59a67a789137
private def u18_45_0x2x2 := Classify.Keys.row 8 0x2ab38b47b08a59a67a789157
private def u18_45_1x0 := Classify.Keys.row 7 0x2ab38b47b08a56a79a278
private def u18_45_1x1 := Classify.Keys.row 7 0x2ab38b47b08a56a79a578
private def u18_45_1x2 := Classify.Keys.row 7 0x2ab38b47b08a56a79a678
private def u18_45_2x0 := Classify.Keys.row 7 0x2ab38b47b06a59a78a489
private def u18_45_2x1 := Classify.Keys.row 7 0x2ab38b47b06a59a78a689
private def u18_45_4x0 := Classify.Keys.row 7 0x2ab38b47b06a57a89a278
private def u18_45_4x1 := Classify.Keys.row 7 0x2ab38b47b06a57a89a678
private def u18_45_5x0 := Classify.Keys.row 7 0x2ab34b78b08a59a67a179
private def u18_45_5x1 := Classify.Keys.row 7 0x2ab34b78b08a59a67a379
private def u18_45_5x2 := Classify.Keys.row 7 0x2ab34b78b08a59a67a479
private def u18_45_6x0 := Classify.Keys.row 7 0x2ab34b78b08a56a79a013
private def u18_45_6x1 := Classify.Keys.row 7 0x2ab34b78b08a56a79a023
private def u18_45_6x2 := Classify.Keys.row 7 0x2ab34b78b08a56a79a035
private def u18_45_6x3 := Classify.Keys.row 7 0x2ab34b78b08a56a79a036
private def u18_45_7x0 := Classify.Keys.row 7 0x2ab34b78b06a58a79a028
private def u18_45_7x1 := Classify.Keys.row 7 0x2ab34b78b06a58a79a038
private def u18_45_7x2 := Classify.Keys.row 7 0x2ab34b78b06a58a79a048
private def u18_45_8x0 := Classify.Keys.row 7 0x2ab34b78b06a57a89a028
private def u18_45_8x1 := Classify.Keys.row 7 0x2ab34b78b06a57a89a038
private def u18_45_8x1x0 := Classify.Keys.row 8 0x2ab34b78b06a57a89a038012
private def u18_45_8x1x1 := Classify.Keys.row 8 0x2ab34b78b06a57a89a038014
private def u18_45_8x1x2 := Classify.Keys.row 8 0x2ab34b78b06a57a89a038015
private def u18_45_8x2 := Classify.Keys.row 7 0x2ab34b78b06a57a89a048
private def u18_45_8x2x0 := Classify.Keys.row 8 0x2ab34b78b06a57a89a048012
private def u18_45_8x2x1 := Classify.Keys.row 8 0x2ab34b78b06a57a89a048013
private def u18_45_8x2x2 := Classify.Keys.row 8 0x2ab34b78b06a57a89a048015
private def u18_45_8x3 := Classify.Keys.row 7 0x2ab34b78b06a57a89a058
private def u18_45_10x0 := Classify.Keys.row 7 0x27b34b8ab02a56a79a013
private def u18_45_10x1 := Classify.Keys.row 7 0x27b34b8ab02a56a79a014
private def u18_45_10x2 := Classify.Keys.row 7 0x27b34b8ab02a56a79a015
private def u18_45_10x3 := Classify.Keys.row 7 0x27b34b8ab02a56a79a016
private def u18_45_11x0 := Classify.Keys.row 7 0x24b37b8ab06a27a59a012
private def u18_45_11x1 := Classify.Keys.row 7 0x24b37b8ab06a27a59a023
private def u18_45_11x2 := Classify.Keys.row 7 0x24b37b8ab06a27a59a025
private def u18_45_11x3 := Classify.Keys.row 7 0x24b37b8ab06a27a59a028
private def u18_45_12x0 := Classify.Keys.row 7 0x24b37b8ab06a25a79a012
private def u18_45_12x1 := Classify.Keys.row 7 0x24b37b8ab06a25a79a023
private def u18_45_12x2 := Classify.Keys.row 7 0x24b37b8ab06a25a79a028
private def u18_45_13x0 := Classify.Keys.row 7 0x24b37b8ab02a56a79a013
private def u18_45_13x1 := Classify.Keys.row 7 0x24b37b8ab02a56a79a014
private def u18_45_13x2 := Classify.Keys.row 7 0x24b37b8ab02a56a79a015
private def u18_45_13x3 := Classify.Keys.row 7 0x24b37b8ab02a56a79a016
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_45_0x0x0 : Remainder graph18_45.1 u18_45_0x0x0 18 reps18_45 :=
    close reps18_45 [x33,x60,x41,x47,x35,x0,x1,x2,x3,x4,x11,x12,x13,x14,x21,x22,x23] [943293395919368723737618455871651, 943293395919368723737618455871650, 943293395919368723737618455871646, 943293395919368723737618455871648, 943293395919368723737618455871647, 943293395919368723737618455871649, 943293395636026734765438736416885, 943293395636026734765438736416886, 943293395919368723737618455871641, 943293395919368723737618455871642, 943293395919368723737618455871640, 943293395636026734765438736416884] sub18_45 (by decide +kernel)
  private theorem end18_45_0x0x1 : Remainder graph18_45.1 u18_45_0x0x1 18 reps18_45 :=
    close reps18_45 [x16,x60,x41,x47,x18,x1,x2,x0,x3,x4,x21,x11,x22,x23,x12,x30,x31] [946151871999683390547705184125019, 946151871716341401575525464670278, 946151871999683390547705184125020, 946151871716341401575525464670279, 946151799464134213669697003716694, 946151799180792224697517284261954, 946151799464134213669697003716692, 946151871999683390547705184125018, 946151799464134213669697003716693, 943293395636026734765438736416890, 943293395636026734765438736416892, 943293395636026734765438736416891] sub18_45 (by decide +kernel)
  private theorem end18_45_0x0 : Remainder graph18_45.1 u18_45_0x0 18 reps18_45 := by
    apply split_at [x57]
    have h : ends graph18_45.1 u18_45_0x0 [x57] = [u18_45_0x0x0,u18_45_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_0x0x0,List.forall_mem_cons.mpr ⟨end18_45_0x0x1,(by simp)⟩⟩
  private theorem end18_45_0x1x0 : Remainder graph18_45.1 u18_45_0x1x0 18 reps18_45 :=
    close reps18_45 [x25,x60,x26,x35,x0,x4,x1,x2,x3,x14,x11,x12,x13,x23,x31,x38] [946151799180792224697517284261956, 946151799180792224697517284261955, 943293395919368723737618455871655, 943293395919368723737618455871654, 943293395919368723737618455871653, 943293395919368723737618455871652, 943293395919368723737618455871643, 943293395636026734765438736416887, 943293395636026734765438736416889, 943293395636026734765438736416888, 943293395919368723737618455871645, 943293395919368723737618455871644] sub18_45 (by decide +kernel)
  private theorem end18_45_0x1x1 : Remainder graph18_45.1 u18_45_0x1x1 18 reps18_45 :=
    close reps18_45 [x16,x60,x26,x18,x2,x4,x0,x1,x3,x31,x12,x21,x30,x14,x23,x38] [946151871999683390547705184125022, 946151871999683390547705184125021, 946151871999683390547705184125023, 946151871716341401575525464670280, 946151871716341401575525464670282, 946151871716341401575525464670281, 943293395636026734765438736416898, 943293395636026734765438736416897, 943293395636026734765438736416893, 943293395636026734765438736416895, 943293395636026734765438736416894, 943293395636026734765438736416896] sub18_45 (by decide +kernel)
  private theorem end18_45_0x1 : Remainder graph18_45.1 u18_45_0x1 18 reps18_45 := by
    apply split_at [x57]
    have h : ends graph18_45.1 u18_45_0x1 [x57] = [u18_45_0x1x0,u18_45_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_0x1x0,List.forall_mem_cons.mpr ⟨end18_45_0x1x1,(by simp)⟩⟩
  private theorem end18_45_0x2x0 : Remainder graph18_45.1 u18_45_0x2x0 18 reps18_45 :=
    close reps18_45 [x33,x26,x41,x47,x18,x35,x42,x0,x1,x2,x3,x4,x12,x13,x14,x21] [943293395919368723737618455871657, 946151871999683390547705184125025, 946151799464134213669697003716695, 946151871999683390547705184125024, 946151871716341401575525464670283, 946151871999683390547705184125026] sub18_45 (by decide +kernel)
  private theorem end18_45_0x2x1 : Remainder graph18_45.1 u18_45_0x2x1 18 reps18_45 :=
    close reps18_45 [x25,x26,x41,x47,x18,x35,x0,x2,x1,x3,x4,x11,x13,x14,x21,x30,x31] [943293395636026734765438736416899, 946151799180792224697517284261957, 946151871999683390547705184125027, 946151871999683390547705184125028] sub18_45 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_45_0x2x2 : Remainder graph18_45.1 u18_45_0x2x2 18 reps18_45 :=
    close reps18_45 [x25,x47,x26,x41,x18,x35,x42,x0,x4,x1,x2,x3,x11,x12,x13,x31] [946151799464134213669697003716697, 946151799464134213669697003716696, 943293395919368723737618455871656, 946151871999683390547705184125029, 946151871716341401575525464670284, 946151871999683390547705184125030] sub18_45 (by decide +kernel)
  private theorem end18_45_0x2 : Remainder graph18_45.1 u18_45_0x2 18 reps18_45 := by
    apply split_at [x16]
    have h : ends graph18_45.1 u18_45_0x2 [x16] = [u18_45_0x2x0,u18_45_0x2x1,u18_45_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_0x2x0,List.forall_mem_cons.mpr ⟨end18_45_0x2x1,List.forall_mem_cons.mpr ⟨end18_45_0x2x2,(by simp)⟩⟩⟩
  theorem end18_45_0 : Remainder graph18_45.1 s18_45_0 18 reps18_45 := by
    apply split_at [x56]
    have h : ends graph18_45.1 s18_45_0 [x56] = [u18_45_0x0,u18_45_0x1,u18_45_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_0x0,List.forall_mem_cons.mpr ⟨end18_45_0x1,List.forall_mem_cons.mpr ⟨end18_45_0x2,(by simp)⟩⟩⟩
  private theorem end18_45_1x0 : Remainder graph18_45.1 u18_45_1x0 18 reps18_45 :=
    close reps18_45 [x46,x16,x33,x60,x41,x47,x1,x0,x2,x3,x4,x11,x21,x22,x23,x18,x35] [946151799464134213669697003716686, 946151799180792224697517284261950, 946151871999683390547705184125005, 943293468171575911643446916825203, 946151799464134213669697003716685, 943293395636026734765438736416883, 946151871999683390547705184125006, 946151871716341401575525464670270] sub18_45 (by decide +kernel)
  private theorem end18_45_1x1 : Remainder graph18_45.1 u18_45_1x1 18 reps18_45 :=
    close reps18_45 [x60,x16,x25,x33,x26,x4,x0,x1,x2,x3,x48,x14,x23,x31,x18,x35,x11,x12,x13,x21,x30] [946151871999683390547705184125008, 946151871999683390547705184125007, 946151871999683390547705184125009, 946151799180792224697517284261953, 943293468454917900615626636279959, 946151799464134213669697003716690, 946151871716341401575525464670271, 943293468171575911643446916825202, 946151799180792224697517284261952, 946151799464134213669697003716691] sub18_45 (by decide +kernel)
  private theorem end18_45_1x2 : Remainder graph18_45.1 u18_45_1x2 18 reps18_45 :=
    close reps18_45 [x60,x16,x25,x33,x26,x5,x0,x1,x2,x3,x53,x15,x24,x32,x18,x35,x11,x12,x13,x21,x30] [946151799464134213669697003716688, 946151799464134213669697003716687, 946151799464134213669697003716689, 946151871716341401575525464670273, 943293395919368723737618455871639, 946151871999683390547705184125010, 946151799180792224697517284261951, 943293395636026734765438736416882, 946151871716341401575525464670272, 946151871999683390547705184125011] sub18_45 (by decide +kernel)
  theorem end18_45_1 : Remainder graph18_45.1 s18_45_1 18 reps18_45 := by
    apply split_at [x56]
    have h : ends graph18_45.1 s18_45_1 [x56] = [u18_45_1x0,u18_45_1x1,u18_45_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_1x0,List.forall_mem_cons.mpr ⟨end18_45_1x1,List.forall_mem_cons.mpr ⟨end18_45_1x2,(by simp)⟩⟩⟩
  private theorem end18_45_2x0 : Remainder graph18_45.1 u18_45_2x0 18 reps18_45 :=
    close reps18_45 [x7,x26,x47,x57,x18,x35,x3,x0,x1,x2,x13,x22,x30,x38,x16,x25,x33,x46,x11,x12,x14,x21,x31] [943293395919368723737618455871621, 943293395919368723737618455871622, 946151871716341401575525464670232, 946151871999683390547705184124962, 943293395919368723737618455871623, 943293395919368723737618455871624, 943293395919368723737618455871625, 946151871999683390547705184124978, 946151871716341401575525464670240, 946151871999683390547705184124979, 946151871716341401575525464670241, 946151871716341401575525464670239] sub18_45 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_45_2x1 : Remainder graph18_45.1 u18_45_2x1 18 reps18_45 :=
    close reps18_45 [x57,x7,x26,x41,x18,x35,x0,x1,x2,x3,x51,x15,x24,x32,x39,x16,x25,x33,x11,x12,x13,x21,x30] [943293395919368723737618455871627, 943293395919368723737618455871631, 943293395919368723737618455871630, 943293395919368723737618455871628, 943293395919368723737618455871629, 943293395919368723737618455871626, 943293395636026734765438736416871, 943293395636026734765438736416873, 946151871999683390547705184124965, 943293395636026734765438736416872, 946151871999683390547705184124976, 946151871999683390547705184124977] sub18_45 (by decide +kernel)
  theorem end18_45_2 : Remainder graph18_45.1 s18_45_2 18 reps18_45 := by
    apply split_at [x60]
    have h : ends graph18_45.1 s18_45_2 [x60] = [u18_45_2x0,u18_45_2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_2x0,List.forall_mem_cons.mpr ⟨end18_45_2x1,(by simp)⟩⟩
  theorem end18_45_3 : Remainder graph18_45.1 s18_45_3 18 reps18_45 :=
    close reps18_45 [x7,x0,x1,x2,x3,x56,x16,x25,x33,x46,x60,x18,x35,x42,x48,x11,x13,x21,x22,x23,x30,x38] [946151871999683390547705184124964, 946151871999683390547705184124963, 946151871716341401575525464670230, 946151871716341401575525464670233, 943293395919368723737618455871620, 946151871716341401575525464670234, 946151871999683390547705184124968, 946151871999683390547705184124966, 946151871999683390547705184124972, 946151871999683390547705184124971, 943293468171575911643446916825200, 943293468454917900615626636279956] sub18_45 (by decide +kernel)
  private theorem end18_45_4x0 : Remainder graph18_45.1 u18_45_4x0 18 reps18_45 :=
    close reps18_45 [x7,x57,x16,x33,x41,x47,x1,x0,x2,x11,x21,x22,x23,x18,x35,x42,x48,x12,x13,x14,x30,x31] [943293395636026734765438736416877, 943293395636026734765438736416878, 946151871999683390547705184124967, 946151871999683390547705184124970, 946151871999683390547705184124969, 943293395636026734765438736416879, 943293468454917900615626636279958, 943293468171575911643446916825201, 946151871999683390547705184124974, 943293395636026734765438736416876, 946151871999683390547705184124975, 946151871716341401575525464670238] sub18_45 (by decide +kernel)
  private theorem end18_45_4x1 : Remainder graph18_45.1 u18_45_4x1 18 reps18_45 :=
    close reps18_45 [x57,x16,x25,x7,x26,x41,x0,x1,x2,x3,x53,x15,x24,x32,x39,x18,x35,x42,x11,x12,x13,x21,x30] [943293395919368723737618455871633, 943293468454917900615626636279957, 943293395919368723737618455871634, 943293395919368723737618455871632, 946151871999683390547705184124973, 946151871716341401575525464670235, 946151871716341401575525464670231, 943293395636026734765438736416875, 943293395919368723737618455871635, 943293395636026734765438736416874, 946151871716341401575525464670236, 946151871716341401575525464670237] sub18_45 (by decide +kernel)
  theorem end18_45_4 : Remainder graph18_45.1 s18_45_4 18 reps18_45 := by
    apply split_at [x56]
    have h : ends graph18_45.1 s18_45_4 [x56] = [u18_45_4x0,u18_45_4x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_4x0,List.forall_mem_cons.mpr ⟨end18_45_4x1,(by simp)⟩⟩
  private theorem end18_45_5x0 : Remainder graph18_45.1 u18_45_5x0 18 reps18_45 :=
    close reps18_45 [x33,x25,x40,x60,x35,x42,x0,x1,x2,x3,x4,x11,x12,x13,x14,x26,x34,x41,x47] [943293395636026734765438736416941, 943293395636026734765438736416940, 943293395919368723737618455871662, 943293395919368723737618455871663, 943293395636026734765438736416942, 943293395636026734765438736416943, 943293395919368723737618455871661, 943293395919368723737618455871660] sub18_45 (by decide +kernel)
  private theorem end18_45_5x1 : Remainder graph18_45.1 u18_45_5x1 18 reps18_45 :=
    close reps18_45 [x60,x16,x25,x40,x18,x2,x0,x1,x3,x4,x34,x12,x21,x31,x26,x41,x47,x11,x14,x22,x23,x38] [946151871716341401575525464670268, 946151871716341401575525464670269, 946151799464134213669697003716663, 946151871716341401575525464670267, 946151799180792224697517284261944, 946151871716341401575525464670266, 943293395636026734765438736416946, 943293395636026734765438736416945, 943293395636026734765438736416944, 946151871999683390547705184124985] sub18_45 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_45_5x2 : Remainder graph18_45.1 u18_45_5x2 18 reps18_45 :=
    close reps18_45 [x60,x16,x25,x33,x18,x3,x0,x1,x2,x4,x41,x13,x22,x38,x26,x34,x47,x11,x14,x21,x23,x31] [946151871999683390547705184124988, 946151871999683390547705184124989, 946151799180792224697517284261943, 946151871999683390547705184124987, 946151799464134213669697003716664, 946151871999683390547705184124986, 943293395919368723737618455871666, 943293395919368723737618455871665, 943293395919368723737618455871664, 946151871716341401575525464670265] sub18_45 (by decide +kernel)
  theorem end18_45_5 : Remainder graph18_45.1 s18_45_5 18 reps18_45 := by
    apply split_at [x57]
    have h : ends graph18_45.1 s18_45_5 [x57] = [u18_45_5x0,u18_45_5x1,u18_45_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_5x0,List.forall_mem_cons.mpr ⟨end18_45_5x1,List.forall_mem_cons.mpr ⟨end18_45_5x2,(by simp)⟩⟩⟩
  private theorem end18_45_6x0 : Remainder graph18_45.1 u18_45_6x0 18 reps18_45 :=
    close reps18_45 [x4,x1,x3,x16,x18,x11,x13,x14,x33,x34,x35,x21,x31,x25,x40,x46,x60,x26,x41] [946151871999683390547705184124981, 946151871999683390547705184124980, 946151799464134213669697003716660, 946151799464134213669697003716661] sub18_45 (by decide +kernel)
  private theorem end18_45_6x1 : Remainder graph18_45.1 u18_45_6x1 18 reps18_45 :=
    close reps18_45 [x4,x0,x3,x25,x26,x11,x22,x23,x33,x34,x35,x12,x31,x16,x40,x46,x60,x18,x42] [943293468454917900615626636279978, 946151871999683390547705184124982, 946151799464134213669697003716662, 943293395919368723737618455871658] sub18_45 (by decide +kernel)
  private theorem end18_45_6x2 : Remainder graph18_45.1 u18_45_6x2 18 reps18_45 :=
    close reps18_45 [x0,x1,x3,x33,x34,x35,x12,x21,x46,x47,x48,x14,x23,x16,x25,x40,x60,x26,x41,x18,x42] [946151799180792224697517284261941, 946151799180792224697517284261940, 943293395636026734765438736416938, 946151799180792224697517284261942] sub18_45 (by decide +kernel)
  private theorem end18_45_6x3 : Remainder graph18_45.1 u18_45_6x3 18 reps18_45 :=
    close reps18_45 [x0,x1,x3,x33,x34,x35,x12,x21,x51,x52,x53,x15,x24,x16,x25,x40,x60,x26,x41,x18,x42] [946151871716341401575525464670261, 946151871716341401575525464670260, 943293468171575911643446916825258, 946151871716341401575525464670262] sub18_45 (by decide +kernel)
  theorem end18_45_6 : Remainder graph18_45.1 s18_45_6 18 reps18_45 := by
    apply split_at [x2]
    have h : ends graph18_45.1 s18_45_6 [x2] = [u18_45_6x0,u18_45_6x1,u18_45_6x2,u18_45_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_6x0,List.forall_mem_cons.mpr ⟨end18_45_6x1,List.forall_mem_cons.mpr ⟨end18_45_6x2,List.forall_mem_cons.mpr ⟨end18_45_6x3,(by simp)⟩⟩⟩⟩
  private theorem end18_45_7x0 : Remainder graph18_45.1 u18_45_7x0 18 reps18_45 :=
    close reps18_45 [x2,x0,x3,x60,x34,x41,x25,x11,x21,x22,x23,x16,x33,x40,x46,x18,x35,x42,x48] [946151871999683390547705184124939, 946151871999683390547705184124940, 946151871999683390547705184124937, 946151871999683390547705184124938, 946151871716341401575525464670217, 946151871716341401575525464670218, 946151871716341401575525464670219, 946151871716341401575525464670220] sub18_45 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_45_7x1 : Remainder graph18_45.1 u18_45_7x1 18 reps18_45 :=
    close reps18_45 [x60,x0,x1,x3,x26,x33,x35,x12,x21,x31,x16,x25,x40,x46,x18,x42,x48,x11,x13,x14,x23,x38] [946151871716341401575525464670225, 946151871716341401575525464670226, 946151871716341401575525464670228, 946151871716341401575525464670227, 943293395919368723737618455871659, 946151871716341401575525464670229, 946151871716341401575525464670222, 946151871716341401575525464670221, 946151871716341401575525464670223, 946151871716341401575525464670224] sub18_45 (by decide +kernel)
  private theorem end18_45_7x2 : Remainder graph18_45.1 u18_45_7x2 18 reps18_45 :=
    close reps18_45 [x60,x0,x1,x2,x26,x40,x42,x13,x22,x38,x16,x25,x33,x46,x18,x35,x48,x11,x12,x14,x23,x31] [946151871999683390547705184124945, 946151871999683390547705184124946, 946151871999683390547705184124948, 946151871999683390547705184124947, 943293395636026734765438736416939, 946151871999683390547705184124949, 946151871999683390547705184124942, 946151871999683390547705184124941, 946151871999683390547705184124943, 946151871999683390547705184124944] sub18_45 (by decide +kernel)
  theorem end18_45_7 : Remainder graph18_45.1 s18_45_7 18 reps18_45 := by
    apply split_at [x7]
    have h : ends graph18_45.1 s18_45_7 [x7] = [u18_45_7x0,u18_45_7x1,u18_45_7x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_7x0,List.forall_mem_cons.mpr ⟨end18_45_7x1,List.forall_mem_cons.mpr ⟨end18_45_7x2,(by simp)⟩⟩⟩
  private theorem end18_45_8x0 : Remainder graph18_45.1 u18_45_8x0 18 reps18_45 :=
    close reps18_45 [x2,x0,x3,x34,x41,x25,x11,x21,x22,x23,x57,x16,x33,x40,x18,x35,x42,x48] [946151871999683390547705184124936, 943293395636026734765438736416950, 943293395919368723737618455871670, 946151871716341401575525464670216] sub18_45 (by decide +kernel)
  private theorem end18_45_8x1x0 : Remainder graph18_45.1 u18_45_8x1x0 18 reps18_45 :=
    close reps18_45 [x3,x26,x41,x47,x12,x16,x18,x13,x14,x21,x25,x22,x23,x33,x35,x57,x42,x48] [946151871716341401575525464670209, 946151871716341401575525464670208, 946151871716341401575525464670210, 946151871716341401575525464670211] sub18_45 (by decide +kernel)
  private theorem end18_45_8x1x1 : Remainder graph18_45.1 u18_45_8x1x1 18 reps18_45 :=
    close reps18_45 [x1,x41,x26,x47,x12,x16,x18,x11,x14,x33,x35,x21,x31,x40,x42] [946151871716341401575525464670214, 943293395919368723737618455871668, 946151871716341401575525464670215, 943293468454917900615626636279987] sub18_45 (by decide +kernel)
  private theorem end18_45_8x1x2 : Remainder graph18_45.1 u18_45_8x1x2 18 reps18_45 :=
    close reps18_45 [x1,x47,x26,x41,x12,x16,x18,x11,x13,x31,x33,x35,x21,x48,x23,x38,x57,x25,x40] [943293395919368723737618455871669, 943293395919368723737618455871673, 943293395636026734765438736416952, 943293395919368723737618455871671] sub18_45 (by decide +kernel)
  private theorem end18_45_8x1 : Remainder graph18_45.1 u18_45_8x1 18 reps18_45 := by
    apply split_at [x0]
    have h : ends graph18_45.1 u18_45_8x1 [x0] = [u18_45_8x1x0,u18_45_8x1x1,u18_45_8x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_8x1x0,List.forall_mem_cons.mpr ⟨end18_45_8x1x1,List.forall_mem_cons.mpr ⟨end18_45_8x1x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_45_8x2x0 : Remainder graph18_45.1 u18_45_8x2x0 18 reps18_45 :=
    close reps18_45 [x2,x26,x34,x47,x13,x16,x18,x12,x14,x22,x25,x21,x23,x40,x42,x57,x35,x48] [946151871999683390547705184124929, 946151871999683390547705184124928, 946151871999683390547705184124930, 946151871999683390547705184124931] sub18_45 (by decide +kernel)
  private theorem end18_45_8x2x1 : Remainder graph18_45.1 u18_45_8x2x1 18 reps18_45 :=
    close reps18_45 [x1,x34,x26,x47,x13,x16,x18,x11,x14,x33,x35,x21,x31,x40,x42,x22,x38] [946151871999683390547705184124934, 943293395636026734765438736416948, 946151871999683390547705184124935, 943293468171575911643446916825267] sub18_45 (by decide +kernel)
  private theorem end18_45_8x2x2 : Remainder graph18_45.1 u18_45_8x2x2 18 reps18_45 :=
    close reps18_45 [x1,x47,x26,x34,x13,x16,x18,x11,x12,x38,x40,x42,x22,x48,x23,x31,x57,x25,x33] [943293395636026734765438736416949, 943293395636026734765438736416953, 943293395919368723737618455871672, 943293395636026734765438736416951] sub18_45 (by decide +kernel)
  private theorem end18_45_8x2 : Remainder graph18_45.1 u18_45_8x2 18 reps18_45 := by
    apply split_at [x0]
    have h : ends graph18_45.1 u18_45_8x2 [x0] = [u18_45_8x2x0,u18_45_8x2x1,u18_45_8x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_8x2x0,List.forall_mem_cons.mpr ⟨end18_45_8x2x1,List.forall_mem_cons.mpr ⟨end18_45_8x2x2,(by simp)⟩⟩⟩
  private theorem end18_45_8x3 : Remainder graph18_45.1 u18_45_8x3 18 reps18_45 :=
    close reps18_45 [x2,x0,x1,x26,x34,x41,x48,x14,x23,x31,x38,x57,x16,x25,x33,x40,x18] [946151871999683390547705184124933, 946151871999683390547705184124932, 946151871716341401575525464670212, 946151871716341401575525464670213] sub18_45 (by decide +kernel)
  theorem end18_45_8 : Remainder graph18_45.1 s18_45_8 18 reps18_45 := by
    apply split_at [x7]
    have h : ends graph18_45.1 s18_45_8 [x7] = [u18_45_8x0,u18_45_8x1,u18_45_8x2,u18_45_8x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_8x0,List.forall_mem_cons.mpr ⟨end18_45_8x1,List.forall_mem_cons.mpr ⟨end18_45_8x2,List.forall_mem_cons.mpr ⟨end18_45_8x3,(by simp)⟩⟩⟩⟩
  theorem end18_45_9 : Remainder graph18_45.1 s18_45_9 18 reps18_45 :=
    close reps18_45 [x1,x0,x2,x3,x4,x11,x21,x22,x24,x16,x33,x40,x46,x51,x18,x35,x42,x48,x53,x14,x31,x38,x45] [946151871999683390547705184125157, 946151871999683390547705184125158, 946151871716341401575525464670438, 946151871716341401575525464670437, 946151871716341401575525464670439, 946151871716341401575525464670440, 946151871999683390547705184125163, 943293395919368723737618455871693, 946151871999683390547705184125159, 946151871999683390547705184125160, 946151871716341401575525464670443, 943293395636026734765438736416973, 946151871999683390547705184125161, 946151871999683390547705184125162, 946151871716341401575525464670441, 946151871716341401575525464670442] sub18_45 (by decide +kernel)
  private theorem end18_45_10x0 : Remainder graph18_45.1 u18_45_10x0 18 reps18_45 :=
    close reps18_45 [x4,x3,x5,x11,x16,x18,x21,x22,x23,x24,x33,x35,x40,x46,x51,x42,x48,x53] [946151871999683390547705184125125, 946151871999683390547705184125126, 946151871999683390547705184125127, 946151871999683390547705184125128, 946151871999683390547705184125129, 946151871999683390547705184125130, 946151799464134213669697003716806, 946151799464134213669697003716805, 946151799464134213669697003716809, 943293468171575911643446916825290, 946151799464134213669697003716807, 943293468171575911643446916825288] sub18_45 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_45_10x1 : Remainder graph18_45.1 u18_45_10x1 18 reps18_45 :=
    close reps18_45 [x4,x2,x5,x11,x16,x18,x22,x21,x23,x24,x40,x42,x33,x46,x51,x35,x48,x53] [946151871716341401575525464670405, 946151871716341401575525464670406, 946151871716341401575525464670407, 946151871716341401575525464670408, 946151871716341401575525464670409, 946151871716341401575525464670410, 946151799180792224697517284262086, 946151799180792224697517284262085, 946151799180792224697517284262089, 943293468454917900615626636280010, 946151799180792224697517284262087, 943293468454917900615626636280008] sub18_45 (by decide +kernel)
  private theorem end18_45_10x2 : Remainder graph18_45.1 u18_45_10x2 18 reps18_45 :=
    close reps18_45 [x2,x3,x11,x16,x18,x23,x21,x22,x24,x46,x48,x33,x40,x51,x35,x42,x53] [946151871999683390547705184125131, 943293468171575911643446916825289, 946151871999683390547705184125132, 943293395919368723737618455871687, 943293468171575911643446916825286, 943293395919368723737618455871685, 946151871716341401575525464670412, 943293395636026734765438736416967, 946151871716341401575525464670411, 943293468454917900615626636280009, 943293395636026734765438736416965, 943293468454917900615626636280006] sub18_45 (by decide +kernel)
  private theorem end18_45_10x3 : Remainder graph18_45.1 u18_45_10x3 18 reps18_45 :=
    close reps18_45 [x2,x3,x11,x16,x18,x24,x21,x22,x23,x51,x53,x33,x40,x46,x35,x42,x48] [943293468171575911643446916825291, 943293395636026734765438736416969, 943293468171575911643446916825292, 943293468454917900615626636280007, 943293395636026734765438736416966, 943293468454917900615626636280005, 943293468454917900615626636280012, 943293468171575911643446916825287, 943293468454917900615626636280011, 943293395919368723737618455871689, 943293468171575911643446916825285, 943293395919368723737618455871686] sub18_45 (by decide +kernel)
  theorem end18_45_10 : Remainder graph18_45.1 s18_45_10 18 reps18_45 := by
    apply split_at [x0]
    have h : ends graph18_45.1 s18_45_10 [x0] = [u18_45_10x0,u18_45_10x1,u18_45_10x2,u18_45_10x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_10x0,List.forall_mem_cons.mpr ⟨end18_45_10x1,List.forall_mem_cons.mpr ⟨end18_45_10x2,List.forall_mem_cons.mpr ⟨end18_45_10x3,(by simp)⟩⟩⟩⟩
  private theorem end18_45_11x0 : Remainder graph18_45.1 u18_45_11x0 18 reps18_45 :=
    close reps18_45 [x2,x3,x4,x21,x23,x24,x16,x18,x12,x13,x14,x57,x40,x46,x51,x35,x42,x53,x30,x38,x39] [946151871999683390547705184125173, 946151871716341401575525464670444, 946151871999683390547705184125175, 946151871999683390547705184125174, 946151871999683390547705184125177, 946151871999683390547705184125176, 946151871999683390547705184125178, 943293395919368723737618455871724, 946151871716341401575525464670446, 946151871716341401575525464670445, 946151871716341401575525464670447, 943293395636026734765438736417014] sub18_45 (by decide +kernel)
  private theorem end18_45_11x1 : Remainder graph18_45.1 u18_45_11x1 18 reps18_45 :=
    close reps18_45 [x0,x3,x4,x11,x23,x24,x35,x12,x30,x31,x32,x57,x16,x40,x46,x51,x42] [946151871716341401575525464670448, 943293395636026734765438736417018, 943293395919368723737618455871730, 943293395636026734765438736417017] sub18_45 (by decide +kernel)
  private theorem end18_45_11x2 : Remainder graph18_45.1 u18_45_11x2 18 reps18_45 :=
    close reps18_45 [x0,x2,x3,x11,x21,x24,x46,x14,x31,x38,x45,x57,x16,x40,x51,x18,x35,x42,x53] [946151871999683390547705184125179, 943293395636026734765438736417013, 946151871716341401575525464670449, 943293395919368723737618455871726] sub18_45 (by decide +kernel)
  private theorem end18_45_11x3 : Remainder graph18_45.1 u18_45_11x3 18 reps18_45 :=
    close reps18_45 [x0,x2,x3,x11,x21,x23,x56,x57,x16,x40,x46,x60,x34,x41,x47,x18,x35,x42,x13,x30,x38] [943293395636026734765438736417015, 946151871999683390547705184125180, 943293395636026734765438736417019, 946151871999683390547705184125181, 946151871716341401575525464670450, 946151871716341401575525464670451, 943293395919368723737618455871728, 946151871716341401575525464670452, 943293395919368723737618455871727, 943293395636026734765438736417020, 943293395919368723737618455871729, 943293395919368723737618455871731] sub18_45 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_45_11 : Remainder graph18_45.1 s18_45_11 18 reps18_45 := by
    apply split_at [x1]
    have h : ends graph18_45.1 s18_45_11 [x1] = [u18_45_11x0,u18_45_11x1,u18_45_11x2,u18_45_11x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_11x0,List.forall_mem_cons.mpr ⟨end18_45_11x1,List.forall_mem_cons.mpr ⟨end18_45_11x2,List.forall_mem_cons.mpr ⟨end18_45_11x3,(by simp)⟩⟩⟩⟩
  private theorem end18_45_12x0 : Remainder graph18_45.1 u18_45_12x0 18 reps18_45 :=
    close reps18_45 [x25,x2,x3,x4,x21,x16,x18,x12,x13,x14,x40,x46,x35,x42,x48,x53,x30,x31,x38,x39,x45] [946151871716341401575525464670416, 946151871999683390547705184125149, 946151871999683390547705184125151, 946151871999683390547705184125150, 946151871999683390547705184125145, 946151871999683390547705184125146, 946151871999683390547705184125147, 946151871999683390547705184125148, 946151871716341401575525464670415, 946151871716341401575525464670414] sub18_45 (by decide +kernel)
  private theorem end18_45_12x1 : Remainder graph18_45.1 u18_45_12x1 18 reps18_45 :=
    close reps18_45 [x0,x3,x4,x25,x11,x24,x35,x12,x30,x31,x32,x16,x40,x46,x51,x18,x42,x48,x53] [946151871716341401575525464670419, 946151871716341401575525464670420, 946151871716341401575525464670417, 946151871716341401575525464670418, 946151871999683390547705184125152, 943293395636026734765438736416964, 943293395919368723737618455871680, 943293468454917900615626636279998] sub18_45 (by decide +kernel)
  private theorem end18_45_12x2 : Remainder graph18_45.1 u18_45_12x2 18 reps18_45 :=
    close reps18_45 [x25,x0,x2,x3,x11,x21,x56,x16,x40,x46,x60,x34,x41,x47,x18,x35,x42,x48,x13,x14,x30,x31,x38] [946151871999683390547705184125155, 946151871999683390547705184125156, 946151871716341401575525464670424, 946151871716341401575525464670423, 943293468454917900615626636279997, 943293395919368723737618455871679, 946151871716341401575525464670421, 946151871716341401575525464670422, 946151871999683390547705184125153, 946151871999683390547705184125154] sub18_45 (by decide +kernel)
  theorem end18_45_12 : Remainder graph18_45.1 s18_45_12 18 reps18_45 := by
    apply split_at [x1]
    have h : ends graph18_45.1 s18_45_12 [x1] = [u18_45_12x0,u18_45_12x1,u18_45_12x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_12x0,List.forall_mem_cons.mpr ⟨end18_45_12x1,List.forall_mem_cons.mpr ⟨end18_45_12x2,(by simp)⟩⟩⟩
  private theorem end18_45_13x0 : Remainder graph18_45.1 u18_45_13x0 18 reps18_45 :=
    close reps18_45 [x4,x3,x5,x11,x16,x18,x13,x14,x21,x25,x23,x24,x35,x30,x31,x32,x40,x46,x51,x42,x48,x53] [946151871999683390547705184125121, 946151871999683390547705184125122, 943293468171575911643446916825282, 946151799464134213669697003716801] sub18_45 (by decide +kernel)
  private theorem end18_45_13x1 : Remainder graph18_45.1 u18_45_13x1 18 reps18_45 :=
    close reps18_45 [x4,x2,x5,x11,x16,x18,x12,x14,x25,x21,x23,x24,x40,x42,x30,x38,x35,x48,x53] [946151871716341401575525464670394, 946151871716341401575525464670395, 946151799180792224697517284262074, 943293468454917900615626636279995] sub18_45 (by decide +kernel)
  private theorem end18_45_13x2 : Remainder graph18_45.1 u18_45_13x2 18 reps18_45 :=
    close reps18_45 [x2,x3,x5,x11,x16,x18,x12,x13,x23,x25,x21,x24,x46,x48,x31,x38,x40,x51,x35,x42] [943293395919368723737618455871674, 946151871999683390547705184125123, 943293395636026734765438736416961, 946151871716341401575525464670396] sub18_45 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_45_13x3 : Remainder graph18_45.1 u18_45_13x3 18 reps18_45 :=
    close reps18_45 [x2,x3,x4,x11,x16,x18,x12,x13,x24,x25,x21,x23,x51,x53,x32,x39,x40,x46,x35,x42] [943293468454917900615626636279994, 943293468171575911643446916825283, 943293468171575911643446916825281, 943293468454917900615626636279996] sub18_45 (by decide +kernel)
  theorem end18_45_13 : Remainder graph18_45.1 s18_45_13 18 reps18_45 := by
    apply split_at [x0]
    have h : ends graph18_45.1 s18_45_13 [x0] = [u18_45_13x0,u18_45_13x1,u18_45_13x2,u18_45_13x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_45_13x0,List.forall_mem_cons.mpr ⟨end18_45_13x1,List.forall_mem_cons.mpr ⟨end18_45_13x2,List.forall_mem_cons.mpr ⟨end18_45_13x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_45_0 : Remainder graph18_45.1 s18_45_14 18 reps18_45 := by
    apply branch18_45_0
    unfold kids18_45_0
    exact List.forall_mem_cons.mpr ⟨end18_45_0,List.forall_mem_cons.mpr ⟨end18_45_1,List.forall_mem_cons.mpr ⟨end18_45_2,List.forall_mem_cons.mpr ⟨end18_45_3,List.forall_mem_cons.mpr ⟨end18_45_4,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_45_1 : Remainder graph18_45.1 s18_45_15 18 reps18_45 := by
    apply branch18_45_1
    unfold kids18_45_1
    exact List.forall_mem_cons.mpr ⟨end18_45_5,List.forall_mem_cons.mpr ⟨end18_45_6,List.forall_mem_cons.mpr ⟨end18_45_7,List.forall_mem_cons.mpr ⟨end18_45_8,(by simp)⟩⟩⟩⟩
  private theorem joined18_45_2 : Remainder graph18_45.1 s18_45_16 18 reps18_45 := by
    apply branch18_45_2
    unfold kids18_45_2
    exact List.forall_mem_cons.mpr ⟨end18_45_9,List.forall_mem_cons.mpr ⟨end18_45_10,(by simp)⟩⟩
  private theorem joined18_45_3 : Remainder graph18_45.1 s18_45_17 18 reps18_45 := by
    apply branch18_45_3
    unfold kids18_45_3
    exact List.forall_mem_cons.mpr ⟨end18_45_11,List.forall_mem_cons.mpr ⟨end18_45_12,List.forall_mem_cons.mpr ⟨end18_45_13,(by simp)⟩⟩⟩
  private theorem joined18_45_4 : Remainder graph18_45.1 s18_45_18 18 reps18_45 := by
    apply branch18_45_4
    unfold kids18_45_4
    exact List.forall_mem_cons.mpr ⟨joined18_45_0,List.forall_mem_cons.mpr ⟨joined18_45_1,List.forall_mem_cons.mpr ⟨joined18_45_2,List.forall_mem_cons.mpr ⟨joined18_45_3,(by simp)⟩⟩⟩⟩
end
theorem checked18_45 : Pack.Checked graph18_45.1 18 reps18_45 :=
  Orchard.Stage.finish joined18_45_4
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_45LLLL : passes 18 ((((reps18_45.take 127).take 63).take 31).take 15) = true := by decide +kernel
  private theorem good18_45LLLR : passes 18 ((((reps18_45.take 127).take 63).take 31).drop 15) = true := by decide +kernel
  private theorem good18_45LLL : passes 18 (((reps18_45.take 127).take 63).take 31) = true := divide 15 good18_45LLLL good18_45LLLR
  private theorem good18_45LLRL : passes 18 ((((reps18_45.take 127).take 63).drop 31).take 16) = true := by decide +kernel
  private theorem good18_45LLRR : passes 18 ((((reps18_45.take 127).take 63).drop 31).drop 16) = true := by decide +kernel
  private theorem good18_45LLR : passes 18 (((reps18_45.take 127).take 63).drop 31) = true := divide 16 good18_45LLRL good18_45LLRR
  private theorem good18_45LL : passes 18 ((reps18_45.take 127).take 63) = true := divide 31 good18_45LLL good18_45LLR
  private theorem good18_45LRLL : passes 18 ((((reps18_45.take 127).drop 63).take 32).take 16) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_45LRLR : passes 18 ((((reps18_45.take 127).drop 63).take 32).drop 16) = true := by decide +kernel
  private theorem good18_45LRL : passes 18 (((reps18_45.take 127).drop 63).take 32) = true := divide 16 good18_45LRLL good18_45LRLR
  private theorem good18_45LRRL : passes 18 ((((reps18_45.take 127).drop 63).drop 32).take 16) = true := by decide +kernel
  private theorem good18_45LRRR : passes 18 ((((reps18_45.take 127).drop 63).drop 32).drop 16) = true := by decide +kernel
  private theorem good18_45LRR : passes 18 (((reps18_45.take 127).drop 63).drop 32) = true := divide 16 good18_45LRRL good18_45LRRR
  private theorem good18_45LR : passes 18 ((reps18_45.take 127).drop 63) = true := divide 32 good18_45LRL good18_45LRR
  private theorem good18_45L : passes 18 (reps18_45.take 127) = true := divide 63 good18_45LL good18_45LR
  private theorem good18_45RLLL : passes 18 ((((reps18_45.drop 127).take 63).take 31).take 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_45RLLR : passes 18 ((((reps18_45.drop 127).take 63).take 31).drop 15) = true := by decide +kernel
  private theorem good18_45RLL : passes 18 (((reps18_45.drop 127).take 63).take 31) = true := divide 15 good18_45RLLL good18_45RLLR
  private theorem good18_45RLRL : passes 18 ((((reps18_45.drop 127).take 63).drop 31).take 16) = true := by decide +kernel
  private theorem good18_45RLRR : passes 18 ((((reps18_45.drop 127).take 63).drop 31).drop 16) = true := by decide +kernel
  private theorem good18_45RLR : passes 18 (((reps18_45.drop 127).take 63).drop 31) = true := divide 16 good18_45RLRL good18_45RLRR
  private theorem good18_45RL : passes 18 ((reps18_45.drop 127).take 63) = true := divide 31 good18_45RLL good18_45RLR
  private theorem good18_45RRLL : passes 18 ((((reps18_45.drop 127).drop 63).take 32).take 16) = true := by decide +kernel
  private theorem good18_45RRLR : passes 18 ((((reps18_45.drop 127).drop 63).take 32).drop 16) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_45RRL : passes 18 (((reps18_45.drop 127).drop 63).take 32) = true := divide 16 good18_45RRLL good18_45RRLR
  private theorem good18_45RRRL : passes 18 ((((reps18_45.drop 127).drop 63).drop 32).take 16) = true := by decide +kernel
  private theorem good18_45RRRR : passes 18 ((((reps18_45.drop 127).drop 63).drop 32).drop 16) = true := by decide +kernel
  private theorem good18_45RRR : passes 18 (((reps18_45.drop 127).drop 63).drop 32) = true := divide 16 good18_45RRRL good18_45RRRR
  private theorem good18_45RR : passes 18 ((reps18_45.drop 127).drop 63) = true := divide 32 good18_45RRL good18_45RRR
  private theorem good18_45R : passes 18 (reps18_45.drop 127) = true := divide 63 good18_45RL good18_45RR
  private theorem good18_45 : passes 18 reps18_45 = true := divide 127 good18_45L good18_45R
end
theorem valid18_45 : ∀ k ∈ reps18_45, Packing (Keys.row 18 k) := sound good18_45
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_45 : List Nat := [0x8ab79a57856a48936735934b27b24623816914712506804502a013,0x8ab78959a56746837b35834927a24b23616914712506a045028013]
def set18_45_0 : List Pair := (Classify.Pack.Term.reps18_45.drop 0).zip [.s 0x200050002000000070007031200060004016a106201060092020200060162016a031c,.s 0x200090002000000070007120300060002016a016201060202019200061162016a031c,.a 0xb2a34a065791347716236248380425f45100123512350 0x2004012a 1 [0x310082020c0c00004569,0x308081000278b,0x308081000289a],.s 0x2020000000001020400000200000c00e201440112014401060200010600f0036c0205,.a 0xb2a34a065791637714266358480523f51200132413240 0x60020246 1 [0x1410001459,0x14402020181000378b,0x240000189a],.s 0x2000c0000001100110002010a1012000202021064060000300002000901610180061f,.s 0x42000c2010001021050106000612120006034210600005020100280911000101520514,.s 0x460000200c2108004103001060000000000061000801090618001c0514106000180602]
def set18_45_8 : List Pair := (Classify.Pack.Term.reps18_45.drop 8).zip [.s 0x400020000100005050800000022000203011045040102080110001100290190062c,.a 0xb2a34a065891635802366257471523f24100134513450 0xa0080000 2 [0x743019180c050003489,0x180000178b,0x943000179a],.s 0x4200032010001021010102010203000006014300e000251090012009050069114a0730,.s 0x30406001000240003090c00060030000400e204020044033000020805024512941105,.s 0x60406001000010c06001000600030000402e200080100010402040a05046812940034,.a 0xb2a34a065891345804234617271536f62500123512350 0xa0080000 4 [0x30501b1002830003689,0x2a040080000278b,0xd140504000279a],.s 0x300030003000300020300000c01800064001e01520094000a01000100010c0008,.s 0x60006000902080043004000100012000603e0105102040901023006050c401248023a]
def set18_45_16 : List Pair := (Classify.Pack.Term.reps18_45.drop 16).zip [.s 0x500050003020100060048001400120003012210490250030903f00205004012440314,.s 0x1200030012004000050007030000060904005601f010060096021200000202012c0414,.s 0xa000a0012000100400007120000060904005402f40104120600140c0012020128061f,.s 0x4080000040401480014004e05700000000002032000020000080014065502480040060b,.s 0xa020a000c00050065000e004610000012008300e100000601003c0300169101020232,.s 0x300020000000d010c043100010008030100900621009000350001022004940356,.a 0xb2a37a065891538802677142561235f23400134513450 0x80060000 11 [0x14600e281210060605420005469,0x3020400000248b,0x28402c1000279a],.s 0x850100100000011100000800080001000300060204111000ce00110128008a0a36]
def set18_45_24 : List Pair := (Classify.Pack.Term.reps18_45.drop 24).zip [.s 0x100110023042405240c24062400000010018310040000007800080911000105960002,.a 0xb2a37a065891438802677152461234f23500134513450 0xa0060000 1 [0x8040380000248b,0x2c40230805c30003569,0x481000179a],.s 0x104000600030000000003000059000c02800141000000980a0c0300000406180108,.s 0x2020602000002010300020012000601020164087a03060002012400180070019a0b1c,.s 0xa0000008200a405240c06001600020c02000302600001020005220000000140920137,.s 0x80006008200a005240c000010002e0c0002000808020102010c220009006141040334,.a 0xb2a37a065791534714828053661245f52300132413240 0x40040000 1 [0x1400001679,0x80000189a],.s 0x3050900090602005300210020001405840850010200560c14083005000400119e0407]
def set18_45_32 : List Pair := (Classify.Pack.Term.reps18_45.drop 32).zip [.s 0x10000001410604050000200024000200100082001000010001002e0911111011900035,.s 0x2000050003000401000006000601280002100200640140000c090c1011001800960101,.s 0x2000000220c240624042405200028001002c000040a08002108020011100014920c38,.a 0xb2a38a065891635802677152362534f24100134513450 0x60080000 4 [0x1c10380000247b,0x185024402830003489,0x3440283000279a],.s 0x900000082002205a00c0a000200820c03000318600001000100e20000000106000024,.s 0x3000000090000004900000003000005420110002405500506000a0500000200120514,.s 0xa02030082008202130a0000030c2200a8002001fc05020110010a0000012a1020031f,.s 0x2020010000200110200050000240882004a00080d0800120920001200900154040f]
def set18_45_40 : List Pair := (Classify.Pack.Term.reps18_45.drop 40).zip [.s 0x12020002020040000600060101000600640140015010060002020409060368006a011f,.s 0x40003009200100900008101220a0009040800016a00000120019a09060362005a091c,.s 0x4009000000a0400150284052408000a00028302400c0800110930090502f140060814,.s 0x5000002040004000d020605500010002202c10248054100100112010502d010420234,.s 0xa060c0080008200010a00000a00280c2200a100d802051800110000000900405a0200,.s 0x104030603820a000011008201220a000100000809f205600128000e0048004001040b1b,.s 0x2000200100012018006000a00002401e2004a00000c1200000904000000781110080b,.a 0xb2a38a065791435713828054661523f52400123412340 0x40040000 1 [0x1400001679,0xc0000189a]]
def set18_45_48 : List Pair := (Classify.Pack.Term.reps18_45.drop 48).zip [.s 0x201000900000002010000020001000600020852004a0152080a01060118004000ba041a,.s 0x2040900020600000200220023001201c00812006a01000800103a0018003a08360605,.s 0x1000100160020000000000030300000020001200200906002a010c001811320110081e,.s 0x1001001230424052406240c2400000011008308050000000105de0918003000100002,.s 0x50004000400060000000000030209010100010134000002080102002d,.s 0x1100000800000e09000000000003020001020400050130000006010018000d,.s 0x5000400040005000000000101000100030209003500000209001d0102,.s 0x501000013004202070007031200060800006a12640144019600200942002800780304]
def set18_45_56 : List Pair := (Classify.Pack.Term.reps18_45.drop 56).zip [.s 0x100000103040020040e0112000000000202022901010658090a00410039014e002a,.a 0xb2a34a0859914378234571524f4601613250123512350 0xc0000000 6 [0x180000167a,0xb040370603b080260814c00005689,0x1640000178b],.s 0x301080005006104040002000000000041020900490008013a054100000142002e,.s 0x30002000a030800400009003100010008024804b8020000b00a09050500790485010b,.s 0x50503010405000024040200700012000302030a610545002109f2004800010000002a,.s 0x90500001400450000000a00441200000511430c200900021103d80900000001060100,.s 0x303010104000001010000014001000000006204180141003900280305007801580305,.s 0x3110003002200060006000200060002014e026e082203040026090001000032000c]
def set18_45_64 : List Pair := (Classify.Pack.Term.reps18_45.drop 64).zip [.a 0xb2a37a085691436823677152460412f45300132513250 0xc0020000 1 [0x600c094100d810003589,0x210801e080e40000379a],.s 0x60002000004030002002200a302060004016000380100000010980080003800020557,.s 0x10001001150000030103040000003200000922040901180a3109200005007808581237,.s 0x20006200020000012014010000000005400006101a0000010000321100006810240306,.a 0xb2a37a08579173882567f724046013615230123512350 0x60040000 8 [0x18303020002459,0xc0000148b,0x1c1000169a],.s 0x50010008000400081090001100c00000600401000080003b201060c060160086c0102,.s 0x1000100123000003200f02000000000524001a00240128093211080006007810700e03,.s 0x12000000400024032106000606000200220062004900090821092009000000010c0003]
def set18_45_72 : List Pair := (Classify.Pack.Term.reps18_45.drop 72).zip [.s 0x200000520048409050904002400120400034318040025080509360588014941021030,.s 0x60024004400000903000a00000048000000420024000508000a220900010000120000,.s 0x1010205040003050201280001002000040105006002610894023a00450178009d2859,.s 0x900000000000000110000000204000000000102240005110100300000010101100027,.s 0x3000000000001000000000004000800000323001002110310000600000201001c0326,.a 0xb2a38a085691435827457153660412f42300132513250 0x40080257 4 [0x80000147b,0x1030001689],.a 0xb2a38a085691534827457163560423f41200132513250 0x40000257 3 [0xc0000147b,0xa081c00002689,0xc0000179a],.s 0x1100850030000109000882090211080203080200000201083001ec0a810031040a022e]
def set18_45_80 : List Pair := (Classify.Pack.Term.reps18_45.drop 80).zip [.s 0x2000200030003000100000200000400000075000200b50602000101000290007d,.s 0x30084012000000a000882000208000200080206e10048001009000a84005105520025,.a 0xb2a38a0856916348246760423f4510712350132513250 0x4002013b 1 [0x20c0a08080000379a],.a 0xb2a38a0856914368246760412f4530715230132513250 0x20020468 1 [0x2040c0000279a],.s 0x32100220012019104820a0002060526005800040012002209240a8001101010085d,.a 0xb2a38a08579143782746f716060523512340132413240 0x20040000 2 [0x800001589],.s 0x10001000050304000000000300003200000020040909080a3011100005006000480a07,.s 0x500000000000000020000001800100000020300110201000100300000001002060222]
def set18_45_88 : List Pair := (Classify.Pack.Term.reps18_45.drop 88).zip [.s 0x300000000000000010000010200020000010300300018001001120000001001060225,.s 0x300000000000000040000000201140000030200300014001001040000020000160121,.s 0x20022000a00000052000000000000140a0072001a0500040001001400002200020201,.a 0xb2a38a08599163782756f715060423413520123512350 0x2000012b 2 [0xc0000167a],.a 0xb2a38a08599163782756f715060423412530132513250 0x8000013b 6 [0x50807820340000347b,0x1218190805820300000467a],.s 0x200063092100200482050400300202030000140225101404240a880120008a0c28,.a 0xb2a38a08599163782657f712060435451230132513250 0x80020000 6 [0x60804820200000347b,0x6840581000267a],.s 0x2000200030003000100000001000400000070000200b006020001000100940179]
def set18_45_96 : List Pair := (Classify.Pack.Term.reps18_45.drop 96).zip [.s 0x5080004051400c1048e01c200060203030208240100021400ce068101690106030c,.a 0xb2a38a0859916348245660423f4510712350132513250 0x14000013b 6 [0x390600090805520806840000447b,0x1cc5015288059f0c0a021006241000567a],.a 0xb2a38a0859914368264560415f4230712350132513250 0xa000013b 6 [0x182011040200000347b,0x603035080400000367a],.s 0x20902070401030a019004810240020a016a00d211800150100609b803e6007221560655,.s 0x60004000c028104840044000502000049040900020a010014038002014001027a,.a 0xb2a38a0859916348264560435f4120715230132513250 0x60020468 3 [0x200000147b,0x20203410080000367a],.a 0xb2a38a0859914368245660412f4530715230132513250 0x80000468 6 [0x3820400000247b,0x68405c1000267a],.s 0x900000055044200020500020100030000000500010172060904480006010a]
def set18_45_104 : List Pair := (Classify.Pack.Term.reps18_45.drop 104).zip [.s 0x9010708020020006005000106001c0009033000010124200409d40048001900921207,.s 0x14420000000000501082012001c2000030000000220020511120048007900020133,.s 0x101000000000501000104002001000000000002600221000e004800790002171d,.s 0x9000c0000001001d00000011211100401020000010004000101cc0009004904980323,.s 0xa0004000d000800d1000800540134061000310010000406010064030902300894002c,.s 0x601000020000300010801024000040310000811120848010201b80040002a103c065f,.s 0x1100100100000000010001000008000004000008000000003a00060152006c0006,.s 0x601100040000500210410005200020611033012110a49000108b8094100010144042f]
def set18_45_112 : List Pair := (Classify.Pack.Term.reps18_45.drop 112).zip [.s 0x60002000400050024040c004400160409023b121101000300089003340015180c0211,.s 0x6040202000002000103510002002e0014006e10120300011200060048014200ba0507,.s 0x8080a000200a00021000a0004002000090202001002010300002a0024021414b40626,.s 0x200000301000100000004010001080021000000000201022008740024003c2024062e,.s 0x60000000800000000031102710224002405520000000605200012030001180100000b,.a 0xb2348a06258052720146f034167195793451354935491 0x20000000 2 [0xc00001368],.a 0xb2348a06258052720146f034161579593741374937491 0x20000125 6 [0xc000017ab,0x80000189a],.s 0x20400060008000203030252023000220044057010120306040000220048005001940909]
def set18_45_120 : List Pair := (Classify.Pack.Term.reps18_45.drop 120).zip [.a 0xb2348a06258052620147f034171695693451354935491 0x20000000 2 [0xc00001378],.a 0xb2348a06258052620147f034171596593641364936491 0x60000000 6 [0x20000017ab,0x202010102c0000389a],.s 0x6000000010000000503140174011002210021000000000225005602000318000a0c00,.a 0xb2348a062580527240616457991534f57301304730471 0x6004013a 2 [0x2430001368,0x240000189a],.a 0xb2348a062580527240616457971534f59301304930491 0x8008013a 12 [0x482020000027ab,0x4860602000289a],.s 0x20000000000000500000c011401320220002000000305022000220009036901060604,.s 0x204000c0003001400d5054200140020022b0048120001040220041605480348010a0923,.s 0x904000c0001002400600142002401300203010012000260020500140000027801060a0b]
def set18_45_128 : List Pair := (Classify.Pack.Term.reps18_45.drop 128).zip [.s 0x200000006000000010008010c000c00200020000002000005080200090361000a0018,.a 0xb2348a062580526240717469561593f53401304930491 0x20080000 2 [0xc00001378],.a 0xb2348a062580526240717459661534f59301304930491 0x600c0000 6 [0x24000017ab,0x14402c3000289a],.s 0x200000004000201040108030a000000000008010800060000022c0504033d,.s 0x90144200b210010400006201601140205120300100060012103d00009033508280108,.s 0xa000000100041004400060002080a0042121202600900001203000506024001600414,.s 0x30012014209000000000108080130000001040014040e001800040048010e0246,.s 0xa020a0200004000420006010201020842120000e10005100103200c44127131320523]
def set18_45_136 : List Pair := (Classify.Pack.Term.reps18_45.drop 136).zip [.s 0x50044200400400006000a20d200122803000302630100000013c00941000011580006,.s 0xa00040800000000410006011100020000120000c20004200008000040000800220058,.s 0x60101040a0401004200220040000200460012206a0104042201200540003208340258,.s 0x3004a00020000000304020006000001720442000601000408054201180042,.s 0x102000a0009014100000300000a01200000015800000038000c050005180004020a,.a 0xb2438a062891437805477162562345f51300123412340 0xa0040000 2 [0x3c0000159a,0x2440240c0d420280406c00005689,0x20200017ab],.a 0xb2438a062891736805677234561425f51300123412340 0x20040000 1 [0xc00001489],.s 0x1422000010120010000010220000002000001200016042801000048007a0038001e]
def set18_45_144 : List Pair := (Classify.Pack.Term.reps18_45.drop 144).zip [.s 0x402020400010100000321004800000000080000060022000c0048011810180002,.s 0xa014b20080001205a00020002000a0440100000f00400103000002148050800b40003,.s 0x1000100000001000000010100010000000000000a005a000a0006005a00720606,.s 0x101000101040100000009002101000000000002600221000b0044007900012228,.a 0xb2438a025891537806277145661234f23500134513450 0x1200a0000 11 [0x5b8701e018084850003489,0x1e8600551402e44000369a,0x7a02018c040568000037ab],.s 0x110010000a1001000001000000080000000004180000340006000604600152000a,.s 0x80008004a020a00000000000c00200000000204000c0000020508006a01060056,.s 0x8000c001000040143000c09c020000207120000130800011500140130013500240201]
def set18_45_152 : List Pair := (Classify.Pack.Term.reps18_45.drop 152).zip [.s 0x800000000024a01290000000200060002000001700506010001200508006a003c0542,.s 0x6060600090002011a00a00320042400240090010a05040412002c00000512013e040a,.a 0xb2438a06258052720136f034161579593741374937491 0x40020125 2 [0x6101010002468,0xc0000189a],.s 0x200000000000901110000030301200020000000200500003000200008056800000c58,.a 0xb2438a06258052620137f034171695693451354935491 0x60040000 2 [0x34302420002478,0xc000017ab,0x1c1000189a],.s 0x20000000a0008010800000101002000200000010800020806010600080562003e005c,.s 0x10000a00000048200800030002000a20121112016005000400019605060460016a0506,.s 0x110000000080109022200000501000c210000000100000a2078082000440542003c0201]
def set18_45_160 : List Pair := (Classify.Pack.Term.reps18_45.drop 160).zip [.s 0x14060900000020004300870022010a2016128200620900010641d20502001201560d48,.s 0x4060300030002020400810122010c00040090012e0000012043d800040372031c094b,.s 0x2000003010001000400000113022800200000020000040016021400040272003c004a,.a 0xb2438a06258042720136f035157194734961394639461 0x40060124 6 [0xc000017ab,0x102000189a],.s 0x20012018a000800000803030101221022010000c00018040a0092000604fa11720507,.s 0x10001200090081004708060801000e340a020000c6200009060128050603e012600112,.a 0xb2438a06258042620137f035171694634951394539451 0x20040000 2 [0x800001578],.a 0xb2438a06258042620137f035156194634791394739471 0xa0040000 42 [0x20402c000027ab,0xa080d41000289a]]
def set18_45_168 : List Pair := (Classify.Pack.Term.reps18_45.drop 168).zip [.s 0x90002000200000044080402010000000502010800026a0205006806060224,.s 0x12000200020000080000060000000004270a0001040a000000020c06060207,.s 0x2040005000402040000000000120209010100010926001002100000003d,.s 0x504050502010300070144014000120003002020320160013106da002d02390424141b,.s 0x202000000030002010000000000000000600004010400040108000c004400420116010d,.s 0x40006001100090801014300120006000402c600020914010a200a0004057200220346,.s 0x810000a0103013109450906102202002002020001cc09140814021e004620d0046a0451,.a 0xb2834a062580436012355619462479f23701394739471 0x80040000 7 [0x80c0c0400c10003578,0xc000017ab,0x181000189a]]
def set18_45_176 : List Pair := (Classify.Pack.Term.reps18_45.drop 176).zip [.s 0x40000000c0008001d0448012c000000000001080100010a0401400209006900180328,.s 0x800000004001400710408010400000000000204400004023000000509027000060336,.a 0xb2834a062580537013243625961579f57401274927491 0x400e0000 2 [0xc50001468,0x40818000027ab,0x618142000289a],.s 0x100231100010511050000000001000102101a08520228002a000601780256030f,.s 0xa00030210016303440805120000060042013400da00160300003a0c4201121056000b,.s 0x3010a030c0044010500050000000001280429006002290a0d0544024100192128,.a 0xb2834a082691436835466057172345f51200132413240 0xe0060000 14 [0x2081019c0000259a,0x1f02006c400903028c10004789,0x6c40160300027ab],.s 0x501200542091401440114055000120003070108140665082405fc0c41015005161012]
def set18_45_184 : List Pair := (Classify.Pack.Term.reps18_45.drop 184).zip [.a 0xb2834a0826916378365771246f6051514230132413240 0xa0000567 7 [0x2440200c0b42010040480000559a,0x1104080000027ab],.s 0x2200870000030904200502001400221200100208e00029042909260005024000181039,.s 0x2000000000c0304003a0309022900000208030911020321021000000427,.s 0x10000000000904000a00020006031900000300020801000904003500000135,.s 0x2000000000202020100020022003200000102011009000122013900000021,.s 0x800010900040c020082014e0104100c0206520000020221010105280031093d06ac0415,.a 0xb2347a025791537716828063562534f24100134513450 0xe0060136 7 [0x6450220401fc30003489,0x34100ac0000269a,0xc0100e4000028ab],.s 0x2000c0402000400020006005a111c020000030022020402040b0002201284283c0422]
def set18_45_192 : List Pair := (Classify.Pack.Term.reps18_45.drop 192).zip [.s 0x2000200040000000000160024020202290000030003000000001500240c0c0612,.s 0x10000002040000010200280a000000022a0201020005200925003c00000730,.s 0x100000000200000904020a0006000004090100020103200a00003c00000523,.s 0xa0000000a0209000200000004000000320402012506000503002100000220,.s 0x100801092000e2004109040906083003000203181502642024048a01250081003c1c31,.s 0xc090501010040012001420112212200030102002105480259018000110039000c090a,.s 0x60500000300010005004c02220022000a0281020400090051003c0001001824000036,.k]
def set18_45_200 : List Pair := (Classify.Pack.Term.reps18_45.drop 200).zip [.s 0xa00090004010100400008010a220000060008068003411010004800000039200c0626,.s 0x60500000100030003035000220022000602a300020060012407160201011824001004,.a 0xb2734914368062471546f4501612a5f52300132a132a0 0x361850000 358228 [0x398c3a001112f72dc82133d1ff5420c38398e0115ea8836010d1cd9db4208048b1841087e817fc310db1c87c30c7e817f82148b52cc030804da9e030404f2ca4204056ee64104034af8030000fce4020002bbaa410011378,0x1c7962082110b1162c115bf43514110229cc0810e212265020d7b847e83107e817fc214ba09bbc30c048d6e430801eb900208087f2a01080472024304006d96020406e1ce01040e589,0x38398e4210d9f431420c7e817fc3103e033e830c01847a0308010b9e4208017b56030401055242040879a,0xd2d7d4c012e491b1800c7a1897c10df49d6c41080287760008d2d7d48110e0e638420c6e3ea80208054d62410402b2a0020402783a000402c418410002a260020002bbaa40000e8ab],.s 0x605000000010200000048022100210009028401040044002000890301000224080559,.s 0x405000002010000050005004401220003000202180041222000ac008003000028061d,.s 0x40006000c002600000000022306020300020000020005021800000507,.s 0x2000000010002000000000302010a002001080022000001180104000400d2001c0b4e,.s 0x20012021100330002000201000824103001060022000001360004000601f00052000a]
def set18_45_208 : List Pair := (Classify.Pack.Term.reps18_45.drop 208).zip [.a 0xb2347a062571526201481364993568f64500345834580 0xa0080000 7 [0xdc30001378,0x90201f040880000379a],.s 0x6040401010004001101400444010004080021222001000025006202500031098a1121,.a 0xb2347a062571582240616458991435f48300135813580 0xe0080000 7 [0x4c6019c503944027c30004367,0x4c1000179a,0xdc000018ab],.a 0xb2347a062571283240686913493548f45100135813580 0xa0060000 7 [0x3430200800c10003567,0x60402c0000279a],.s 0x1100103000500000000010000300108110000001241003000280050030900000606,.s 0x3000300000000010200040122002a011000000308007001060005024105100d32,.a 0xb2347a062571526280418469591634f63500134513450 0x120020000 1 [0x2d14047c4025f0c07042005704015800006378,0x1580000179a,0x160000018ab],.s 0x2040403000300000108006e00100240000500000115000d2908005503450c10043a]
def set18_45_216 : List Pair := (Classify.Pack.Term.reps18_45.drop 216).zip [.s 0x50000040200000044001000120005024500000101000104600300000405140026,.s 0x600061400010003122106410082012e10640082000200060512001c000804121002094c,.s 0xa00090001004b004a01010002000404202022010a0540103000240408052000ac045b,.s 0x9000300400011000000000108010200000144000a057000200502001000400854,.s 0x10200020101000002000000002a01100000000c0108005a00200052002001540658,.s 0x301030003000800000100052401100000000a0542003601280008002801060440,.s 0x200000100000900050006010000020002020001c2002406040312000405ea0302005e,.s 0x1200030003100500000009032810100000000c0114060c020a0002000003660640]
def set18_45_224 : List Pair := (Classify.Pack.Term.reps18_45.drop 224).zip [.s 0x20011000000091001010000010440010812290120002302b40463030501e802990324,.a 0xb2437a062571426280318934691645f63500153415340 0x120020000 7 [0x920c0128202210404d800004578,0x490201230404a00000379a],.s 0x120104000100010000000810080020101000000304001000040001002500130a72,.s 0x800090012000404440006081410020001220200230801010501600000022c0ad40023,.s 0x1000090009048100460900000008122003000100470111180902e60505004c05d20801,.s 0x6000800060004000000000000030c080a010606000a000000050002360301,.s 0x60008000600040000000000000324080a010606000a0000000500021e0301,.s 0x101020500610506010000000000040102210405001401720409003813120612]
def set18_45_232 : List Pair := (Classify.Pack.Term.reps18_45.drop 232).zip [.s 0x1000205004905060100000000000401021104050024015a040900380b0a0612,.s 0x30014031105060006000000000000002d05000019040e0000020105000801,.s 0x30014032105020006000000000000002d0500002904260000020105001031,.s 0x104000400050005001500000000020100000003061000310000021904050a11,.s 0x60000004000210002045200110a000342000a20220606001201000900001208880404,.s 0x1030002000001120010056203040204007a00000648006a050c024000080138085b,.s 0x20000000202020002000400110014025600760022010203000000000600d801740307,.s 0x402000012000100040046010900080034010222000a06010202040a0403f2000a005f]
def set18_45_240 : List Pair := (Classify.Pack.Term.reps18_45.drop 240).zip [.s 0x30204000000090108054a000402400111000007150019211a0059020800000239,.s 0x400003020022010004010201060008204000020011020800380888005512c02132022a,.s 0x4010500050500000500000160001e01000302220100280050009a0011020001d40203,.a 0xb2347a062791634715366258450483f41200132813280 0xc000013b 1 [0x401000159a,0x210c05a0813820003789,0x68100018ab],.s 0x3021101000000080400080002004503490000031502102064094100211108053b,.s 0x6000804010602000800430022011001520022200805400806011200580008093e0e52,.a 0xb2437a062791736745868052361425f51300123412340 0x400a0346 7 [0x4080408180000359a,0x8280c400028ab],.s 0xa00060202004800080002011100420140200010d60600000a010405480502018c0213]
def set18_45_248 : List Pair := (Classify.Pack.Term.reps18_45.drop 248).zip [.s 0xa01090209004b00020000050200040000007a00420042012e014009020020085b,.s 0x200090000016300030000010200040000017a050a004001100510010800060c53,.s 0x100002022000c20a000a0600090040012a0212000c030408060000004600ca085e064d,.s 0x2000000000100000000060000000a0002020000c1020000000014000500c9010c0200,.k,.s 0xf02110401040000000812101a01410000002300501014014408500124110e0014]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_45_0 : good 18 openCases18_45 set18_45_0 = true := by decide +kernel
  private theorem pass18_45_8 : good 18 openCases18_45 set18_45_8 = true := by decide +kernel
  private theorem pass18_45_16 : good 18 openCases18_45 set18_45_16 = true := by decide +kernel
  private theorem pass18_45_24 : good 18 openCases18_45 set18_45_24 = true := by decide +kernel
  private theorem pass18_45_32 : good 18 openCases18_45 set18_45_32 = true := by decide +kernel
  private theorem pass18_45_40 : good 18 openCases18_45 set18_45_40 = true := by decide +kernel
  private theorem pass18_45_48 : good 18 openCases18_45 set18_45_48 = true := by decide +kernel
  private theorem pass18_45_56 : good 18 openCases18_45 set18_45_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_45_64 : good 18 openCases18_45 set18_45_64 = true := by decide +kernel
  private theorem pass18_45_72 : good 18 openCases18_45 set18_45_72 = true := by decide +kernel
  private theorem pass18_45_80 : good 18 openCases18_45 set18_45_80 = true := by decide +kernel
  private theorem pass18_45_88 : good 18 openCases18_45 set18_45_88 = true := by decide +kernel
  private theorem pass18_45_96 : good 18 openCases18_45 set18_45_96 = true := by decide +kernel
  private theorem pass18_45_104 : good 18 openCases18_45 set18_45_104 = true := by decide +kernel
  private theorem pass18_45_112 : good 18 openCases18_45 set18_45_112 = true := by decide +kernel
  private theorem pass18_45_120 : good 18 openCases18_45 set18_45_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_45_128 : good 18 openCases18_45 set18_45_128 = true := by decide +kernel
  private theorem pass18_45_136 : good 18 openCases18_45 set18_45_136 = true := by decide +kernel
  private theorem pass18_45_144 : good 18 openCases18_45 set18_45_144 = true := by decide +kernel
  private theorem pass18_45_152 : good 18 openCases18_45 set18_45_152 = true := by decide +kernel
  private theorem pass18_45_160 : good 18 openCases18_45 set18_45_160 = true := by decide +kernel
  private theorem pass18_45_168 : good 18 openCases18_45 set18_45_168 = true := by decide +kernel
  private theorem pass18_45_176 : good 18 openCases18_45 set18_45_176 = true := by decide +kernel
  private theorem pass18_45_184 : good 18 openCases18_45 set18_45_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_45_192 : good 18 openCases18_45 set18_45_192 = true := by decide +kernel
  private theorem pass18_45_200 : good 18 openCases18_45 set18_45_200 = true := by decide +kernel
  private theorem pass18_45_208 : good 18 openCases18_45 set18_45_208 = true := by decide +kernel
  private theorem pass18_45_216 : good 18 openCases18_45 set18_45_216 = true := by decide +kernel
  private theorem pass18_45_224 : good 18 openCases18_45 set18_45_224 = true := by decide +kernel
  private theorem pass18_45_232 : good 18 openCases18_45 set18_45_232 = true := by decide +kernel
  private theorem pass18_45_240 : good 18 openCases18_45 set18_45_240 = true := by decide +kernel
  private theorem pass18_45_248 : good 18 openCases18_45 set18_45_248 = true := by decide +kernel
end
def table18_45 := set18_45_0 ++ set18_45_8 ++ set18_45_16 ++ set18_45_24 ++ set18_45_32 ++ set18_45_40 ++ set18_45_48 ++ set18_45_56 ++ set18_45_64 ++ set18_45_72 ++ set18_45_80 ++ set18_45_88 ++ set18_45_96 ++ set18_45_104 ++ set18_45_112 ++ set18_45_120 ++ set18_45_128 ++ set18_45_136 ++ set18_45_144 ++ set18_45_152 ++ set18_45_160 ++ set18_45_168 ++ set18_45_176 ++ set18_45_184 ++ set18_45_192 ++ set18_45_200 ++ set18_45_208 ++ set18_45_216 ++ set18_45_224 ++ set18_45_232 ++ set18_45_240 ++ set18_45_248
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_45 : Eliminate 18 Classify.Pack.Term.reps18_45 openCases18_45 := by
  exact Audit.Short.finish table18_45 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_45_0 pass18_45_8) pass18_45_16) pass18_45_24) pass18_45_32) pass18_45_40) pass18_45_48) pass18_45_56) pass18_45_64) pass18_45_72) pass18_45_80) pass18_45_88) pass18_45_96) pass18_45_104) pass18_45_112) pass18_45_120) pass18_45_128) pass18_45_136) pass18_45_144) pass18_45_152) pass18_45_160) pass18_45_168) pass18_45_176) pass18_45_184) pass18_45_192) pass18_45_200) pass18_45_208) pass18_45_216) pass18_45_224) pass18_45_232) pass18_45_240) pass18_45_248) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_45 : List Nat := []
theorem final18_45 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_45 retained18_45 :=
  finish18 _ _ _ screened18_45 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_46 : Certificate := ([(0,7),(0,9),(0,11),(1,8),(2,9),(2,10),(2,11),(3,10),(4,10),(5,11),(6,11),(9,11)],[0,2,7,9,10,11,1,8,3,4,5,6],2713396,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_46_0 : List Triple := Classify.Keys.row 6 0x1ab38b47b08a59a67a
def s18_46_1 : List Triple := Classify.Keys.row 6 0x1ab38b47b08a56a79a
def s18_46_2 : List Triple := Classify.Keys.row 6 0x1ab38b47b06a59a78a
def s18_46_3 : List Triple := Classify.Keys.row 6 0x1ab38b47b06a58a79a
def s18_46_4 : List Triple := Classify.Keys.row 6 0x1ab38b47b06a57a89a
def s18_46_5 : List Triple := Classify.Keys.row 6 0x1ab34b78b08a59a67a
def s18_46_6 : List Triple := Classify.Keys.row 6 0x1ab34b78b08a56a79a
def s18_46_7 : List Triple := Classify.Keys.row 6 0x1ab34b78b06a58a79a
def s18_46_8 : List Triple := Classify.Keys.row 6 0x1ab34b78b06a57a89a
def s18_46_9 : List Triple := Classify.Keys.row 6 0x14b38b7ab08a19a56a
def s18_46_10 : List Triple := Classify.Keys.row 6 0x14b38b7ab08a16a59a
def s18_46_11 : List Triple := Classify.Keys.row 6 0x14b38b7ab06a19a58a
def s18_46_12 : List Triple := Classify.Keys.row 3 0x1ab38b47b
def s18_46_13 : List Triple := Classify.Keys.row 3 0x1ab34b78b
def s18_46_14 : List Triple := Classify.Keys.row 3 0x14b38b7ab
def s18_46_15 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_46_0 : List (List Triple) := [s18_46_0,s18_46_1,s18_46_2,s18_46_3,s18_46_4]
private def maps18_46_0 : List Nat := [946151799464134213669697003716612,946151799464134213669697003716611,946151799464134213669697003716610,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_46_1 : List (List Triple) := [s18_46_5,s18_46_6,s18_46_7,s18_46_8]
private def maps18_46_1 : List Nat := [946151799464134213669697003716611,946151799464134213669697003716610,946151871716341401575525464670211,946151871716341401575525464670210,946151799180792224697517284261889,946151799464134213669697003716608,946151871716341401575525464670208]
def kids18_46_2 : List (List Triple) := [s18_46_9,s18_46_10,s18_46_11]
private def maps18_46_2 : List Nat := [946013222432457947326219422793728,946013149896908770448211242385409,946013222432457947326219422793729,946013149896908770448211242385410,946151799464134213669697003716610,946013222432457947326219422793730,946151871999683390547705184124930,946151799464134213669697003716609,946151871999683390547705184124929,946151799464134213669697003716608]
def kids18_46_3 : List (List Triple) := [s18_46_12,s18_46_13,s18_46_14]
private def maps18_46_3 : List Nat := [946013222715799936298399142248448,946151871716341401575525464670210,946013222432457947326219422793728,946013149896908770448211242385410,946013222715799936298399142248449,946151799180792224697517284261889,946151871716341401575525464670208,946151799464134213669697003716608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_46_0 : allSteps graph18_46.1 kids18_46_0 (starPaths graph18_46.1 s18_46_12 0xb9876543210a 8) maps18_46_0 = true := by decide +kernel
  theorem branch18_46_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_46_0, Remainder graph18_46.1 B m keys) :
      Remainder graph18_46.1 s18_46_12 m keys :=
    reduce 0xb9876543210a 8 maps18_46_0 pass18_46_0 h
  private theorem pass18_46_1 : allSteps graph18_46.1 kids18_46_1 (starPaths graph18_46.1 s18_46_13 0xb9876543210a 8) maps18_46_1 = true := by decide +kernel
  theorem branch18_46_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_46_1, Remainder graph18_46.1 B m keys) :
      Remainder graph18_46.1 s18_46_13 m keys :=
    reduce 0xb9876543210a 8 maps18_46_1 pass18_46_1 h
  private theorem pass18_46_2 : allSteps graph18_46.1 kids18_46_2 (starPaths graph18_46.1 s18_46_14 0xb9876543210a 8) maps18_46_2 = true := by decide +kernel
  theorem branch18_46_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_46_2, Remainder graph18_46.1 B m keys) :
      Remainder graph18_46.1 s18_46_14 m keys :=
    reduce 0xb9876543210a 8 maps18_46_2 pass18_46_2 h
  private theorem pass18_46_3 : allSteps graph18_46.1 kids18_46_3 (starPaths graph18_46.1 s18_46_15 0xa9876543210b 6) maps18_46_3 = true := by decide +kernel
  theorem branch18_46_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_46_3, Remainder graph18_46.1 B m keys) :
      Remainder graph18_46.1 s18_46_15 m keys :=
    reduce 0xa9876543210b 6 maps18_46_3 pass18_46_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_46 : List Nat := [0x89a78b57a56846937934b2672452381ab15914713606a048035012,0x89a78b57a56847936934b2672452381ab15914613706a048035012,0x89a78b57a56947936834b2582462371ab16714513906a048035012,0x89a78b67957a45936834b2582462371ab15614713906a048035012,0x89a78b57a46845937935634b2672381ab16914712506a058024013,0x89a78b57a47946836735934b2562381ab16914512706a058024013,0x89a78b57a46745936935834b2682371ab17915612406a048025013,0x89a78b57a47945636935834b2682371ab16715912406a048025013,0x79a78b68958a45936734b2562472381ab15714613906a048035012,0x79a78b68958a45936734b2572462381ab15614713906a048035012,0x79a78b58a56746938934b2682452371ab15914713606a048035012,0x79a78b58a56946738934b2682452371ab15714913606a048035012,0x79a78b58a46745938935634b2682371ab16915712406a048025013,0x79a78b58a46945738935634b2682371ab16715912406a048025013,0x89a67857a48b45937b3692562472381ab17914613506a058034012,0x89a67857a48b47937b3593462562381ab16914512706a058024013,0x89a67857a48b47937b3693452562381ab15914612706a058024013,0x89a57a56948b46737b3683492782351ab17914512606a058024013,0x89a67957a48b45637b3683492782351ab15914712606a058024013,0x78a68959a48b45737b3563492672381ab17914612506a058024013,0x78a68959a48b46737b3563492572381ab17914512606a058024013,0x78a67959a48b45638937b2682472351ab15714913606a058034012,0x78a59a56748b47938937b3462682351ab16914512706a058024013,0x78a67959a48b45738937b3462682351ab15614912706a058024013,0x78a68959a47b45638b3792672582341ab15714913606a048035012,0x79a68958a47b45938b3672782562341ab15714613906a048035012,0x89a57a56847b46938b3792782452361ab16715913406a048035012,0x79a68958a56747b38b3492782452361ab15914613706a048035012,0x89a67957a56847b38b3492782452361ab15914613706a048035012,0x89a67857a47b45938b3692582462371ab17915613406a048035012,0x78a68959a56747b38b3492582462371ab17914513606a048035012,0x89a67857a56947b38b3492582462371ab17914513606a048035012,0x89a57a56847b46938b3793452782361ab16715912406a048025013,0x79a68958a47b45638b3573492782361ab16715912406a048025013,0x89a57a56847b46938b3673592782341ab17914512606a048025013,0x79a68958a47b45638b3673592782341ab15714912606a048025013,0x89a67857a47b45938b3692562482371ab17914613506a058034012,0x89a57a56947b46838b3792782452361ab16714913506a058034012,0x89a67957a47b46838b3592782452361ab15614913706a058034012,0x89a57a56947b46838b3793452782361ab16714912506a058024013,0x89a57a56947b46838b3673492782351ab17914512606a058024013,0x78a68959a47b45638b3792572482361ab16714913506a058034012,0x78a68959a47b45638b3792672482351ab15714913606a058034012,0x78a59a56748947b38b3692682452371ab17914613506a058034012,0x78a59a56748947b38b3693452682371ab17914612506a058024013,0x78a59a56748947b38b3793462682351ab16914512706a058024013,0x79a78b56a48945736935834b2682371ab16715912408a046025013,0x79a78b68956a45836735934b2472381ab15714912608a046025013,0x79a78b56a48945736835934b2672581ab16913712408a046023015,0x79a78b68956a45936735834b2572481ab14713912608a046023015,0x78b69a57a56848936735934b2472381ab17914512608a046025013,0x78b69a57a56848937934b2672452381ab15914713608a046035012,0x78b69a57a47945838935634b2682371ab16715912408a046025013,0x78b67a59a48945736935834b2682371ab17914612508a056024013,0x78b67a59a48945736935834b2682371ab17915612408a046025013,0x78b67a59a56848936935734b2472381ab17914512608a046025013,0x78b68967a59a45737935834b2482361ab15614912708a046025013,0x78b68967a59a45737935834b2562481ab14913612708a046023015,0x78b68967a59a45837934b2562472381ab15714913608a046035012,0x78b68967a59a45837935634b2472381ab15714912608a046025013,0x78b67a59a47945838935634b2682371ab16915712408a046025013,0x78b67a59a47945838935634b2682571ab16913712408a046023015,0x78b67a59a47946838935734b2582361ab16914512708a056024013,0x78b67a59a56847938935734b2482361ab16914512708a046025013,0x79a68956a48b45737b3583492782361ab16715912408a046025013,0x79a68957856a48b46737b3592452381ab14913612708a034026015,0x79a68957856a48b37b3492672452381ab15914713608a046035012,0x79a67858956a48b37b3693452472381ab15714912608a046025013,0x79a67856a48b45938937b2582472361ab16915713408a046035012,0x69a58957a48b47937b3683452782561ab16713912408a046023015,0x69a57a56848b47938937b3452782361ab16715912408a046025013,0x69a67858957a48b37b3563492472381ab17914512608a046025013,0x69a67857a48b45938937b2582472361ab17914613508a056034012,0x69a67857a48b45938937b2582472361ab17915613408a046035012,0x69a67857a48b45938937b3562582471ab17913412608a046023015,0x69a67857a48b45938937b3562582471ab17914612308a034026015,0x78969a57a56848b46737b3592452381ab14913612708a034026015,0x78969a57a56848b37b3492672452381ab15914713608a046035012,0x78969a57a48b45637b3683592582471ab16714912308a034026015,0x67a59a56848b47938937b2782452361ab16915713408a046035012,0x67a59a56848b47938937b3452782361ab16915712408a046025013,0x68967a59a48b45737b3583492782361ab17914612508a056024013,0x68967a59a48b45737b3583492782361ab17915612408a046025013,0x68967a59a48b45737b3583492782561ab17913612408a046023015,0x67a59a57848b47938937b3462682351ab16914512708a056024013,0x67a59a57848b47938937b3562682341ab16914512708a046025013,0x67a59a57848b47938937b3562682451ab16913412708a046023015,0x68967a59a57848b37b3563492472381ab17914512608a046025013,0x78967a59a48b45737b3693582682341ab15614912708a046025013,0x78967a59a56848b37b3693452472381ab15714912608a046025013,0x79a68956a47b45838b3673592782341ab15714912608a046025013,0x79a68956a47b45838b3573492782361ab16715912408a046025013,0x79a58956a47b46838b3693572782451ab16714912308a034026015,0x79a57856a48947b38b3673592682341ab16914512708a046025013,0x79a57856a48947b38b3673592682451ab16913412708a046023015,0x79a57856a48947b38b3693452682371ab16715912408a046025013,0x79a67858956a47b38b3573492482361ab16914512708a046025013,0x79a67858956a47b38b3693452572481ab14913712608a046023015,0x79a67858956a47b38b3693452482371ab15714912608a046025013,0x69a58957a47b46838b3792782452361ab16714913508a056034012,0x69a58957a47b46838b3793452782361ab16714912508a056024013,0x69a58957a47b46838b3793562782451ab16714912308a034026015,0x69a57a56848947b38b3793452782361ab16715912408a046025013,0x69a57a56848947b38b3673592782341ab17914512608a046025013,0x69a57a56848947b38b3673592782451ab17913412608a046023015,0x69a57a56848947b38b3673592782451ab17914612308a034026015,0x69a67858957a47b38b3793452482361ab15614912708a046025013,0x69a67858957a47b38b3793452562481ab14913612708a046023015,0x69a67858957a47b45638b3792482351ab14913612708a034026015,0x69a67858957a47b38b3492562482371ab17914513608a046035012,0x69a67858957a47b38b3563492482371ab17914512608a046025013,0x78969a57a47b45838b3673592682341ab15614912708a046025013,0x78969a57a47b45838b3563492682371ab16715912408a046025013,0x78969a57a47b45838b3593462682371ab16714912508a056024013,0x68967a59a47b45838b3792782562341ab15714913608a046035012,0x68967a59a47b45838b3793562782341ab15714912608a046025013,0x67a59a56848947b38b3792782452361ab16915713408a046035012,0x67a59a56848947b38b3793452782361ab16915712408a046025013,0x68967a59a47b45838b3573492782361ab17914612508a056024013,0x68967a59a47b45838b3573492782361ab17915612408a046025013,0x68967a59a47b45838b3573492782561ab17913612408a046023015,0x67a59a56848947b38b3693572782341ab17914512608a046025013,0x67a59a56848947b38b3693572782451ab17913412608a046023015,0x67a59a56848947b38b3693572782451ab17914612308a034026015,0x68967a59a57847b38b3793452482361ab15614912708a046025013,0x68967a59a57847b38b3793452562481ab14913612708a046023015,0x68967a59a57847b45638b3792482351ab14913612708a034026015,0x67a59a57848947b38b3793462682351ab16914512708a056024013,0x67a59a57848947b38b3793562682341ab16914512708a046025013,0x67a59a57848947b38b3793562682451ab16913412708a046023015,0x68967a59a57847b38b3492562482371ab17914513608a046035012,0x68967a59a57847b38b3563492482371ab17914512608a046025013,0x67a59a57848947b38b3693452682371ab17914612508a056024013,0x67a59a57848947b38b3693452682371ab17915612408a046025013,0x78967a59a47b46838b3573492582361ab16914512708a056024013,0x78967a59a56847b38b3573492482361ab16914512708a046025013,0x78967a59a47b45838b3693572682341ab15614912708a046025013,0x78967a59a47b45838b3692682572341ab15614913708a046035012,0x78967a59a56847b38b3693452572481ab14913712608a046023015,0x78967a59a47b45838b3563492682571ab16913712408a046023015,0x78967a59a47b45838b3563492682371ab16915712408a046025013,0x78967a59a56847b38b3693452482371ab15714912608a046025013,0x7ab67959a57848b38935634726824516a14913b12708a046023015,0x7ab78959a56748b36935834726824516a14913b12708a046023015,0x7ab68959a48b45736735834927825617916a13b12408a046023015,0x7ab68959a48b45737835634926725817916a13b12408a046023015,0x7ab58956a48b47937836934526825719a16713b12408a046023015,0x7ab78956a48b45936935834726825719a16713b12408a046023015,0x7ab67958956a48b36835734927824519a14713b12608a046023015,0x7ab68957956a48b36735834927824519a14713b12608a046023015,0x89a7ab56747846938b35926824523717915a14b13606a058034012,0x89a7ab67846945738b35925624823717915a14b13606a058034012,0x89a7ab56747946838b35927824523616915a14b13706a058034012,0x89a7ab67847945638b35925724823616915a14b13706a058034012,0x89a7ab56947946838b35727824523616715a14b13906a058034012,0x89a7ab57947846938b35626824523716715a14b13906a058034012,0x89a7ab57856946738b34926824523717915a14b13606a048035012,0x89a7ab67856945738b34925824623717915a14b13606a048035012,0x89a7ab57956846738b34927824523616915a14b13706a048035012,0x89a7ab67857945638b34925824723616915a14b13706a048035012,0x89a7ab57956846938b34727824523616715a14b13906a048035012,0x89a7ab57856947938b34626824523716715a14b13906a048035012,0x89a7ab56746845938b36934727823517915a14b12606a058024013,0x89a7ab56946845738b36734927823517915a14b12606a058024013,0x89a7ab56846745938b36935727823417915a14b12606a048025013,0x89a7ab56846945738b36735927823417915a14b12606a048025013,0x89a7ab56747845938b37934626823516915a14b12706a058024013,0x89a7ab57947845638b36734926823516915a14b12706a058024013,0x7ab78958a56946738b34926824523719a15714b13606a048035012,0x7ab78958a46745938b36926825723419a15614b13706a048035012,0x7ab68958a46745938b37927825623419a15714b13606a048035012,0x7ab68958a57946738b34927824523619a15614b13706a048035012,0x7ab68958a46745938b37935627823419a15714b12606a048025013,0x7ab68958a47945638b36735927823419a15714b12606a048025013,0x7ab69a57956848938b34727824523616715a14b13908a046035012,0x7ab78969a56845938b34725724823616715a14b13908a046035012,0x7ab69a58956747838b34926824523717915a14b13608a046035012,0x7ab69a67858945738b34925624823717915a14b13608a046035012,0x7ab69a67858945738b35634924823717915a14b12608a046025013,0x7ab69a56848945738b36735927823417915a14b12608a046025013,0x7ab68959a47945838b36727824623516a15714b13908a056034012,0x7ab78959a46945838b36726824723516a15714b13908a056034012,0x7ab68959a47945838b36727825623416a15714b13908a046035012,0x7ab67959a56848938b34727824523616a15714b13908a046035012,0x7ab67959a57848938b35634726824516a14b13912708a046023015,0x7ab68959a57847938b36734525624816a14b13912708a046023015,0x7ab68959a57847945638b36724823516a14b13912708a034026015,0x7ab78959a56846945738b36724823516a14b13912708a034026015,0x7ab68959a46745838b35734927823617916a14b12508a056024013,0x7ab59a57848946738b36926824523717916a14b13508a056034012,0x7ab67859a48945738b36925824623717916a14b13508a056034012,0x7ab59a57848946738b36934526823717916a14b12508a056024013,0x7ab59a56848946738b36935727824517916a14b12308a034026015,0x7ab67859a48945638b36935725824717916a14b12308a034026015,0x7ab68956a47845938b37926725823419a15714b13608a046035012,0x7ab67958956a47838b34926824523719a15714b13608a046035012,0x7ab68956a47945838b36735927823419a15714b12608a046025013,0x7ab67858956a47938b36934524823719a15714b12608a046025013,0x7ab67857956a48938b36934525824719a14b13712608a046023015,0x7ab67858956a47938b36934525724819a14b13712608a046023015,0x7ab67957856a48938b35934726824519a14b13612708a046023015,0x7ab67958956a47838b35734926824519a14b13612708a046023015,0x7ab58956a47946838b36935727824519a16714b12308a034026015,0x7ab78956a46845938b36935725824719a16714b12308a034026015,0x7ab67858956a46945738b37924823519a14b13612708a034026015,0x7ab68957856a46745938b37924823519a14b13612708a034026015,0x8ab79a56948945737b36827824623516715a14b13906a058034012,0x8ab79a68947845937b35625724623816715a14b13906a058034012,0x8ab79a68956745937834b25824723617b15a14613906a048035012,0x8ab79a68957845936734b25624723817b15a14613906a048035012,0x8ab79a58946945737b36827825623416715a14b13906a048035012,0x8ab79a68957845937b34625624723816715a14b13906a048035012,0x8ab79a57856946738934b26824523717b15a14913606a048035012,0x8ab79a67856945738934b25824623717b15a14913606a048035012,0x8ab79a58947b45637836926825723416715a14913b06a048035012,0x8ab79a57856947b38934626824523716715a14913b06a048035012,0x8ab79a56946845738936734b27823517b15a14912606a058024013,0x8ab79a68947845636735934b25723817b15a14912606a058024013,0x8ab79a56846745938935734b27823617b16915a12406a048025013,0x8ab79a57846745938935634b26823717b16915a12406a048025013,0x8ab79a56747845938937b34626823516915a14b12706a058024013,0x8ab79a67848945737b35934625623816915a14b12706a058024013,0x8ab67959a57847b38934626824523717a15614913b06a048035012,0x8ab68959a57847b37934626724523817a15614913b06a048035012,0x8ab78959a56747b36834925824623717a16914513b06a048035012,0x8ab78959a56847b36734925724623817a16914513b06a048035012,0x8ab67959a48945737b36827824623517a15614b13906a058034012,0x8ab78959a46945737b36826724823517a15614b13906a058034012,0x8ab78959a46945737b36826725823417a15614b13906a048035012,0x8ab68959a57847937b34626724523817a15614b13906a048035012,0x8ab78959a46845737b35634926723817a16914b12506a058024013,0x8ab59a56747946838937b27824523617a16914b13506a058034012,0x8ab67859a47945638937b25724823617a16914b13506a058034012,0x8ab59a56747946838937b34527823617a16914b12506a058024013,0x8ab78957a56947b36834925824623719a16714513b06a048035012,0x8ab58957a47b46937936827825623419a16714513b06a048035012,0x8ab67957a47845938937b34626823519a15614b12706a058024013,0x8ab78957a46745937b36934826823519a15614b12706a058024013,0x8ab78957a46845937b36925624723819a16714b13506a058034012,0x8ab57a56947946838937b27824523619a16714b13506a058034012,0x8ab57a56947946838937b34527823619a16714b12506a058024013,0x8ab68957a47945637b35934827823619a16714b12506a058024013,0x8ab67857a56947938934b25824623719a17b14513606a048035012,0x8ab67858957a46937934b25624723819a17b14513606a048035012,0x8ab67957a47845938935634b26823719a17b14612506a058024013,0x8ab68957a47845937935634b26723819a17b14612506a058024013,0x8ab57a56947946838936734b27823519a17b14512606a058024013,0x8ab57a56948946737936834b27823519a17b14512606a058024013,0x8ab68957a46745937935834b27823619a17b15612406a048025013,0x8ab78957a46745936935834b26823719a17b15612406a048025013]
theorem sub18_46 : reps18_46 ⊆ reps18_46 := fun _ h => h
private def u18_46_0x0 := Classify.Keys.row 7 0x1ab38b47b08a59a67a278
private def u18_46_0x0x0 := Classify.Keys.row 8 0x1ab38b47b08a59a67a278179
private def u18_46_0x0x1 := Classify.Keys.row 8 0x1ab38b47b08a59a67a278379
private def u18_46_0x1 := Classify.Keys.row 7 0x1ab38b47b08a59a67a578
private def u18_46_0x1x0 := Classify.Keys.row 8 0x1ab38b47b08a59a67a578179
private def u18_46_0x1x1 := Classify.Keys.row 8 0x1ab38b47b08a59a67a578379
private def u18_46_0x2 := Classify.Keys.row 7 0x1ab38b47b08a59a67a789
private def u18_46_0x2x0 := Classify.Keys.row 8 0x1ab38b47b08a59a67a789127
private def u18_46_0x2x1 := Classify.Keys.row 8 0x1ab38b47b08a59a67a789137
private def u18_46_0x2x2 := Classify.Keys.row 8 0x1ab38b47b08a59a67a789157
private def u18_46_1x0 := Classify.Keys.row 7 0x1ab38b47b08a56a79a278
private def u18_46_1x1 := Classify.Keys.row 7 0x1ab38b47b08a56a79a578
private def u18_46_1x2 := Classify.Keys.row 7 0x1ab38b47b08a56a79a678
private def u18_46_2x0 := Classify.Keys.row 7 0x1ab38b47b06a59a78a489
private def u18_46_2x1 := Classify.Keys.row 7 0x1ab38b47b06a59a78a689
private def u18_46_4x0 := Classify.Keys.row 7 0x1ab38b47b06a57a89a278
private def u18_46_4x1 := Classify.Keys.row 7 0x1ab38b47b06a57a89a678
private def u18_46_5x0 := Classify.Keys.row 7 0x1ab34b78b08a59a67a179
private def u18_46_5x1 := Classify.Keys.row 7 0x1ab34b78b08a59a67a379
private def u18_46_5x2 := Classify.Keys.row 7 0x1ab34b78b08a59a67a479
private def u18_46_6x0 := Classify.Keys.row 7 0x1ab34b78b08a56a79a013
private def u18_46_6x1 := Classify.Keys.row 7 0x1ab34b78b08a56a79a023
private def u18_46_6x2 := Classify.Keys.row 7 0x1ab34b78b08a56a79a035
private def u18_46_6x3 := Classify.Keys.row 7 0x1ab34b78b08a56a79a036
private def u18_46_7x0 := Classify.Keys.row 7 0x1ab34b78b06a58a79a028
private def u18_46_7x1 := Classify.Keys.row 7 0x1ab34b78b06a58a79a038
private def u18_46_7x2 := Classify.Keys.row 7 0x1ab34b78b06a58a79a048
private def u18_46_8x0 := Classify.Keys.row 7 0x1ab34b78b06a57a89a028
private def u18_46_8x1 := Classify.Keys.row 7 0x1ab34b78b06a57a89a038
private def u18_46_8x1x0 := Classify.Keys.row 8 0x1ab34b78b06a57a89a038012
private def u18_46_8x1x1 := Classify.Keys.row 8 0x1ab34b78b06a57a89a038014
private def u18_46_8x1x2 := Classify.Keys.row 8 0x1ab34b78b06a57a89a038015
private def u18_46_8x2 := Classify.Keys.row 7 0x1ab34b78b06a57a89a048
private def u18_46_8x2x0 := Classify.Keys.row 8 0x1ab34b78b06a57a89a048012
private def u18_46_8x2x1 := Classify.Keys.row 8 0x1ab34b78b06a57a89a048013
private def u18_46_8x2x2 := Classify.Keys.row 8 0x1ab34b78b06a57a89a048015
private def u18_46_8x3 := Classify.Keys.row 7 0x1ab34b78b06a57a89a058
private def u18_46_9x0 := Classify.Keys.row 7 0x14b38b7ab08a19a56a012
private def u18_46_9x1 := Classify.Keys.row 7 0x14b38b7ab08a19a56a013
private def u18_46_9x2 := Classify.Keys.row 7 0x14b38b7ab08a19a56a015
private def u18_46_9x3 := Classify.Keys.row 7 0x14b38b7ab08a19a56a016
private def u18_46_10x0 := Classify.Keys.row 7 0x14b38b7ab08a16a59a139
private def u18_46_10x1 := Classify.Keys.row 7 0x14b38b7ab08a16a59a179
private def u18_46_11x0 := Classify.Keys.row 7 0x14b38b7ab06a19a58a028
private def u18_46_11x1 := Classify.Keys.row 7 0x14b38b7ab06a19a58a048
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_46_0x0x0 : Remainder graph18_46.1 u18_46_0x0x0 18 reps18_46 :=
    close reps18_46 [x33,x60,x41,x47,x35,x0,x1,x2,x3,x4,x11,x12,x13,x14,x21,x22,x23] [946151871999683390547705184125049, 946151799464134213669697003716711, 946151871999683390547705184125050, 946151871999683390547705184125051, 946151799464134213669697003716712, 946151799464134213669697003716713, 946151871999683390547705184125046, 946151871999683390547705184125047, 946151871716341401575525464670289, 946151871716341401575525464670290, 946151871999683390547705184125048, 946151871716341401575525464670291] sub18_46 (by decide +kernel)
  private theorem end18_46_0x0x1 : Remainder graph18_46.1 u18_46_0x0x1 18 reps18_46 :=
    close reps18_46 [x16,x60,x41,x47,x18,x1,x2,x0,x3,x4,x21,x11,x22,x23,x12,x30,x31] [946151871999683390547705184125044, 946151871716341401575525464670287, 946151871999683390547705184125045, 946151871716341401575525464670288, 946151799464134213669697003716710, 946151799180792224697517284261958, 946151799464134213669697003716707, 946151871999683390547705184125042, 946151799464134213669697003716708, 946151799180792224697517284261957, 946151871999683390547705184125043, 946151799464134213669697003716709] sub18_46 (by decide +kernel)
  private theorem end18_46_0x0 : Remainder graph18_46.1 u18_46_0x0 18 reps18_46 := by
    apply split_at [x57]
    have h : ends graph18_46.1 u18_46_0x0 [x57] = [u18_46_0x0x0,u18_46_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_0x0x0,List.forall_mem_cons.mpr ⟨end18_46_0x0x1,(by simp)⟩⟩
  private theorem end18_46_0x1x0 : Remainder graph18_46.1 u18_46_0x1x0 18 reps18_46 :=
    close reps18_46 [x25,x60,x26,x35,x0,x4,x1,x2,x3,x14,x11,x12,x13,x23,x31,x38] [946151799180792224697517284261961, 946151799180792224697517284261960, 946151871999683390547705184125061, 946151871999683390547705184125060, 946151799180792224697517284261963, 946151799180792224697517284261962, 946151871999683390547705184125058, 946151799464134213669697003716717, 946151871999683390547705184125059, 946151799464134213669697003716718, 946151871716341401575525464670295, 946151799180792224697517284261959] sub18_46 (by decide +kernel)
  private theorem end18_46_0x1x1 : Remainder graph18_46.1 u18_46_0x1x1 18 reps18_46 :=
    close reps18_46 [x16,x60,x26,x18,x2,x4,x0,x1,x3,x31,x12,x21,x30,x14,x23,x38] [946151871999683390547705184125056, 946151871999683390547705184125055, 946151871999683390547705184125057, 946151871716341401575525464670292, 946151871716341401575525464670294, 946151871716341401575525464670293, 946151871999683390547705184125052, 946151799464134213669697003716714, 946151871999683390547705184125053, 946151799464134213669697003716715, 946151871999683390547705184125054, 946151799464134213669697003716716] sub18_46 (by decide +kernel)
  private theorem end18_46_0x1 : Remainder graph18_46.1 u18_46_0x1 18 reps18_46 := by
    apply split_at [x57]
    have h : ends graph18_46.1 u18_46_0x1 [x57] = [u18_46_0x1x0,u18_46_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_0x1x0,List.forall_mem_cons.mpr ⟨end18_46_0x1x1,(by simp)⟩⟩
  private theorem end18_46_0x2x0 : Remainder graph18_46.1 u18_46_0x2x0 18 reps18_46 :=
    close reps18_46 [x33,x26,x41,x47,x18,x35,x42,x0,x1,x2,x3,x4,x12,x13,x14,x21] [946151799180792224697517284261964, 946151871999683390547705184125063, 946151799464134213669697003716719, 946151871999683390547705184125062, 946151871716341401575525464670296, 946151871999683390547705184125064] sub18_46 (by decide +kernel)
  private theorem end18_46_0x2x1 : Remainder graph18_46.1 u18_46_0x2x1 18 reps18_46 :=
    close reps18_46 [x25,x26,x41,x47,x18,x35,x0,x2,x1,x3,x4,x11,x13,x14,x21,x30,x31] [946151871999683390547705184125066, 946151799180792224697517284261965, 946151871999683390547705184125065, 946151871999683390547705184125067] sub18_46 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_46_0x2x2 : Remainder graph18_46.1 u18_46_0x2x2 18 reps18_46 :=
    close reps18_46 [x25,x47,x26,x41,x18,x35,x42,x0,x4,x1,x2,x3,x11,x12,x13,x31] [946151799464134213669697003716721, 946151799464134213669697003716720, 946151799180792224697517284261966, 946151871999683390547705184125068, 946151871716341401575525464670297, 946151871999683390547705184125069] sub18_46 (by decide +kernel)
  private theorem end18_46_0x2 : Remainder graph18_46.1 u18_46_0x2 18 reps18_46 := by
    apply split_at [x16]
    have h : ends graph18_46.1 u18_46_0x2 [x16] = [u18_46_0x2x0,u18_46_0x2x1,u18_46_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_0x2x0,List.forall_mem_cons.mpr ⟨end18_46_0x2x1,List.forall_mem_cons.mpr ⟨end18_46_0x2x2,(by simp)⟩⟩⟩
  theorem end18_46_0 : Remainder graph18_46.1 s18_46_0 18 reps18_46 := by
    apply split_at [x56]
    have h : ends graph18_46.1 s18_46_0 [x56] = [u18_46_0x0,u18_46_0x1,u18_46_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_0x0,List.forall_mem_cons.mpr ⟨end18_46_0x1,List.forall_mem_cons.mpr ⟨end18_46_0x2,(by simp)⟩⟩⟩
  private theorem end18_46_1x0 : Remainder graph18_46.1 u18_46_1x0 18 reps18_46 :=
    close reps18_46 [x46,x16,x33,x60,x41,x47,x1,x0,x2,x3,x4,x11,x21,x22,x23,x18,x35] [946151799464134213669697003716699, 946151799180792224697517284261952, 946151871999683390547705184125018, 946151799464134213669697003716700, 946151799464134213669697003716698, 946151871999683390547705184125020, 946151871999683390547705184125019, 946151871716341401575525464670272] sub18_46 (by decide +kernel)
  private theorem end18_46_1x1 : Remainder graph18_46.1 u18_46_1x1 18 reps18_46 :=
    close reps18_46 [x60,x16,x25,x33,x26,x4,x0,x1,x2,x3,x48,x14,x23,x31,x18,x35,x11,x12,x13,x21,x30] [946151871999683390547705184125022, 946151871999683390547705184125021, 946151871999683390547705184125023, 946151799180792224697517284261956, 946151871716341401575525464670273, 946151799464134213669697003716704, 946151871716341401575525464670274, 946151799464134213669697003716705, 946151799180792224697517284261955, 946151799464134213669697003716706] sub18_46 (by decide +kernel)
  private theorem end18_46_1x2 : Remainder graph18_46.1 u18_46_1x2 18 reps18_46 :=
    close reps18_46 [x60,x16,x25,x33,x26,x5,x0,x1,x2,x3,x53,x15,x24,x32,x18,x35,x11,x12,x13,x21,x30] [946151799464134213669697003716702, 946151799464134213669697003716701, 946151799464134213669697003716703, 946151871716341401575525464670276, 946151799180792224697517284261953, 946151871999683390547705184125024, 946151799180792224697517284261954, 946151871999683390547705184125025, 946151871716341401575525464670275, 946151871999683390547705184125026] sub18_46 (by decide +kernel)
  theorem end18_46_1 : Remainder graph18_46.1 s18_46_1 18 reps18_46 := by
    apply split_at [x56]
    have h : ends graph18_46.1 s18_46_1 [x56] = [u18_46_1x0,u18_46_1x1,u18_46_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_1x0,List.forall_mem_cons.mpr ⟨end18_46_1x1,List.forall_mem_cons.mpr ⟨end18_46_1x2,(by simp)⟩⟩⟩
  private theorem end18_46_2x0 : Remainder graph18_46.1 u18_46_2x0 18 reps18_46 :=
    close reps18_46 [x7,x26,x47,x57,x18,x35,x3,x0,x1,x2,x13,x22,x30,x38,x16,x25,x33,x46,x11,x12,x14,x21,x31] [946013222432457947326219422793955, 946013222432457947326219422793956, 946013222715799936298399142248671, 946013222432457947326219422793957, 946013222715799936298399142248670, 946013222432457947326219422793954, 946151871999683390547705184124972, 946151871999683390547705184124971, 946151871716341401575525464670230, 946151871999683390547705184124973, 946151871716341401575525464670231, 946151871716341401575525464670229] sub18_46 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_46_2x1 : Remainder graph18_46.1 u18_46_2x1 18 reps18_46 :=
    close reps18_46 [x57,x7,x26,x41,x18,x35,x0,x1,x2,x3,x51,x15,x24,x32,x39,x16,x25,x33,x11,x12,x13,x21,x30] [946013222715799936298399142248673, 946013222715799936298399142248672, 946151871999683390547705184124958, 946013222432457947326219422793958, 946151871716341401575525464670227, 946151871716341401575525464670228, 946013222432457947326219422793960, 946013222432457947326219422793959, 946151871999683390547705184124952, 946013222432457947326219422793961, 946151871999683390547705184124969, 946151871999683390547705184124970] sub18_46 (by decide +kernel)
  theorem end18_46_2 : Remainder graph18_46.1 s18_46_2 18 reps18_46 := by
    apply split_at [x60]
    have h : ends graph18_46.1 s18_46_2 [x60] = [u18_46_2x0,u18_46_2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_2x0,List.forall_mem_cons.mpr ⟨end18_46_2x1,(by simp)⟩⟩
  theorem end18_46_3 : Remainder graph18_46.1 s18_46_3 18 reps18_46 :=
    close reps18_46 [x7,x0,x1,x2,x3,x56,x16,x25,x33,x46,x60,x18,x35,x42,x48,x11,x13,x21,x22,x23,x30,x38] [946013222432457947326219422793938, 946013222432457947326219422793939, 946013222715799936298399142248662, 946013222715799936298399142248663, 946013222432457947326219422793934, 946013222432457947326219422793935, 946151871999683390547705184124955, 946151871999683390547705184124953, 946151871999683390547705184124963, 946151871999683390547705184124961, 946013222432457947326219422793948, 946013222432457947326219422793949] sub18_46 (by decide +kernel)
  private theorem end18_46_4x0 : Remainder graph18_46.1 u18_46_4x0 18 reps18_46 :=
    close reps18_46 [x7,x57,x16,x33,x41,x47,x1,x0,x2,x11,x21,x22,x23,x18,x35,x42,x48,x12,x13,x14,x30,x31] [946013222432457947326219422793965, 946151871999683390547705184124962, 946151871999683390547705184124954, 946151871999683390547705184124960, 946151871999683390547705184124956, 946013222432457947326219422793964, 946151871716341401575525464670225, 946151871999683390547705184124968, 946151871999683390547705184124965, 946151871999683390547705184124967, 946151871999683390547705184124966, 946151871716341401575525464670226] sub18_46 (by decide +kernel)
  private theorem end18_46_4x1 : Remainder graph18_46.1 u18_46_4x1 18 reps18_46 :=
    close reps18_46 [x57,x16,x25,x7,x26,x41,x0,x1,x2,x3,x53,x15,x24,x32,x39,x18,x35,x42,x11,x12,x13,x21,x30] [946013222715799936298399142248682, 946013222432457947326219422793966, 946151871999683390547705184124957, 946151871999683390547705184124959, 946151871999683390547705184124964, 946151871716341401575525464670222, 946013222715799936298399142248683, 946013222432457947326219422793967, 946013222432457947326219422793969, 946013222432457947326219422793968, 946151871716341401575525464670223, 946151871716341401575525464670224] sub18_46 (by decide +kernel)
  theorem end18_46_4 : Remainder graph18_46.1 s18_46_4 18 reps18_46 := by
    apply split_at [x56]
    have h : ends graph18_46.1 s18_46_4 [x56] = [u18_46_4x0,u18_46_4x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_4x0,List.forall_mem_cons.mpr ⟨end18_46_4x1,(by simp)⟩⟩
  private theorem end18_46_5x0 : Remainder graph18_46.1 u18_46_5x0 18 reps18_46 :=
    close reps18_46 [x33,x25,x40,x60,x35,x42,x0,x1,x2,x3,x4,x11,x12,x13,x14,x26,x34,x41,x47] [946151871716341401575525464670263, 946151799180792224697517284261938, 946151871999683390547705184124981, 946151871999683390547705184124982, 946151871716341401575525464670261, 946151871716341401575525464670262, 946151871999683390547705184124983, 946151799464134213669697003716658] sub18_46 (by decide +kernel)
  private theorem end18_46_5x1 : Remainder graph18_46.1 u18_46_5x1 18 reps18_46 :=
    close reps18_46 [x60,x16,x25,x40,x18,x2,x0,x1,x3,x4,x34,x12,x21,x31,x26,x41,x47,x11,x14,x22,x23,x38] [946151871716341401575525464670270, 946151871716341401575525464670271, 946151799464134213669697003716659, 946151871716341401575525464670269, 946151799180792224697517284261940, 946151871716341401575525464670268, 946151871999683390547705184124984, 946151871999683390547705184124985, 946151871999683390547705184124987, 946151871999683390547705184124986] sub18_46 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_46_5x2 : Remainder graph18_46.1 u18_46_5x2 18 reps18_46 :=
    close reps18_46 [x60,x16,x25,x33,x18,x3,x0,x1,x2,x4,x41,x13,x22,x38,x26,x34,x47,x11,x14,x21,x23,x31] [946151871999683390547705184124990, 946151871999683390547705184124991, 946151799180792224697517284261939, 946151871999683390547705184124989, 946151799464134213669697003716660, 946151871999683390547705184124988, 946151871716341401575525464670264, 946151871716341401575525464670265, 946151871716341401575525464670267, 946151871716341401575525464670266] sub18_46 (by decide +kernel)
  theorem end18_46_5 : Remainder graph18_46.1 s18_46_5 18 reps18_46 := by
    apply split_at [x57]
    have h : ends graph18_46.1 s18_46_5 [x57] = [u18_46_5x0,u18_46_5x1,u18_46_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_5x0,List.forall_mem_cons.mpr ⟨end18_46_5x1,List.forall_mem_cons.mpr ⟨end18_46_5x2,(by simp)⟩⟩⟩
  private theorem end18_46_6x0 : Remainder graph18_46.1 u18_46_6x0 18 reps18_46 :=
    close reps18_46 [x4,x1,x3,x16,x18,x11,x13,x14,x33,x34,x35,x21,x31,x25,x40,x46,x60,x26,x41] [946151871999683390547705184124975, 946151871999683390547705184124974, 946151799464134213669697003716654, 946151799464134213669697003716655] sub18_46 (by decide +kernel)
  private theorem end18_46_6x1 : Remainder graph18_46.1 u18_46_6x1 18 reps18_46 :=
    close reps18_46 [x4,x0,x3,x25,x26,x11,x22,x23,x33,x34,x35,x12,x31,x16,x40,x46,x60,x18,x42] [946151871999683390547705184124977, 946151871999683390547705184124976, 946151799464134213669697003716656, 946151799464134213669697003716657] sub18_46 (by decide +kernel)
  private theorem end18_46_6x2 : Remainder graph18_46.1 u18_46_6x2 18 reps18_46 :=
    close reps18_46 [x0,x1,x3,x33,x34,x35,x12,x21,x46,x47,x48,x14,x23,x16,x25,x40,x60,x26,x41,x18,x42] [946151799180792224697517284261935, 946151799180792224697517284261934, 946151799180792224697517284261937, 946151799180792224697517284261936] sub18_46 (by decide +kernel)
  private theorem end18_46_6x3 : Remainder graph18_46.1 u18_46_6x3 18 reps18_46 :=
    close reps18_46 [x0,x1,x3,x33,x34,x35,x12,x21,x51,x52,x53,x15,x24,x16,x25,x40,x60,x26,x41,x18,x42] [946151871716341401575525464670255, 946151871716341401575525464670254, 946151871716341401575525464670257, 946151871716341401575525464670256] sub18_46 (by decide +kernel)
  theorem end18_46_6 : Remainder graph18_46.1 s18_46_6 18 reps18_46 := by
    apply split_at [x2]
    have h : ends graph18_46.1 s18_46_6 [x2] = [u18_46_6x0,u18_46_6x1,u18_46_6x2,u18_46_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_6x0,List.forall_mem_cons.mpr ⟨end18_46_6x1,List.forall_mem_cons.mpr ⟨end18_46_6x2,List.forall_mem_cons.mpr ⟨end18_46_6x3,(by simp)⟩⟩⟩⟩
  private theorem end18_46_7x0 : Remainder graph18_46.1 u18_46_7x0 18 reps18_46 :=
    close reps18_46 [x2,x0,x3,x60,x34,x41,x25,x11,x21,x22,x23,x16,x33,x40,x46,x18,x35,x42,x48] [946013222432457947326219422793941, 946013222432457947326219422793940, 946013222432457947326219422793937, 946013222432457947326219422793936, 946013222715799936298399142248657, 946013222715799936298399142248656, 946013222715799936298399142248661, 946013222715799936298399142248660] sub18_46 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_46_7x1 : Remainder graph18_46.1 u18_46_7x1 18 reps18_46 :=
    close reps18_46 [x60,x0,x1,x3,x26,x33,x35,x12,x21,x31,x16,x25,x40,x46,x18,x42,x48,x11,x13,x14,x23,x38] [946151871716341401575525464670218, 946151871716341401575525464670219, 946151871716341401575525464670221, 946151871716341401575525464670220, 946013222715799936298399142248664, 946013222715799936298399142248665, 946151871716341401575525464670217, 946151871716341401575525464670216, 946013222715799936298399142248667, 946013222715799936298399142248666] sub18_46 (by decide +kernel)
  private theorem end18_46_7x2 : Remainder graph18_46.1 u18_46_7x2 18 reps18_46 :=
    close reps18_46 [x60,x0,x1,x2,x26,x40,x42,x13,x22,x38,x16,x25,x33,x46,x18,x35,x48,x11,x12,x14,x23,x31] [946151871999683390547705184124938, 946151871999683390547705184124939, 946151871999683390547705184124941, 946151871999683390547705184124940, 946013222432457947326219422793944, 946013222432457947326219422793945, 946151871999683390547705184124937, 946151871999683390547705184124936, 946013222432457947326219422793947, 946013222432457947326219422793946] sub18_46 (by decide +kernel)
  theorem end18_46_7 : Remainder graph18_46.1 s18_46_7 18 reps18_46 := by
    apply split_at [x7]
    have h : ends graph18_46.1 s18_46_7 [x7] = [u18_46_7x0,u18_46_7x1,u18_46_7x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_7x0,List.forall_mem_cons.mpr ⟨end18_46_7x1,List.forall_mem_cons.mpr ⟨end18_46_7x2,(by simp)⟩⟩⟩
  private theorem end18_46_8x0 : Remainder graph18_46.1 u18_46_8x0 18 reps18_46 :=
    close reps18_46 [x2,x0,x3,x34,x41,x25,x11,x21,x22,x23,x57,x16,x33,x40,x18,x35,x42,x48] [946013222432457947326219422793971, 946013222432457947326219422793970, 946013222715799936298399142248690, 946013222715799936298399142248691] sub18_46 (by decide +kernel)
  private theorem end18_46_8x1x0 : Remainder graph18_46.1 u18_46_8x1x0 18 reps18_46 :=
    close reps18_46 [x3,x26,x41,x47,x12,x16,x18,x13,x14,x21,x25,x22,x23,x33,x35,x57,x42,x48] [946151871716341401575525464670209, 946151871716341401575525464670208, 946151871716341401575525464670210, 946151871716341401575525464670211] sub18_46 (by decide +kernel)
  private theorem end18_46_8x1x1 : Remainder graph18_46.1 u18_46_8x1x1 18 reps18_46 :=
    close reps18_46 [x1,x41,x26,x47,x12,x16,x18,x11,x14,x33,x35,x21,x31,x40,x42] [946013222715799936298399142248696, 946013222715799936298399142248697, 946151871716341401575525464670215, 946151871716341401575525464670214] sub18_46 (by decide +kernel)
  private theorem end18_46_8x1x2 : Remainder graph18_46.1 u18_46_8x1x2 18 reps18_46 :=
    close reps18_46 [x1,x47,x26,x41,x12,x16,x18,x11,x13,x31,x33,x35,x21,x48,x23,x38,x57,x25,x40] [946013222715799936298399142248693, 946013222715799936298399142248692, 946013222715799936298399142248695, 946013222715799936298399142248694] sub18_46 (by decide +kernel)
  private theorem end18_46_8x1 : Remainder graph18_46.1 u18_46_8x1 18 reps18_46 := by
    apply split_at [x0]
    have h : ends graph18_46.1 u18_46_8x1 [x0] = [u18_46_8x1x0,u18_46_8x1x1,u18_46_8x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_8x1x0,List.forall_mem_cons.mpr ⟨end18_46_8x1x1,List.forall_mem_cons.mpr ⟨end18_46_8x1x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_46_8x2x0 : Remainder graph18_46.1 u18_46_8x2x0 18 reps18_46 :=
    close reps18_46 [x2,x26,x34,x47,x13,x16,x18,x12,x14,x22,x25,x21,x23,x40,x42,x57,x35,x48] [946151871999683390547705184124929, 946151871999683390547705184124928, 946151871999683390547705184124930, 946151871999683390547705184124931] sub18_46 (by decide +kernel)
  private theorem end18_46_8x2x1 : Remainder graph18_46.1 u18_46_8x2x1 18 reps18_46 :=
    close reps18_46 [x1,x34,x26,x47,x13,x16,x18,x11,x14,x33,x35,x21,x31,x40,x42,x22,x38] [946013222432457947326219422793976, 946013222432457947326219422793977, 946151871999683390547705184124935, 946151871999683390547705184124934] sub18_46 (by decide +kernel)
  private theorem end18_46_8x2x2 : Remainder graph18_46.1 u18_46_8x2x2 18 reps18_46 :=
    close reps18_46 [x1,x47,x26,x34,x13,x16,x18,x11,x12,x38,x40,x42,x22,x48,x23,x31,x57,x25,x33] [946013222432457947326219422793973, 946013222432457947326219422793972, 946013222432457947326219422793975, 946013222432457947326219422793974] sub18_46 (by decide +kernel)
  private theorem end18_46_8x2 : Remainder graph18_46.1 u18_46_8x2 18 reps18_46 := by
    apply split_at [x0]
    have h : ends graph18_46.1 u18_46_8x2 [x0] = [u18_46_8x2x0,u18_46_8x2x1,u18_46_8x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_8x2x0,List.forall_mem_cons.mpr ⟨end18_46_8x2x1,List.forall_mem_cons.mpr ⟨end18_46_8x2x2,(by simp)⟩⟩⟩
  private theorem end18_46_8x3 : Remainder graph18_46.1 u18_46_8x3 18 reps18_46 :=
    close reps18_46 [x2,x0,x1,x26,x34,x41,x48,x14,x23,x31,x38,x57,x16,x25,x33,x40,x18] [946151871999683390547705184124933, 946151871999683390547705184124932, 946151871716341401575525464670212, 946151871716341401575525464670213] sub18_46 (by decide +kernel)
  theorem end18_46_8 : Remainder graph18_46.1 s18_46_8 18 reps18_46 := by
    apply split_at [x7]
    have h : ends graph18_46.1 s18_46_8 [x7] = [u18_46_8x0,u18_46_8x1,u18_46_8x2,u18_46_8x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_8x0,List.forall_mem_cons.mpr ⟨end18_46_8x1,List.forall_mem_cons.mpr ⟨end18_46_8x2,List.forall_mem_cons.mpr ⟨end18_46_8x3,(by simp)⟩⟩⟩⟩
  private theorem end18_46_9x0 : Remainder graph18_46.1 u18_46_9x0 18 reps18_46 :=
    close reps18_46 [x4,x2,x3,x12,x14,x15,x26,x21,x22,x23,x24,x60,x41,x47,x52,x35,x42,x48,x53] [946151871999683390547705184125122, 946151871999683390547705184125123, 946151799464134213669697003716803, 946151799464134213669697003716802] sub18_46 (by decide +kernel)
  private theorem end18_46_9x1 : Remainder graph18_46.1 u18_46_9x1 18 reps18_46 :=
    close reps18_46 [x4,x1,x3,x11,x14,x15,x35,x21,x30,x31,x32,x60,x26,x41,x47,x52,x42] [946151871999683390547705184125124, 946151871999683390547705184125125, 946151799464134213669697003716805, 946151799464134213669697003716804] sub18_46 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_46_9x2 : Remainder graph18_46.1 u18_46_9x2 18 reps18_46 :=
    close reps18_46 [x1,x2,x3,x11,x12,x15,x47,x48,x23,x31,x38,x60,x26,x41,x52,x35,x42,x53,x22,x30,x39] [946151871999683390547705184125126, 946151871999683390547705184125127, 946151871999683390547705184125128, 946151871999683390547705184125129, 946151871716341401575525464670355, 946151871716341401575525464670354, 946151871716341401575525464670357, 946151871716341401575525464670356, 946151871999683390547705184125131, 946151871999683390547705184125130, 946151871999683390547705184125133, 946151871999683390547705184125132] sub18_46 (by decide +kernel)
  private theorem end18_46_9x3 : Remainder graph18_46.1 u18_46_9x3 18 reps18_46 :=
    close reps18_46 [x1,x2,x3,x11,x12,x14,x52,x53,x24,x32,x39,x60,x26,x41,x47,x35,x42,x48,x22,x30,x38] [946151799464134213669697003716806, 946151799464134213669697003716807, 946151799464134213669697003716808, 946151799464134213669697003716809, 946151799180792224697517284262035, 946151799180792224697517284262034, 946151799180792224697517284262037, 946151799180792224697517284262036, 946151799464134213669697003716811, 946151799464134213669697003716810, 946151799464134213669697003716813, 946151799464134213669697003716812] sub18_46 (by decide +kernel)
  theorem end18_46_9 : Remainder graph18_46.1 s18_46_9 18 reps18_46 := by
    apply split_at [x0]
    have h : ends graph18_46.1 s18_46_9 [x0] = [u18_46_9x0,u18_46_9x1,u18_46_9x2,u18_46_9x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_9x0,List.forall_mem_cons.mpr ⟨end18_46_9x1,List.forall_mem_cons.mpr ⟨end18_46_9x2,List.forall_mem_cons.mpr ⟨end18_46_9x3,(by simp)⟩⟩⟩⟩
  private theorem end18_46_10x0 : Remainder graph18_46.1 u18_46_10x0 18 reps18_46 :=
    close reps18_46 [x0,x11,x14,x60,x42,x53,x2,x1,x3,x4,x21,x30,x31,x32,x26,x41,x47,x52,x22,x23,x24,x38,x45] [946151871999683390547705184125111, 946151799464134213669697003716782, 946151871999683390547705184125108, 946151871999683390547705184125110, 946151871999683390547705184125109, 946151799464134213669697003716783, 946151871999683390547705184125112, 946151871716341401575525464670350, 946151871999683390547705184125113, 946151871999683390547705184125114, 946151871999683390547705184125115, 946151871716341401575525464670351] sub18_46 (by decide +kernel)
  private theorem end18_46_10x1 : Remainder graph18_46.1 u18_46_10x1 18 reps18_46 :=
    close reps18_46 [x60,x0,x11,x12,x35,x1,x2,x3,x4,x56,x25,x33,x40,x46,x26,x41,x47,x21,x22,x23,x30,x31,x38] [946151871999683390547705184125117, 946151871999683390547705184125118, 946151871999683390547705184125119, 946151799464134213669697003716787, 946151871999683390547705184125120, 946151871999683390547705184125121, 946151799464134213669697003716784, 946151799464134213669697003716785, 946151871999683390547705184125116, 946151799464134213669697003716786, 946151871716341401575525464670352, 946151871716341401575525464670353] sub18_46 (by decide +kernel)
  theorem end18_46_10 : Remainder graph18_46.1 s18_46_10 18 reps18_46 := by
    apply split_at [x18]
    have h : ends graph18_46.1 s18_46_10 [x18] = [u18_46_10x0,u18_46_10x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_10x0,List.forall_mem_cons.mpr ⟨end18_46_10x1,(by simp)⟩⟩
  private theorem end18_46_11x0 : Remainder graph18_46.1 u18_46_11x0 18 reps18_46 :=
    close reps18_46 [x0,x2,x3,x60,x41,x52,x11,x12,x14,x15,x21,x22,x23,x24,x35,x42,x48,x30,x31,x32,x38,x45] [946013222432457947326219422793889, 946013222432457947326219422793888, 946013222432457947326219422793887, 946013222432457947326219422793886, 946013222432457947326219422793885, 946013222432457947326219422793884, 946013222432457947326219422793883, 946013222432457947326219422793882, 946013222432457947326219422793881, 946013222432457947326219422793880, 946013222432457947326219422793879, 946013222432457947326219422793878] sub18_46 (by decide +kernel)
  private theorem end18_46_11x1 : Remainder graph18_46.1 u18_46_11x1 18 reps18_46 :=
    close reps18_46 [x60,x0,x1,x2,x26,x11,x12,x14,x42,x22,x30,x38,x39,x35,x48,x21,x23,x31,x32,x45] [946151871999683390547705184125098, 946151871999683390547705184125099, 946151871999683390547705184125100, 946151871999683390547705184125101, 946013222432457947326219422793895, 946013222432457947326219422793894, 946151871999683390547705184125096, 946151871999683390547705184125097, 946013222432457947326219422793893, 946013222432457947326219422793892, 946013222432457947326219422793891, 946013222432457947326219422793890] sub18_46 (by decide +kernel)
  theorem end18_46_11 : Remainder graph18_46.1 s18_46_11 18 reps18_46 := by
    apply split_at [x7]
    have h : ends graph18_46.1 s18_46_11 [x7] = [u18_46_11x0,u18_46_11x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_46_11x0,List.forall_mem_cons.mpr ⟨end18_46_11x1,(by simp)⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_46_0 : Remainder graph18_46.1 s18_46_12 18 reps18_46 := by
    apply branch18_46_0
    unfold kids18_46_0
    exact List.forall_mem_cons.mpr ⟨end18_46_0,List.forall_mem_cons.mpr ⟨end18_46_1,List.forall_mem_cons.mpr ⟨end18_46_2,List.forall_mem_cons.mpr ⟨end18_46_3,List.forall_mem_cons.mpr ⟨end18_46_4,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_46_1 : Remainder graph18_46.1 s18_46_13 18 reps18_46 := by
    apply branch18_46_1
    unfold kids18_46_1
    exact List.forall_mem_cons.mpr ⟨end18_46_5,List.forall_mem_cons.mpr ⟨end18_46_6,List.forall_mem_cons.mpr ⟨end18_46_7,List.forall_mem_cons.mpr ⟨end18_46_8,(by simp)⟩⟩⟩⟩
  private theorem joined18_46_2 : Remainder graph18_46.1 s18_46_14 18 reps18_46 := by
    apply branch18_46_2
    unfold kids18_46_2
    exact List.forall_mem_cons.mpr ⟨end18_46_9,List.forall_mem_cons.mpr ⟨end18_46_10,List.forall_mem_cons.mpr ⟨end18_46_11,(by simp)⟩⟩⟩
  private theorem joined18_46_3 : Remainder graph18_46.1 s18_46_15 18 reps18_46 := by
    apply branch18_46_3
    unfold kids18_46_3
    exact List.forall_mem_cons.mpr ⟨joined18_46_0,List.forall_mem_cons.mpr ⟨joined18_46_1,List.forall_mem_cons.mpr ⟨joined18_46_2,(by simp)⟩⟩⟩
end
theorem checked18_46 : Pack.Checked graph18_46.1 18 reps18_46 :=
  Orchard.Stage.finish joined18_46_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_46LLLL : passes 18 ((((reps18_46.take 125).take 62).take 31).take 15) = true := by decide +kernel
  private theorem good18_46LLLR : passes 18 ((((reps18_46.take 125).take 62).take 31).drop 15) = true := by decide +kernel
  private theorem good18_46LLL : passes 18 (((reps18_46.take 125).take 62).take 31) = true := divide 15 good18_46LLLL good18_46LLLR
  private theorem good18_46LLRL : passes 18 ((((reps18_46.take 125).take 62).drop 31).take 15) = true := by decide +kernel
  private theorem good18_46LLRR : passes 18 ((((reps18_46.take 125).take 62).drop 31).drop 15) = true := by decide +kernel
  private theorem good18_46LLR : passes 18 (((reps18_46.take 125).take 62).drop 31) = true := divide 15 good18_46LLRL good18_46LLRR
  private theorem good18_46LL : passes 18 ((reps18_46.take 125).take 62) = true := divide 31 good18_46LLL good18_46LLR
  private theorem good18_46LRLL : passes 18 ((((reps18_46.take 125).drop 62).take 31).take 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_46LRLR : passes 18 ((((reps18_46.take 125).drop 62).take 31).drop 15) = true := by decide +kernel
  private theorem good18_46LRL : passes 18 (((reps18_46.take 125).drop 62).take 31) = true := divide 15 good18_46LRLL good18_46LRLR
  private theorem good18_46LRRL : passes 18 ((((reps18_46.take 125).drop 62).drop 31).take 16) = true := by decide +kernel
  private theorem good18_46LRRR : passes 18 ((((reps18_46.take 125).drop 62).drop 31).drop 16) = true := by decide +kernel
  private theorem good18_46LRR : passes 18 (((reps18_46.take 125).drop 62).drop 31) = true := divide 16 good18_46LRRL good18_46LRRR
  private theorem good18_46LR : passes 18 ((reps18_46.take 125).drop 62) = true := divide 31 good18_46LRL good18_46LRR
  private theorem good18_46L : passes 18 (reps18_46.take 125) = true := divide 62 good18_46LL good18_46LR
  private theorem good18_46RLLL : passes 18 ((((reps18_46.drop 125).take 62).take 31).take 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_46RLLR : passes 18 ((((reps18_46.drop 125).take 62).take 31).drop 15) = true := by decide +kernel
  private theorem good18_46RLL : passes 18 (((reps18_46.drop 125).take 62).take 31) = true := divide 15 good18_46RLLL good18_46RLLR
  private theorem good18_46RLRL : passes 18 ((((reps18_46.drop 125).take 62).drop 31).take 15) = true := by decide +kernel
  private theorem good18_46RLRR : passes 18 ((((reps18_46.drop 125).take 62).drop 31).drop 15) = true := by decide +kernel
  private theorem good18_46RLR : passes 18 (((reps18_46.drop 125).take 62).drop 31) = true := divide 15 good18_46RLRL good18_46RLRR
  private theorem good18_46RL : passes 18 ((reps18_46.drop 125).take 62) = true := divide 31 good18_46RLL good18_46RLR
  private theorem good18_46RRLL : passes 18 ((((reps18_46.drop 125).drop 62).take 31).take 15) = true := by decide +kernel
  private theorem good18_46RRLR : passes 18 ((((reps18_46.drop 125).drop 62).take 31).drop 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_46RRL : passes 18 (((reps18_46.drop 125).drop 62).take 31) = true := divide 15 good18_46RRLL good18_46RRLR
  private theorem good18_46RRRL : passes 18 ((((reps18_46.drop 125).drop 62).drop 31).take 16) = true := by decide +kernel
  private theorem good18_46RRRR : passes 18 ((((reps18_46.drop 125).drop 62).drop 31).drop 16) = true := by decide +kernel
  private theorem good18_46RRR : passes 18 (((reps18_46.drop 125).drop 62).drop 31) = true := divide 16 good18_46RRRL good18_46RRRR
  private theorem good18_46RR : passes 18 ((reps18_46.drop 125).drop 62) = true := divide 31 good18_46RRL good18_46RRR
  private theorem good18_46R : passes 18 (reps18_46.drop 125) = true := divide 62 good18_46RL good18_46RR
  private theorem good18_46 : passes 18 reps18_46 = true := divide 125 good18_46L good18_46R
end
theorem valid18_46 : ∀ k ∈ reps18_46, Packing (Keys.row 18 k) := sound good18_46
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_46 : List Nat := []
def set18_46_0 : List Pair := (Classify.Pack.Term.reps18_46.drop 0).zip [.s 0x1110100011100410101000101000804010600020044204401520024005001b0012a0018,.s 0x10000090111000100020101110008040026010200060166006402d0085011200138021a,.a 0xb1a34a065791347716236248380425f45100123512350 0x2006012a 1 [0x210081030c0c00004569,0x2080c1000289a],.a 0xb1a34a065791345714234806282536f61500123512350 0xc0000000 13 [0x3228054401686036040300002020006679,0x30080140000278b,0xc20800c0000289a],.a 0xb1a34a065791637714266358480523f51200132413240 0x20000246 1 [0xc00001459,0x80000178b],.s 0x8000c0003000500710504010c111002411004000406000271050e050801610006029f,.s 0x100000300000009001c040600040002000300b100200560000001140040022000020096,.s 0x300080005004d00040004000201030298001005910001003a04010208004800be]
def set18_46_8 : List Pair := (Classify.Pack.Term.reps18_46.drop 8).zip [.s 0x30003000302050002030001600084001e000c01900056020a01000100032e0007,.s 0x501000006010100030042010000060122080a0044004601501812020601d201400000,.s 0x110003000000410003000000030006002200900006110000f001460800010001040201,.s 0x108000900110103014300001100080400200206000c0196115600280c50110801080312,.s 0x4080000040401480014004e05700000020320000000020000080014065502480040060b,.s 0x10a0100000d0000010c04141002030202900040001006210026000412f00014129b,.s 0x101000103030301010303000101440084008000660024014800640118007000240316,.a 0xb1a37a065791635712868052362534f51400132413240 0x80020000 11 [0x90c040400810003479,0x8020540000248b,0x101000189a]]
def set18_46_16 : List Pair := (Classify.Pack.Term.reps18_46.drop 16).zip [.s 0x800102120505001106001000000041028000050001104105e60118000811040834,.s 0x100000013031409940604000400120582003100400a240439040c00080161190e089c,.s 0x1000900000305001503040406090200820220004001250a81012800080469100408af,.a 0xb1a37a065991734805237264561435f51200132413240 0x60040246 2 [0x100000148b,0x2420001689,0x1c0000178a],.s 0x2000500030005010000040004001801630a15000403050278013a001001110106098e,.a 0xb1a37a065991438805267152461345f52300123412340 0x20060000 1 [0x2100c30002679,0x80000178a],.s 0x100000120002409210504050401320301000000010a25080000fa0010001101061dbc,.s 0x100050300000500010403200020001802230201004000040029083400080059010810ba]
def set18_46_24 : List Pair := (Classify.Pack.Term.reps18_46.drop 24).zip [.s 0x3000000090000004900000003054201100024000005500506000a0500000200120514,.s 0x302050202030100020200001002e80050003a000c01c200500918010601fa014a020d,.s 0x5008100130a000011038105210a86081a01040a420c0200300920000000020016001e,.s 0x30312030000100004010500020864011a0120004208220016026000000292012e0116,.s 0x140000008102430905008400200006091201120a062000014603840800000a01340000,.s 0x10201840102120102031003020100660824098400000060010a00ba005601d200660200,.s 0x1011000210300000300030002010000a20022094400200076084200080144091b,.s 0x2000000010211000000000010208000006012000000906010a01242806006a007a090a]
def set18_46_32 : List Pair := (Classify.Pack.Term.reps18_46.drop 32).zip [.s 0x1001000050300000103000000001000830409005009810021083c08050261014c1006,.s 0x300080304004902040506000201800038001005990008090a04010690015002a0,.s 0x1010100100303001303020d080012098004a0006406240040030a0015006009541c99,.a 0xb1a38a065891435804277153661245f42300132513250 0x40060000 7 [0x80000147b,0xa181810002689,0x810181000279a],.a 0xb1a38a065791736723868052461425f51300123412340 0x40060000 3 [0x6181420002459,0x80000147b,0x80000189a],.s 0x110003031001920601000105820030000e00120994010001780800010a11b80d06,.a 0xb1a38a065791435713828054661523f52400123412340 0x40040000 1 [0x1400001679,0xc0000189a],.s 0x2021000100314008406040a00001800e3020000100484000008100810026109000096]
def set18_46_40 : List Pair := (Classify.Pack.Term.reps18_46.drop 40).zip [.s 0x100000013001400910504090200120502043100400a240039040e0008016009141c9e,.s 0x2010b0103000100000001030201660916003a00060100087801580050013200a80711,.a 0xb1a38a065991437805247152661345f52300123412340 0x60040126 1 [0x24302820002689,0x24101c0000278a],.s 0x1000100160020000000000030300200012002000000906002a010c001811320110081e,.s 0x1000210200000500040302001000210221000409040060001408080220111004bd,.s 0x4040101020500000500040066002001022014000402240075050a0058011900000497,.s 0x50004000400060000000302090000010100010134000002080102002d,.s 0x1100000800000e09000000030200010000020400050130000006010018000d]
def set18_46_48 : List Pair := (Classify.Pack.Term.reps18_46.drop 48).zip [.s 0x5000400040005000001010001000000030209003500000209001d0102,.s 0x1100000800000d0a00000002040005000003020001003100000601000d0028,.s 0x1000100001000108060900000002020000000000000031010600050268005c0205,.s 0x50003030000010300030300110062000a10220006002403f40164000000000114010c,.s 0x100000103040020040e0112000002020229000001010658090a00410039014e002a,.s 0x900070504030501100244044c110002600a08002400650249002e03000278110c0006,.s 0x300010101010001010000000200020001009100200060004901180045004901480093,.s 0x5001001100001010009000806001001011000002000650230002400450049015e0593]
def set18_46_56 : List Pair := (Classify.Pack.Term.reps18_46.drop 56).zip [.s 0x50003054014000007114a011600100201003300012010000d03fa0004014903160ab9,.s 0x23002200060406110c00410000006500080000020308300a20120000210014010a,.s 0x3002300601109014000000300202000820118000c0090044201301400002000140004,.s 0x250024000c004611000066000000000a0300000004041100321400022003020801,.s 0x301080005006104040002000000410209000000490008013a054100000142002e,.s 0x4210282010a03080244010900350021134804681000026010b0080d05e002380419213a,.s 0x50500000400050005000e0052001001030a2000010104001000da00080021010000bb,.s 0x505100014000405040004087400100201080200010801020401fa00040168001e01b7]
def set18_46_64 : List Pair := (Classify.Pack.Term.reps18_46.drop 64).zip [.s 0x303010104000001010000014001000062041800000141003900280305007801580305,.a 0xb1a37a085691435823577124640352f36100152615260 0xe0020000 2 [0x38101000000248b,0x74402ac3025c2019c10004689,0x382008c1000279a],.s 0x50001008000000800098101110004100201020206000003e0003200800130091a011f,.s 0x311030000210287030600020008008202b1040c0a91002009100c80000010100a37,.s 0x21008110021081002105031100044200060826040a112809e210f20586114200500617,.s 0x100200180020009010a000000080808810008080001430019102000a4006908004873,.s 0x10001001150000030103040000003209220409000001180a3109200005007808581237,.s 0x40005008002030a020008000401800c80080400040271010000810019014a01af]
def set18_46_72 : List Pair := (Classify.Pack.Term.reps18_46.drop 72).zip [.s 0xc111821002000000001b0100440184080208220000111a084c1180080a01880015,.s 0x4011000482000300210321000401a20002042203000802106e1480010a0004091f,.s 0xc0110010810221060011000808042000000422000210f100021480101110050a36,.s 0x5000000860082022106090a000061066400840c00000100611a35050010100001436b,.s 0x900000000080000000011000000010401000100001003000300300000002102100107,.s 0x500110000004202810003001000040106108604060806033200640c8000000032001d,.s 0x300000000000000030000010000010004003000000014011100240000002102110301,.s 0x1000100123000003200f0200000524001a002400000128093211080006007810700e03]
def set18_46_80 : List Pair := (Classify.Pack.Term.reps18_46.drop 80).zip [.s 0x110040028100000002030000000082002104090908008010d00c80000100040830,.s 0x2002000040000011000000540000614030039000000000001001a1200006809080202,.s 0x2000c01105008101111100044001041401080814210049204008f806000030001e0924,.s 0x1200000028100000300020000001088000804210000000810d014a400510a000011,.s 0x1010100010005000501040004000201000005000400640054000e00400159010010ad,.s 0x2002100410003090100080002003002420090000402010871092609040079001204b8,.s 0x30120054400000c00012100000011034108010000006208000a190940000104112952,.s 0x2000040005120100050004084a011401030210000412000278010800040078091e089d]
def set18_46_88 : List Pair := (Classify.Pack.Term.reps18_46.drop 88).zip [.s 0x900000000000000110000000204000001022400000005110100300000010101100027,.s 0x3000000000001000000000004000803230010000002110310000600000201001c0326,.s 0x9000100000381000202000002000000810019040c00c110110130008000310202001c,.s 0xc0000000c008100400080004011100000040006010001000100ec06000400010041af,.s 0x60306002400000811000000010278066004280000060101210a20090000210213101b,.s 0x1000100030003000200000002000000b0000400040054020600010001015c00b2,.s 0x1100840030000109000881090110090800080502030201003502eb0a800130000c0133,.s 0x90081012003240aa50c86030408120822008106010041003819dc0a050250055244a4]
def set18_46_96 : List Pair := (Classify.Pack.Term.reps18_46.drop 96).zip [.a 0xb1a38a0856916348246760423f4510712350132513250 0x20020468 1 [0x2040c0000279a],.s 0x90085000400001181100000000031000102010406120208e2001b0080081801190131,.s 0x9000505050000038702060020012003810a81040c00c0123401180080000100020036,.s 0x1000201a00a100192068000010d82083a000a0a000150010a01480a28007810ba0d09,.s 0xa10a1400900684000008000c8200090a000100000008080a08000800024011,.s 0x2000800a0000100200090000090c8108080800060400101008008000110002417a,.s 0x100100040000103000280000000020083000802100981000909380a850060014c4093,.s 0x1000000040002000220482000a09100000108802000604002001000a84006000044a23]
def set18_46_104 : List Pair := (Classify.Pack.Term.reps18_46.drop 104).zip [.s 0x1100052000303000281000002000880003802220002003804000aa0000112000865,.a 0xb1a38a08579173582756f736034012461520152615260 0x20000000 2 [0xc00001489],.s 0x21142400a10c0000a018240828000008000a0010110000010c0a010001005e4015,.s 0x100221124002000060284180000381005018c0200022208600a010a8400611005105d,.s 0x8050000800c0200080220002109801000080000220001020100800889021a504b,.s 0x410000110003060287000008020280038402220000000801181280001000040014,.a 0xb1a38a08579173482467f723046051612350132513250 0x20000000 2 [0x800001589],.s 0x500000000000000020000001800100203001100000201000100300000001002060222]
def set18_46_112 : List Pair := (Classify.Pack.Term.reps18_46.drop 112).zip [.s 0x300000000000000010000010200020103003000000018001001120000001001060225,.s 0x300000000000000040000000201140302003000000014001001040000020000160121,.s 0x20022000a0000005200000000140a0072001a00000500040001001400002200020201,.a 0xb1a38a08599143782745f715046023612350132513250 0xc0000000 42 [0x4080280000247b,0x70805e0814c0000367a],.s 0x8001000002020012000200030100a2001a0004100000420120010400c4084a003c021f,.s 0x110040000003000280000200000082002102080908008008080a800001000440b8,.a 0xb1a38a08599173482745f735056012614230132413240 0x20040000 2 [0xc00001689],.s 0x12000000300000002800100000010820008022000000008080812a4005100084292]
def set18_46_120 : List Pair := (Classify.Pack.Term.reps18_46.drop 120).zip [.s 0x10120000003000201028100000100108900080222000300380a3912a4006110010210,.s 0x11000000040002003000280010808220482000102200601000100280aa40061010c4cb2,.s 0x1100000004400010300028101000a100280000802220003003800290aa400611a0c0011,.s 0x110006408200300028100080230068410080221064000001ad80ac000200001204f,.a 0xb1a38a08599143782457f712046053615230132513250 0x20040138 2 [0xc0000167a],.s 0x20022002211400000000009050009086100090000020300020c30180001210000090c,.a 0xb1a38a08599143782457f712040356361520152615260 0x20040000 4 [0xc0000147b],.a 0xb1a38a08599163782657f712060534514230132413240 0x20040000 2 [0xc00001489]]
def set18_46_128 : List Pair := (Classify.Pack.Term.reps18_46.drop 128).zip [.s 0x3010100000121002104800500000001421805020400650040092a03c1011100404890,.s 0x1820100012208011100008109090020004110111203024100340cfa036008290014282b,.s 0x100421122004003060287010020420280028802221842002a00380a800032010c0012,.s 0x4411240041030602862042000003800a8102201844003100080a80000101144092,.a 0xb1a38a08599173682657f723060514512340132413240 0x20000000 2 [0x800001489],.s 0x5052100400021032404860044002000030a8002200c41004809340a80020000084092,.s 0x500000000000000010000001400100301000500000001021400300000010100160121,.a 0xb1a38a0859916348245660423f4510712350132513250 0xe0000468 66 [0xbc101f00000247b,0xbc3031c202fc1000367a]]
def set18_46_136 : List Pair := (Classify.Pack.Term.reps18_46.drop 136).zip [.s 0x50509000900c20480004a040a00001234020400450540010a06800100020a40b6,.s 0x900050509000900d0048100400002000211040206004414420938068001022102001e,.s 0x1000195040000461100008100440235080103041200002008d300030a6008080019012e,.s 0x900850004110c009104050044100c000100011000020208b8001c0084086900190262,.s 0x60005030c008104860146000400430a89020800080481091c03800200010c42b4,.a 0xb1a38a0859914368245660412f4530715230132513250 0x60020468 6 [0xc10200000247b,0x82000167a],.s 0x110005002400a209000900007100080200101002010028002104c8000402500408011a,.s 0x4101000100010621000000000d10040241000401050060002104d82144015804182525]
def set18_46_144 : List Pair := (Classify.Pack.Term.reps18_46.drop 144).zip [.s 0x5010001040005020000490254000503090200003202701211029002440051080c205e,.a 0xb1348a081691734825377264560435f41200152315230 0xc0040000 19 [0x1408076080e80000359a,0x50802d0c0b4100ec10004689,0xa0803208080000037ab],.s 0x5001201200005030000540900000c02090229000003611211089d0a04025006090458,.s 0x410042000821000241000000051005000902392410016100300215000004080201036c,.s 0x10002010000000100000002000005003100010100000000790004007901050434,.s 0x1000201000000000002000200000500390001000100000070000400700301043d,.s 0x8000900060052003100010102010400060426050c0010101204120008006800bc0c18,.s 0x10028018b0008016a110101020002090c002a05280422102210501000017201a6090c]
def set18_46_152 : List Pair := (Classify.Pack.Term.reps18_46.drop 152).zip [.s 0x200030000031202130300020305e40020003005000002002200f20008006a00100c03,.a 0xb1438a061591635120377258662345f24800345834580 0x40000129 1 [0x20c0c101010003479,0x1860508040810000047ab],.s 0x800000001001100600000000300000002010805060008000000060408006001040407,.a 0xb1438a061591346120677238468235f24500345834580 0x20060000 1 [0xc00001579],.s 0x4050a001200010942008701200906051641c6000c00161282015e0404006000240503,.s 0x100000102000101070000010101040010020a002e00200000010c0004007a023c0215,.s 0x900010000004600050001010400000302000a000a120002d60400031000280815,.a 0xb1438a061591634120377248662345f25800354835480 0x80060000 3 [0x8200e0c090402010004579,0x4080102010000037ab,0x40803020380000389a]]
def set18_46_160 : List Pair := (Classify.Pack.Term.reps18_46.drop 160).zip [.s 0x10100000002001101060000010208000022030a09040022000002480044005001280408,.s 0x50503001100000005008200120a06010442c80908002400902222000003000002050b,.s 0xb00030000014d012d03000500003203e10211032d0031003000700408016800021c0b,.s 0x505000000000c010800800540002001000001002000350080004802000410000a04b9,.s 0x1000000010008000800000500040001000600002100200000012400040071011e0402,.s 0x100000001000b010b00000502050201000628002c00200000020e00040071021c062e,.s 0x4050500000004020500a00026011202000220000400040081018000080069021e012b,.s 0x20005000b01080055001000c2050a06610021030c0409000105d60700007005140598]
def set18_46_168 : List Pair := (Classify.Pack.Term.reps18_46.drop 168).zip [.s 0x14b21000041000300001003000601020232284210040000014608001130010e010b,.s 0x4100002001000a000a20030442010a140004ac02020150010011c0024600ca00440704,.s 0x300090202000900180203050000c200420890000a006201120172010609c20140011d,.s 0x1002100410002000000000800000a00020808003000000004004000180100000c,.s 0x500080001000a000a0020004200000302003902000455001002000041090802582090,.s 0x9000d0009004b00620002001a000a030300a8040106541110037004400c080300029c,.s 0x10001200020002000002000000003a000408000800000000000006006a00540004,.s 0x4101000101010300002100021200040304000e011c003a003000602044015a0104051e]
def set18_46_176 : List Pair := (Classify.Pack.Term.reps18_46.drop 176).zip [.s 0x1000010000000320801010001030900090001260906081400a0001400a60062014c0d08,.s 0x900210063120100470005030110040228030a000c0432121201781002001002740005,.s 0x9000400241200014400041056020a02200a20110006101210000800040061110e0393,.s 0x10000c0501011300000102092005021001002c08000000010e00050469024a062b,.s 0x100080009004000000003000000020108002005060000000a0408003001020207,.s 0x80109004000000003004000020104010000020000000a050005620104040d,.s 0x301060102000301030300001003c80170013a012a01500030096601460050015e0c0c,.s 0x20110022308040000011203021112013808020014000003440046007a0150091c]
def set18_46_184 : List Pair := (Classify.Pack.Term.reps18_46.drop 184).zip [.s 0x110002000405c20304090000510114026102100301002106200cd2090000380505086b,.s 0xc0000090005020044001400d0200d02040205020212000040041200040340030d291f,.s 0x501000128054009090041001100d20001080106230003006300f00840000101102a29,.s 0x5001004020901000a000004110003041308000000100b023000010421055a0471,.s 0x10008010900400000040005000000000100140020000000040408043800040102,.s 0x2000620a00012300000703006410100126051201000000010009000068050a0c0e,.s 0x30102020800230000000204600010012a051200600000002201480002012a081f,.a 0xb1438a0816917368265772346f6051512340132413240 0x20000567 1 [0x800001489]]
def set18_46_192 : List Pair := (Classify.Pack.Term.reps18_46.drop 192).zip [.s 0x1000200911011300000500020105041009003408000000020d000104080249057e,.s 0x50000000c000004610009050900c10201010000110410001102b80001060800430314,.s 0x500130108050a08430021034300200d0a083c060a047000120176000601720178020f,.s 0x1104000041000600000021000400000202080808020000002a004001001018001d,.s 0x2110105030a0800000000000c4200200221020904240000107200440450001c2001,.s 0x90010001401410345000401020030000002230c0108611210016400040078000c05b8,.a 0xb1438a081993648825677132460412f45300152315230 0x80040000 1 [0x20404c1000256a,0x40a0204010181408030204800006579,0x20100017ab],.s 0x90300020600000347000500000231002500300402120002f308080040000101080113]
def set18_46_200 : List Pair := (Classify.Pack.Term.reps18_46.drop 200).zip [.s 0x2000200040202000002410100002400310200000004030c02004001290205007d,.s 0x2021200400002000000000200082400250800000000010a000040003901012054,.s 0x21200400312080000000500000000200421080004240000000500400401021b2056,.s 0x2420002000a020a0000050000000464002120000021000000052140040106010076,.s 0x2010000000003000000030002003200020000004003030001000100400634,.s 0x201000000020000000003000200320002000000400501000100010040043e,.s 0x9080801030040004300010002000001080136010604202022010c0058010001be0506,.s 0x50300060106010b0203008200000466002049ce0012010400a018220008053801100215]
def set18_46_208 : List Pair := (Classify.Pack.Term.reps18_46.drop 208).zip [.s 0x101100001010910050104010001000200000200241022051a025a005602d802760307,.a 0xb1734a061591345120466257372485f23800354835480 0x60060000 1 [0x84028303020003689,0x180000179a,0x8000018ab],.s 0x1000900030309006b0003010201080068009e051c05380122001e010401da01020f12,.a 0xb1437a061591345120677248562534f23800354835480 0xa0060000 7 [0xd1408c40330c08c20004689,0xd0402c0000279a,0x604038000028ab],.s 0x4040800020100014200470121010600122006000600021200017e045400ca001c0404,.s 0x280002110908470000000000040110020a000004021406016210020008024a0116,.s 0x1000000010001004801130001030205020002061c042800060022040600d00070061f,.s 0x40401010201230004084300120b020130220c01140010011e2200005403f811320010]
def set18_46_216 : List Pair := (Classify.Pack.Term.reps18_46.drop 216).zip [.s 0x5040401020005001401420146002005020221002000210021056e025004210902149f,.s 0x9000a01000141000c0500020421000461020500240120122000180008013803080430,.s 0x20006000000010004020c0074011002e30001030100000200009c000502f100420b91,.s 0x11000c0305110401040054000003000609000000381218050a0200062001001223,.s 0x5040101030001000000640020003202020015020100210020046e00500108011804bd,.s 0x9080801060048014000040504002800400809020805282220081c01500410000a07ba,.s 0x100070120012100010a0500220126000608080824011c004e0022005603da114c0619,.s 0x10006000001020001030501290266010c090c0128014600120022011400d201160b01]
def set18_46_224 : List Pair := (Classify.Pack.Term.reps18_46.drop 224).zip [.s 0x120010026300000006000210040300003808000000010400000012030200760019,.s 0x6000200030000020600100066030c101601000000001400000012010200600911,.a 0xb1437a061791348782458053661524f52300123412340 0x20060000 1 [0x800001679],.s 0x5010001090109014b001100c3064401020002052a00000022006a0340003200160916,.s 0xa00090300006100000002006800100014050001460000000c0100110200060a1b,.s 0x3002100030a00000000020064080e000c090001520000000c0100000000060a0a,.s 0xc000c000c005100000546141400431200050000000000010603000000010a0202,.s 0x100002031101320703000004240008002600100936000001040808003a1110040f]
def set18_46_232 : List Pair := (Classify.Pack.Term.reps18_46.drop 232).zip [.s 0x8000a0309014b0000000000640800010001100014000000040410000a0016080b,.s 0x3000100640900010101020300080801c20421093109310030016c0808003800121826,.s 0x4000a0010000100040047110200000200013800000902002022000a0612c000680409,.s 0x2200420000021105000102090a0068080408100532002000000140000a00000c03,.s 0x9000708080040016507000004003a022002100440002022200808005805280018119a,.s 0x505001804090108115c00840404118200000a10040c000500a0010c0050110000080120,.s 0x5000a010a0049000004100140050e100604100334000001060140050a0424070b,.s 0x50000004303120033074100210626002200060a500026002200040800002010000018]
def set18_46_240 : List Pair := (Classify.Pack.Term.reps18_46.drop 240).zip [.s 0x100004030001040204000000200122060900100935000001040808003909100023,.s 0x8000c050c01650000005408000000000102100024000000040440000900162023,.s 0x1010001110010090101010100000001000100006600240840004a081400f0002a0101,.s 0x90200000300010003000000440906012600060000004a005a0100092001100115,.a 0xb1734a061993845723848052661435f51200132413240 0x20060000 1 [0x810001679,0x2040c000028ab],.s 0x2010c020c00440304014c000002210219042400000240001c02500419090e0b38,.s 0x50100040003000114035004100020072304010260002000090112005000190004308b,.s 0x3020100000311013106000100001005e1000800440320004800180018000918080c85]
def set18_46_248 : List Pair := (Classify.Pack.Term.reps18_46.drop 248).zip [.s 0x200020209010d0541000a0016011002c10231040803010409019a005402d9090c0997,.s 0x40018000400041118044010400120000002010208000104400180024512c1005c21bd]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_46_0 : good 18 openCases18_46 set18_46_0 = true := by decide +kernel
  private theorem pass18_46_8 : good 18 openCases18_46 set18_46_8 = true := by decide +kernel
  private theorem pass18_46_16 : good 18 openCases18_46 set18_46_16 = true := by decide +kernel
  private theorem pass18_46_24 : good 18 openCases18_46 set18_46_24 = true := by decide +kernel
  private theorem pass18_46_32 : good 18 openCases18_46 set18_46_32 = true := by decide +kernel
  private theorem pass18_46_40 : good 18 openCases18_46 set18_46_40 = true := by decide +kernel
  private theorem pass18_46_48 : good 18 openCases18_46 set18_46_48 = true := by decide +kernel
  private theorem pass18_46_56 : good 18 openCases18_46 set18_46_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_46_64 : good 18 openCases18_46 set18_46_64 = true := by decide +kernel
  private theorem pass18_46_72 : good 18 openCases18_46 set18_46_72 = true := by decide +kernel
  private theorem pass18_46_80 : good 18 openCases18_46 set18_46_80 = true := by decide +kernel
  private theorem pass18_46_88 : good 18 openCases18_46 set18_46_88 = true := by decide +kernel
  private theorem pass18_46_96 : good 18 openCases18_46 set18_46_96 = true := by decide +kernel
  private theorem pass18_46_104 : good 18 openCases18_46 set18_46_104 = true := by decide +kernel
  private theorem pass18_46_112 : good 18 openCases18_46 set18_46_112 = true := by decide +kernel
  private theorem pass18_46_120 : good 18 openCases18_46 set18_46_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_46_128 : good 18 openCases18_46 set18_46_128 = true := by decide +kernel
  private theorem pass18_46_136 : good 18 openCases18_46 set18_46_136 = true := by decide +kernel
  private theorem pass18_46_144 : good 18 openCases18_46 set18_46_144 = true := by decide +kernel
  private theorem pass18_46_152 : good 18 openCases18_46 set18_46_152 = true := by decide +kernel
  private theorem pass18_46_160 : good 18 openCases18_46 set18_46_160 = true := by decide +kernel
  private theorem pass18_46_168 : good 18 openCases18_46 set18_46_168 = true := by decide +kernel
  private theorem pass18_46_176 : good 18 openCases18_46 set18_46_176 = true := by decide +kernel
  private theorem pass18_46_184 : good 18 openCases18_46 set18_46_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_46_192 : good 18 openCases18_46 set18_46_192 = true := by decide +kernel
  private theorem pass18_46_200 : good 18 openCases18_46 set18_46_200 = true := by decide +kernel
  private theorem pass18_46_208 : good 18 openCases18_46 set18_46_208 = true := by decide +kernel
  private theorem pass18_46_216 : good 18 openCases18_46 set18_46_216 = true := by decide +kernel
  private theorem pass18_46_224 : good 18 openCases18_46 set18_46_224 = true := by decide +kernel
  private theorem pass18_46_232 : good 18 openCases18_46 set18_46_232 = true := by decide +kernel
  private theorem pass18_46_240 : good 18 openCases18_46 set18_46_240 = true := by decide +kernel
  private theorem pass18_46_248 : good 18 openCases18_46 set18_46_248 = true := by decide +kernel
end
def table18_46 := set18_46_0 ++ set18_46_8 ++ set18_46_16 ++ set18_46_24 ++ set18_46_32 ++ set18_46_40 ++ set18_46_48 ++ set18_46_56 ++ set18_46_64 ++ set18_46_72 ++ set18_46_80 ++ set18_46_88 ++ set18_46_96 ++ set18_46_104 ++ set18_46_112 ++ set18_46_120 ++ set18_46_128 ++ set18_46_136 ++ set18_46_144 ++ set18_46_152 ++ set18_46_160 ++ set18_46_168 ++ set18_46_176 ++ set18_46_184 ++ set18_46_192 ++ set18_46_200 ++ set18_46_208 ++ set18_46_216 ++ set18_46_224 ++ set18_46_232 ++ set18_46_240 ++ set18_46_248
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_46 : Eliminate 18 Classify.Pack.Term.reps18_46 openCases18_46 := by
  exact Audit.Short.finish table18_46 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_46_0 pass18_46_8) pass18_46_16) pass18_46_24) pass18_46_32) pass18_46_40) pass18_46_48) pass18_46_56) pass18_46_64) pass18_46_72) pass18_46_80) pass18_46_88) pass18_46_96) pass18_46_104) pass18_46_112) pass18_46_120) pass18_46_128) pass18_46_136) pass18_46_144) pass18_46_152) pass18_46_160) pass18_46_168) pass18_46_176) pass18_46_184) pass18_46_192) pass18_46_200) pass18_46_208) pass18_46_216) pass18_46_224) pass18_46_232) pass18_46_240) pass18_46_248) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_46 : List Nat := []
theorem final18_46 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_46 retained18_46 :=
  finish18 _ _ _ screened18_46 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_47 : Certificate := ([(0,7),(0,9),(0,11),(1,8),(2,10),(3,10),(4,10),(5,11),(6,11),(7,9),(7,11),(9,11)],[10,11,1,8,5,6,0,7,9,2,3,4],3719380,144)
end Orchard.Orbit
namespace Orchard.Stage
def s18_47_0 : List Triple := Classify.Keys.row 6 0x1ab28b34b08a59a67a
def s18_47_1 : List Triple := Classify.Keys.row 3 0x1ab28b34b
def s18_47_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_47_0 : List (List Triple) := [s18_47_0]
private def maps18_47_0 : List Nat := [943299658149211369435404286967808,945509381119335773234895316697088,943302134029280724674430252761088,946143206419440674657123556507648,945520522579647844364502910107648,945520449760756678514315010244608]
def kids18_47_1 : List (List Triple) := [s18_47_1]
private def maps18_47_1 : List Nat := [946013222715799936298399142248448,946013222698091061987637909782528,946013222131407084043279414591488,946151871415290538292585456467968,946151871981974516236943951659008,943299585330320203585216387104768]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_47_0 : allSteps graph18_47.1 kids18_47_0 (starPaths graph18_47.1 s18_47_1 0xb9876543210a 8) maps18_47_0 = true := by decide +kernel
  theorem branch18_47_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_47_0, Remainder graph18_47.1 B m keys) :
      Remainder graph18_47.1 s18_47_1 m keys :=
    reduce 0xb9876543210a 8 maps18_47_0 pass18_47_0 h
  private theorem pass18_47_1 : allSteps graph18_47.1 kids18_47_1 (starPaths graph18_47.1 s18_47_2 0xa9876543210b 6) maps18_47_1 = true := by decide +kernel
  theorem branch18_47_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_47_1, Remainder graph18_47.1 B m keys) :
      Remainder graph18_47.1 s18_47_2 m keys :=
    reduce 0xa9876543210b 6 maps18_47_1 pass18_47_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_47 : List Nat := [0x89a57a46845938b36727825624b2391ab16914713506a058034012,0x89a57a56846937834b28b2672452391ab15914713606a048035012,0x78a59a48b45638936726825724923b1ab16914713506a058034012,0x78a59a48945638b36726825724b2391ab16914713506a058034012,0x78a59a46845738b36928926724b2351ab15614913706a058034012,0x8ab57a47846936835928926724523b19a15614b13706a058034012,0x8ab57a48946736835927826924523b19a15614b13706a058034012]
theorem sub18_47 : reps18_47 ⊆ reps18_47 := fun _ h => h
private def u18_47_0x0 := Classify.Keys.row 7 0x1ab28b34b08a59a67a378
private def u18_47_0x1 := Classify.Keys.row 7 0x1ab28b34b08a59a67a478
private def u18_47_0x2 := Classify.Keys.row 7 0x1ab28b34b08a59a67a578
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_47_0x0 : Remainder graph18_47.1 u18_47_0x0 18 reps18_47 :=
    close reps18_47 [x60,x16,x25,x40,x41,x47,x2,x0,x1,x3,x4,x35,x12,x21,x31,x18,x27,x11,x13,x14,x22,x23] [943160935727677011742208160841733, 945509380835993784262715597242369, 943299585613662192557396106559489, 943160935727677011742208160841734, 945370731516692581391886146715653, 945370731516692581391886146715654, 943299585595953318246634874093568, 943302061476022673485660839886852, 943302060909338695541302344695811, 943302060891629821230540168511490] sub18_47 (by decide +kernel)
  private theorem end18_47_0x1 : Remainder graph18_47.1 u18_47_0x1 18 reps18_47 :=
    close reps18_47 [x60,x16,x25,x33,x34,x47,x3,x0,x1,x2,x4,x42,x13,x22,x38,x18,x27,x11,x12,x14,x21,x23] [943160936011019000714386936578053, 945509381119335773234895316697089, 943299585330320203585216387104769, 943160936011019000714386936578054, 945370731233350592419707370979333, 945370731233350592419707370979334, 943299585029269340302276378902528, 943302060909338695541302344695812, 943302061476022673485660839886851, 943302061174971810202718944247810] sub18_47 (by decide +kernel)
  private theorem end18_47_0x2 : Remainder graph18_47.1 u18_47_0x2 18 reps18_47 :=
    close reps18_47 [x33,x16,x25,x60,x34,x41,x4,x0,x1,x2,x3,x14,x23,x31,x38,x18,x27] [946143206401731800346362324041732, 945509381101626898924134084231168, 946143206100680937063420428402690, 946143206401731800346362324041731, 946143205817338948091241652666370, 946143205835047822402003828850691, 946143205835047822402003828850692, 945509380534942920979775589040128] sub18_47 (by decide +kernel)
  theorem end18_47_0 : Remainder graph18_47.1 s18_47_0 18 reps18_47 := by
    apply split_at [x56]
    have h : ends graph18_47.1 s18_47_0 [x56] = [u18_47_0x0,u18_47_0x1,u18_47_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_47_0x0,List.forall_mem_cons.mpr ⟨end18_47_0x1,List.forall_mem_cons.mpr ⟨end18_47_0x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_47_0 : Remainder graph18_47.1 s18_47_1 18 reps18_47 := by
    apply branch18_47_0
    unfold kids18_47_0
    exact List.forall_mem_cons.mpr ⟨end18_47_0,(by simp)⟩
  private theorem joined18_47_1 : Remainder graph18_47.1 s18_47_2 18 reps18_47 := by
    apply branch18_47_1
    unfold kids18_47_1
    exact List.forall_mem_cons.mpr ⟨joined18_47_0,(by simp)⟩
end
theorem checked18_47 : Pack.Checked graph18_47.1 18 reps18_47 :=
  Orchard.Stage.finish joined18_47_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_47 : passes 18 reps18_47 = true := by decide +kernel
theorem valid18_47 : ∀ k ∈ reps18_47, Packing (Keys.row 18 k) := sound good18_47
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_47 : List Nat := []
def set18_47_0 : List Pair := (Classify.Pack.Term.reps18_47.drop 0).zip [.s 0x2030000000101000203000040010a0102012000040004004a012c0008006201a003ba,.s 0x10000000530001080600030002090201120004000221040202014e08040370080607bc,.s 0x100020002010300020106000600020102000200200100016000080028009e05a5,.s 0x100010108002000010103010001020100010800060520005801780018043a00a4032d,.s 0x20001000b010300000302011601540000011200000440012c000e011805320134152e,.a 0xb1423a061971326120566839492835f24500345834580 0x20020000 1 [0x800001478,0x2080c100028ab],.a 0xb1423a0619713821205669283f2450935480345834580 0x40000126 2 [0x188060806181810004467,0x308040810000038ab]]
set_option maxHeartbeats 4000000 in
private theorem pass18_47_0 : good 18 openCases18_47 set18_47_0 = true := by decide +kernel
def table18_47 := set18_47_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_47 : Eliminate 18 Classify.Pack.Term.reps18_47 openCases18_47 := by
  exact Audit.Short.finish table18_47 pass18_47_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_47 : List Nat := []
theorem final18_47 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_47 retained18_47 :=
  finish18 _ _ _ screened18_47 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_48 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(1,10),(1,11),(2,9),(3,9),(4,10),(5,11),(6,11),(9,11)],[9,4,10,11,0,1,7,8,2,3,5,6],1635556,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_48_0 : List Triple := Classify.Keys.row 6 0x2ab38b47b37a59a68a
def s18_48_1 : List Triple := Classify.Keys.row 6 0x2ab38b47b37a56a89a
def s18_48_2 : List Triple := Classify.Keys.row 6 0x2ab38b47b36a59a78a
def s18_48_3 : List Triple := Classify.Keys.row 6 0x2ab38b47b36a58a79a
def s18_48_4 : List Triple := Classify.Keys.row 6 0x2ab38b47b36a57a89a
def s18_48_5 : List Triple := Classify.Keys.row 6 0x2ab34b78b38a59a67a
def s18_48_6 : List Triple := Classify.Keys.row 6 0x2ab34b78b38a56a79a
def s18_48_7 : List Triple := Classify.Keys.row 6 0x2ab34b78b36a58a79a
def s18_48_8 : List Triple := Classify.Keys.row 6 0x28b34b7ab26a38a59a
def s18_48_9 : List Triple := Classify.Keys.row 6 0x28b34b7ab26a35a89a
def s18_48_10 : List Triple := Classify.Keys.row 6 0x28b34b7ab23a59a68a
def s18_48_11 : List Triple := Classify.Keys.row 6 0x28b34b7ab23a56a89a
def s18_48_12 : List Triple := Classify.Keys.row 6 0x23b48b7ab28a36a59a
def s18_48_13 : List Triple := Classify.Keys.row 6 0x23b48b7ab26a35a89a
def s18_48_14 : List Triple := Classify.Keys.row 3 0x2ab38b47b
def s18_48_15 : List Triple := Classify.Keys.row 3 0x2ab34b78b
def s18_48_16 : List Triple := Classify.Keys.row 3 0x28b34b7ab
def s18_48_17 : List Triple := Classify.Keys.row 3 0x23b48b7ab
def s18_48_18 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_48_0 : List (List Triple) := [s18_48_0,s18_48_1,s18_48_2,s18_48_3,s18_48_4]
private def maps18_48_0 : List Nat := [946151799464134213669697003716612,946151799464134213669697003716611,946151799464134213669697003716610,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_48_1 : List (List Triple) := [s18_48_5,s18_48_6,s18_48_7]
private def maps18_48_1 : List Nat := [946133230363475757609326408122370,946151799464134213669697003716610,946133302899024934487334588530690,946151871999683390547705184124930,946133302899024934487334588530689,946133230363475757609326408122368,946133302899024934487334588530688,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_48_2 : List (List Triple) := [s18_48_8,s18_48_9,s18_48_10,s18_48_11]
private def maps18_48_2 : List Nat := [946151799464134213669697003716611,946151799464134213669697003716610,946151871999683390547705184124930,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_48_3 : List (List Triple) := [s18_48_12,s18_48_13]
private def maps18_48_3 : List Nat := [946151871981974516236943951659009,946151799446425339358935771250688,946151799446425339358935771250689,946151871981974516236943951659008,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_48_4 : List (List Triple) := [s18_48_14,s18_48_15,s18_48_16,s18_48_17]
private def maps18_48_4 : List Nat := [946133302899024934487334588530691,946151799446425339358935771250691,946133302881316060176573356064770,946151871981974516236943951659010,946151871981974516236943951659009,946133302899024934487334588530690,946133302881316060176573356064768,946151799464134213669697003716610,946151871981974516236943951659008,946133230363475757609326408122369,946133302899024934487334588530688,946151799464134213669697003716608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_48_0 : allSteps graph18_48.1 kids18_48_0 (starPaths graph18_48.1 s18_48_14 0xb9876543210a 8) maps18_48_0 = true := by decide +kernel
  theorem branch18_48_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_48_0, Remainder graph18_48.1 B m keys) :
      Remainder graph18_48.1 s18_48_14 m keys :=
    reduce 0xb9876543210a 8 maps18_48_0 pass18_48_0 h
  private theorem pass18_48_1 : allSteps graph18_48.1 kids18_48_1 (starPaths graph18_48.1 s18_48_15 0xb9876543210a 8) maps18_48_1 = true := by decide +kernel
  theorem branch18_48_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_48_1, Remainder graph18_48.1 B m keys) :
      Remainder graph18_48.1 s18_48_15 m keys :=
    reduce 0xb9876543210a 8 maps18_48_1 pass18_48_1 h
  private theorem pass18_48_2 : allSteps graph18_48.1 kids18_48_2 (starPaths graph18_48.1 s18_48_16 0xb9876543210a 8) maps18_48_2 = true := by decide +kernel
  theorem branch18_48_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_48_2, Remainder graph18_48.1 B m keys) :
      Remainder graph18_48.1 s18_48_16 m keys :=
    reduce 0xb9876543210a 8 maps18_48_2 pass18_48_2 h
  private theorem pass18_48_3 : allSteps graph18_48.1 kids18_48_3 (starPaths graph18_48.1 s18_48_17 0xb9876543210a 8) maps18_48_3 = true := by decide +kernel
  theorem branch18_48_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_48_3, Remainder graph18_48.1 B m keys) :
      Remainder graph18_48.1 s18_48_17 m keys :=
    reduce 0xb9876543210a 8 maps18_48_3 pass18_48_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_48_4 : allSteps graph18_48.1 kids18_48_4 (starPaths graph18_48.1 s18_48_18 0xa9876543210b 6) maps18_48_4 = true := by decide +kernel
  theorem branch18_48_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_48_4, Remainder graph18_48.1 B m keys) :
      Remainder graph18_48.1 s18_48_18 m keys :=
    reduce 0xa9876543210b 6 maps18_48_4 pass18_48_4 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_48 : List Nat := [0x8ab69a57a47845937b36826725824b23a179146135089056034012,0x8ab67a59a48945737b36827825624b23a179146135069058034012,0x8ab79a58956746937b35a34827826a24b147136125068045023019,0x8ab79a67848945637b35a26a25724b238159147136069058034012,0x8ab79a57846845937b36a26725a24b238169147135089056034012,0x8ab78959a46845737b36a27a25624b238167149135069058034012,0x8ab67859a48945737b36a27a25624b238179146135069058034012,0x89a7ab56a47845938b36726825724b23a179146135069058034012,0x89a7ab57956a47838b34626725824b23a169145137068049035012,0x7ab69a58a47845938b36726825724b23a179146135089056034012,0x7ab69a58a56747946838b34527824b23a159137126089036025014,0x7ab78968a59a45638b34726725824b23a157149136069048035012,0x7ab78968a59a45738b34626725824b23a156149137069048035012,0x7ab68a59a48945738b36727825624b23a179146135069058034012,0x7ab68a59a48946738b35727825624b23a179145136069058034012,0x7ab68a67959a45838b34727825624b23a157149136089046035012,0x89a7ab56746845938b35a34727826a24b179136125069058023014,0x89a7ab56747946838b36a34527825a24b159137126069058023014,0x89a7ab57956846738b36a34527825a24b149137126069048023015,0x89a7ab56747845938b36a26825a24b237179146135069058034012,0x89a7ab57947845638b36a26825a24b237167149135069058034012,0x7ab59a57847946838b36a28a26724b235169145137089056034012,0x7ab67859a48945738b36a28a25624b237179146135069058034012,0x7ab78959a46845738b36a28a25624b237167149135069058034012,0x7ab78959a46845738b36a28a26724b235156149137069058034012,0x7ab59a57847946838b36a34528a26724b169137125089056023014,0x7ab68959a57847938b36a34528a26724b146137125056048023019,0x7ab67959a56847838b36a34528a25724b149137126089046023015,0x7ab78959a56846738b36a34528a25724b149137126069048023015,0x79a78b68a4894563ab35726725a24b238159147136069058034012,0x79a78b68a4894573ab35626725a24b238159146137069058034012,0x79a78b68a5694583ab34726725a24b238157149136089046035012,0x79a78b68a5894563ab34726725a24b238157149136069048035012,0x79a78b68a5894573ab34626725a24b238156149137069048035012,0x79a78b58a4684593ab36726a25724b238169147135089056034012,0x89a78b67956a4573ab34827a25824b236159146137068049035012,0x89a78b57956a4673ab34827a25824b236169145137068049035012,0x89a78b57956a4673ab36834527a25824b149137126069048023015,0x89a78b56a4674593ab35734827a26824b179136125069058023014,0x78b69a58a5674794683ab34527a24b238159137126089036025014,0x78b68a67959a4583ab34727a25624b238157149136089046035012,0x78b68a59a5674793ab34827a25824b236169145137089046035012,0x78b68a67959a4573ab34827a25824b236156149137089046035012,0x78b68a67959a4573ab35634827a25824b149137126089046023015,0x78b68a59a4894573ab36727a25624b238179146135069058034012,0x78b68a59a4894673ab35727a25624b238179145136069058034012,0x79a78b56a4894573ab36828a26724b235159146137069058034012,0x79a78b58956a4673ab34828a25724b236169145137068049035012,0x79a78b58956a4693ab35734828a26724b147136125068045023019,0x79a78b56a4894673ab36834528a25724b159137126069058023014,0x79a78b58956a4673ab36834528a25724b149137126069048023015,0x78b69a58957a4793ab35634828a26724b146137125068045023019,0x78b69a58957a4793ab36834528a26724b146137125056048023019,0x78b67a59a4894573ab36828a25624b237179146135069058034012,0x78b67a59a4794683ab35828a25724b236169145137089056034012,0x78b67a59a5684793ab34828a25724b236169145137089046035012,0x8ab79a58956a46737834b27b26824523a157149136069048035012,0x8ab79a67856a46945735834b27b24823a159137126089036025014,0x8ab69a67857a47945635834b27b24823a159137126089036025014,0x8ab78967a59a45736834b27b25824623a156149137069048035012,0x8ab78967a59a46845735634b27b25823a149137126069038024015,0x8ab67a59a57847936834b27b25624823a169145137089046035012,0x8ab78967a59a46945835734b27b26823a147136125056038024019,0x8ab79a58946945737836a34b27b26825a167135124056048023019,0x8ab79a56747845936a35834b27b26825a169137124089046023015,0x8ab79a67856945736a35834b27b25a248149137126089046023015,0x8ab79a67858945736a34b27b25a246238156149137069048035012,0x8ab79a58956747836a34b27b25a246238169145137068049035012,0x8ab79a57856948946736a34b27b25a238145137126068035024019,0x8ab79a58956747846936a34b27b25a238145137126068035024019,0x8ab69a56747845937a35834b27b26825a179136124089046023015,0x8ab79a56948946737835a34b27b26a258157136124068045023019,0x8ab79a56747845936835a34b27b26a258169137124089046023015,0x8ab79a58956746937835a34b27b26a248147136125068045023019,0x8ab79a57846745936835a34b27b26a248169137125089056023014,0x8ab78959a46945737a36834b27b26a258167135124056048023019,0x8ab78959a56746937a35834b27b26a248147136125068045023019,0x8ab67959a57848945637a34b27b26a238147136125068035024019,0x8ab78959a56746945837a34b27b26a238147136125068035024019,0x8ab78959a56846737a34b27b26a245238157149136069048035012,0x8ab67959a56847837a34b27b26a245238157149136089046035012,0x8ab67859a46945737a35834b27b26a248179136125089056023014,0x89a7ab57856a47936834b28b26724523a159146137069048035012,0x89a7ab57956a46945837834b28b26723a147136125068035024019,0x89a7ab67857956a46935834b28b24723a145137126048036025019,0x89a7ab67856a47945835734b28b24623a159136127069038025014,0x7ab78969a58a46845935734b28b26723a147136125056038024019,0x7ab69a67858a57948935634b28b24723a145137126046038025019,0x7ab69a58a57947836834b28b26724523a156149137089046035012,0x7ab69a58a57948945637834b28b26723a147136125068035024019,0x7ab69a58a57948946737834b28b25623a145136127068035024019,0x7ab69a58a56746845937834b28b24723a179135126089036025014,0x7ab78968a59a46745835634b28b25723a149137126069038024015,0x7ab78968a59a46745835734b28b25623a149136127069038024015,0x7ab78968a59a46945835734b28b26723a147136125056038024019,0x7ab68a67959a57848935634b28b24723a145137126046038025019,0x7ab78968a59a56746935834b28b24723a145137126048036025019,0x7ab68a67959a47845635834b28b25723a149137126089036024015,0x7ab68a67959a45837834b28b25624723a157149136089046035012,0x7ab68a59a56746945837834b28b24723a179135126089036025014,0x89a7ab67857945636a35834b28b25a247149137126069048023015,0x89a7ab57947845636a35834b28b26725a169137124068049023015,0x89a7ab57947846936a35834b28b26725a156137124068045023019,0x7ab69a67857945838a34b28b25a247236156149137089046035012,0x7ab78969a56745838a34b28b25a247236159146137068049035012,0x7ab69a56847845938a35734b28b26725a179136124089046023015,0x7ab69a58947845638a35734b28b26725a179136124068049023015,0x7ab69a67857945838a35634b28b25a247149137126089046023015,0x89a7ab56746845937835a34b28b26a247179136125069058023014,0x89a7ab56846745937835a34b28b26a257179136124069048023015,0x89a7ab56946745837835a34b28b26a257179136124068049023015,0x89a7ab67957845936835a34b28b26a247146137125056048023019,0x89a7ab67857946945835a34b28b26a237147136125056038024019,0x89a7ab67957846845935a34b28b26a237147136125056038024019,0x7ab67959a56847838a34b28b26a245237157149136089046035012,0x7ab78959a56846738a34b28b26a245237157149136069048035012,0x7ab67859a47945838a35634b28b26a257169137124089046023015,0x7ab78959a46745838a35634b28b26a257169137124068049023015,0x7ab67859a46945838a35734b28b26a247179136125089056023014,0x7ab67859a48945638a35734b28b26a247179136125069058023014,0x7ab67959a57848938a35634b28b26a247146137125068045023019,0x7ab67959a57848945638a34b28b26a237147136125068035024019,0x7ab78959a56746945838a34b28b26a237147136125068035024019,0x89a78b67a57945636835a34b2ab258247149137126069048023015,0x89a78b67a57956846935a34b2ab247238145137126048036025019,0x89a78b67a57946835a34b2ab258247236156149137069045038012,0x89a78b67a47945636835a34b2ab257248159137126069058023014,0x89a78b67a57946945835a34b2ab268237147136125056038024019,0x79a78b68a58946735a34b2ab257248236156149137069045038012,0x79a78b68a56946745835a34b2ab257238149137126089036024015,0x79a78b68a56746945835a34b2ab247238159137126089036025014,0x79a78b68a58956746935a34b2ab247238145137126048036025019,0x89a78b67957a45936a35834b2ab268247146137125056048023019,0x89a78b67957a45836a34b2ab256247238159146137068049035012,0x89a78b57a56947936a35834b2ab267248146137125068045023019,0x89a78b57a56847936a34b2ab267245238159146137069048035012,0x89a78b57a56947945836a34b2ab267238146137125068035024019,0x89a78b57a56847936a34b2ab267248235159146137069045038012,0x79a78b58a56748936a34b2ab268247235159146137069045038012,0x79a78b58a56948945736a34b2ab267238146137125068035024019,0x79a78b58a56948946736a34b2ab257238145137126068035024019,0x89a78b57956a46937a35834b2ab267248147136125068045023019,0x89a78b57956a46945837a34b2ab267238147136125068035024019,0x89a78b57956a46745837a34b2ab268235149136127069038024015,0x89a78b56a46745937a35834b2ab268257179136124069048023015,0x78b69a58a57948945637a34b2ab267238147136125068035024019,0x78b69a58a57948946737a34b2ab256238145136127068035024019,0x78b68a67959a45837a34b2ab256247238157149136089046035012,0x78b68a59a46945737a35834b2ab267248179136125089056023014,0x78b68a67959a48945737a34b2ab258236146135127056038024019,0x79a78b58956a46938a35734b2ab267248147136125068045023019,0x79a78b58956a46738a34b2ab268245237157149136069048035012,0x79a78b58956a46738a34b2ab257248236169145137068049035012,0x78b69a57a56846745938a34b2ab248237179135126089036025014,0x78b69a58957a47938a35634b2ab267248146137125068045023019,0x78b67a59a56846945738a34b2ab248237179135126089036025014,0x78b67a59a46945838a35734b2ab268247179136125089056023014,0x78b67a59a48945638a35734b2ab268247179136125069058023014,0x78b67a59a47945838a35634b2ab268257169137124089046023015,0x78b67a59a56847938a34b2ab257248236169145137089046035012,0x8ab79a58956747b36a34827825a24623b169145137068049035012,0x8ab79a58956747b46836a34527825a23b149137126069038024015,0x8ab79a58956747b46936a34827825a23b145137126068035024019,0x8ab69a57847b45937a36826725a24823b179146135089056034012,0x8ab69a57947b45837a36827825a24623b167149135089056034012,0x8ab79a56747b46845937835a26a25823b169134127089036024015,0x8ab79a67858947b35a34626a25724823b156149137069045038012,0x8ab79a56748947b36835a27826a24523b159146137069058034012,0x8ab78959a56747b46837a34526a25823b149136127069038024015,0x8ab78959a56747b46937a34826a25823b145136127068035024019,0x8ab78959a47b45637a36826a25724823b167149135069058034012,0x8ab67959a56847b37a34827826a24523b157149136089046035012,0x8ab59a56748947b37a36827826a24523b179146135069058034012,0x8ab69a67857947b45635a34827a25823b149137126089036024015,0x8ab69a56747b46845937835a27a25823b179134126089036024015,0x8ab78959a56747b36a34827a25824623b169145137068049035012,0x8ab78959a56747b46936a34827a25823b145137126068035024019,0x8ab78959a56747b46836a34527a25823b149137126069038024015,0x8ab67959a57848947b36a34527a26823b146137125056038024019,0x8ab67959a57847b36a34827a26824523b156149137089046035012,0x8ab67959a48947b45637836a27a25823b157134126068035024019,0x8ab59a56748947b37836a27a26824523b179146135069058034012,0x89a67a57947b4694583ab37828b25a236156134127068035024019,0x78a69a57947b4583ab36828b25a246237167149135089056034012,0x78a69a56747b4684593ab35828b25a237179134126089036024015,0x79a68a57847b4593ab35634828b26725a169137124089046023015,0x79a68a56947b4583ab37828b26725a234157149136089046035012,0x79a68a58947b4563ab37828b26725a234157149136069048035012,0x78a69a57947b4583ab36828b26725a234156149137089046035012,0x78a69a57948947b3ab35834628b26725a156137124068045023019,0x78a69a56847b4593ab35734828b26725a179136124089046023015,0x78a69a58947b4563ab35734828b26725a179136124068049023015,0x79a58a56747b4684593ab37828b26a235169134127089036024015,0x78a59a56748947b3ab36828b26a245237179146135069058034012,0x78a67959a56847b3ab34828b26a245237157149136089046035012,0x79a67858a56947b3ab34828b26a245237157149136089046035012,0x79a67858a48947b3ab35628b26a257234159146137069045038012,0x79a67858a47b4593ab35634828b26a257169137124089046023015,0x79a58a56948947b3ab37834628b26a257167135124068045023019,0x79a68958a47b4593ab37834628b26a257167135124056048023019,0x78a67959a47b4583ab36828b26a257234156149137089046035012,0x78a67959a48947b3ab35834628b26a257156137124068045023019,0x89a57956a47b4683ab37828b27a245236167149135069058034012,0x89a67957856a47b3ab34828b27a245236159146137068049035012,0x89a67957856a47b4593ab34828b27a236146137125068035024019,0x89a67857956a47b4583ab34628b27a235149137126069038024015,0x89a67857956a47b3ab35834628b27a245149137126069048023015,0x89a67857956a47b4693ab35828b27a234145137126048036025019,0x89a67856a47b4593ab35734828b27a246179136125069058023014,0x69a58a57948947b3ab37834628b27a256167135124068045023019,0x69a58a57947b4683ab37828b27a245236167149135089056034012,0x69a67858a57948947b3ab34528b27a236146137125056038024019,0x69a67858a57948947b3ab35628b27a234145137126046038025019,0x69a67858a57947b3ab34828b27a245236156149137089046035012,0x69a67858a57947b3ab35634828b27a245149137126089046023015,0x69a67858a57947b4563ab34828b27a235149137126089036024015,0x69a67858a47b4593ab35734828b27a246179136125089056023014,0x69a67858a47b4593ab35734828b27a256179136124089046023015,0x78969a58a56747b3ab34828b27a245236159146137068049035012,0x78969a58a56747b4593ab34828b27a236146137125068035024019,0x68a67959a47b4583ab37828b27a256234157149136089046035012,0x68a59a56748947b3ab37828b27a245236179146135069058034012,0x68a59a56748947b3ab37828b27a246235179145136069058034012,0x68a59a56748947b3ab37834528b27a246179136125069058023014,0x68a67959a57848947b3ab34528b27a236146137125056038024019,0x68a67959a57848947b3ab35628b27a234145137126046038025019,0x68a67959a57847b3ab34828b27a245236156149137089046035012,0x68a67959a57847b3ab35634828b27a245149137126089046023015,0x68a67959a57847b4563ab34828b27a235149137126089036024015,0x78968a59a56747b4583ab34628b27a235149137126069038024015,0x78968a59a56747b4693ab35828b27a234145137126048036025019,0x78968a59a56747b3ab35834628b27a245149137126069048023015,0x89a67a57947b45838b35a3462ab278256169137124068049023015,0x78a69a57948947b38b35a3462ab267258156137124068045023019,0x79a68a57847b45938b35a3462ab267248169137125089056023014,0x79a68a56748947b38b35a3462ab278245159137126069058023014,0x79a68a58956747b38b35a3462ab278245149137126069048023015,0x89a67a57956847b38b35a3462ab278245149137126069048023015,0x79a68a56748947b38b35a2ab278245236159146137069058034012,0x89a67a57947b46838b35a2ab278245236156149137069058034012,0x79a68a56747b46945838b35a2ab278234159137126089036025014,0x79a68a58956747b46938b35a2ab278234145137126048036025019,0x89a67a57956847b46938b35a2ab278234145137126048036025019,0x78a69a56747b46845938b35a2ab258237179134126089036024015,0x78a67959a56847b38b36a3452ab257248149137126089046023015,0x79a67858a56947b38b36a3452ab257248149137126089046023015,0x78a67959a47b45838b36a2ab268257234156149137089046035012,0x89a67957a47b45838b36a2ab278256234159146137068049035012,0x78a59a56748947b38b36a2ab268245237179146135069058034012,0x89a67857a47b45938b36a2ab256248237179146135069058034012,0x78a67959a48947b45638b36a2ab258237157134126068035024019,0x89a57956a47b46945838b37a2ab278236167134125068035024019,0x89a57956a47b46838b37a2ab278245236167149135069058034012,0x89a67856a47b45938b37a2ab257248236179146135069058034012,0x69a58a57948947b38b37a3462ab278256167135124068045023019,0x69a58a57948947b45638b37a2ab278236167134125068035024019,0x69a58a57947b46838b37a2ab278245236167149135089056034012,0x69a58a56747b46845938b37a2ab278234179135126089036025014,0x69a58a56747b46845938b37a2ab278235179134126089036024015,0x69a67858a47b45938b37a2ab257248236179146135089056034012,0x78969a58a47b45938b37a3462ab268257167135124056048023019,0x68a67959a47b45838b37a2ab278256234157149136089046035012,0x68a59a56748947b38b37a2ab278245236179146135069058034012,0x68a59a56748947b38b37a2ab278246235179145136069058034012,0x68a59a56748947b38b37a3452ab278246179136125069058023014,0x68a59a56747b46945838b37a2ab278234179135126089036025014,0x68a59a56747b46945838b37a2ab278235179134126089036024015,0x78968a59a47b45638b37a2ab267258234157149136069048035012,0x78968a59a47b45638b37a2ab257248236167149135069058034012,0x78968a59a47b45638b37a2ab267248235157149136069058034012,0x89a7ab56748b45937836a26825a24723b179146135069058034012,0x89a7ab57948b45637836a26825a24723b167149135069058034012,0x89a7ab67957848b45936a34726825a23b146135127056038024019,0x89a7ab57956848b46736a34527825a23b149137126069038024015,0x7ab69a57848b45938a36726825a24723b179146135089056034012,0x7ab69a58956748b47938a34627825a23b145137126068035024019,0x7ab69a57956848b46738a34527825a23b149137126089036024015,0x89a7ab67857948b35a34626a25824723b156149137069045038012,0x89a7ab67857948b45635a34726a25823b149136127069038024015,0x89a7ab56748b47936835a27826a24523b159146137069058034012,0x89a7ab57948b46736835a27826a24523b156149137069058034012,0x7ab78959a56748b38a34626a25824723b169145137068049035012,0x7ab78959a48b46945738a36726a25823b156134127068035024019,0x7ab78959a56748b46938a34726a25823b145136127068035024019,0x7ab67859a48b47945638a35726a25823b169134127089036024015,0x7ab67959a56848b38a34727826a24523b157149136089046035012,0x7ab69a56848b46745937835a28a25723b179134126089036024015,0x7ab78959a56848b46736a34528a25723b149137126069038024015,0x7ab68959a57848b47936a34528a26723b146137125056038024019,0x7ab67859a48b47936a35828a25724623b169145137089056034012,0x79a68a57848b4593ab36727b25a246238169147135089056034012,0x78a69a57956848b4673ab34527b25a238149137126089036024015,0x79a68a57856948b4673ab34527b25a238149137126089036024015,0x78a69a58956748b4793ab34627b25a238145137126068035024019,0x89a67a57856948b4793ab34627b25a238145137126068035024019,0x78a69a56748b4593ab35834727b26825a179136124089046023015,0x89a67857a48b4793ab35627b26a245238159146137069058034012,0x78a67959a56848b3ab34727b26a245238157149136089046035012,0x79a67858a56948b3ab34727b26a245238157149136089046035012,0x89a67857a48b4793ab35627b26a258234159146137069045038012,0x89a57a56948b4673ab37834527b26a258179136124068049023015,0x89a57a56948b4793ab37834627b26a258167135124068045023019,0x78a59a56748b4793ab36827b26a258234169145137089046035012,0x78a67959a48b4573ab36827b26a258234156149137089046035012,0x78a59a56748b4793ab36834527b26a258169137124089046023015,0x79a67858956a48b4573ab34628a27b235149137126069038024015,0x79a67856a48b4694573ab35828a27b234159137126089036025014,0x69a58957a48b4793ab37834628a27b256167135124068045023019,0x69a58957a48b4673ab37834528a27b256179136124068049023015,0x69a67858957a48b4793ab34528a27b236146137125056038024019,0x69a67857a48b4794563ab35828a27b234159137126089036025014,0x69a67857a48b4593ab35834728a27b246179136125089056023014,0x69a67857a48b4593ab35834728a27b256179136124089046023015,0x68967a59a57848b4793ab34528a27b236146137125056038024019,0x67a59a57848b4793ab36828a27b246235169145137089056034012,0x67a59a57848b4793ab36828a27b256234169145137089046035012,0x67a59a57848b4793ab36834528a27b246169137125089056023014,0x67a59a57848b4793ab36834528a27b256169137124089046023015,0x78967a59a56848b4573ab34628a27b235149137126069038024015,0x78967a59a48b4573ab36828a27b246235156149137069058034012,0x78967a59a48b4693ab35834728a27b256157136124068045023019,0x78967a59a48b4573ab35834628a27b256169137124068049023015,0x89a67a57848b47945637b35a2ab268234159136127069038025014,0x78a69a58956748b47937b35a2ab268234145136127046038025019,0x89a67a57856948b47937b35a2ab268234145136127046038025019,0x79a68a57848b46745937b35a2ab256238169134127089036024015,0x79a67858a48b45937b36a2ab257246238169147135089056034012,0x89a67857a48b45937b36a2ab256247238179146135069058034012,0x79a58956a48b46945738a37b2ab278236167134125068035024019,0x79a57856a48b46745938a37b2ab268235169134127089036024015,0x69a58957a48b47938a37b3462ab278256167135124068045023019,0x69a58957a48b47945638a37b2ab278236167134125068035024019,0x69a58957a48b46738a37b3452ab278256179136124068049023015,0x69a57a56848b46745938a37b2ab278235179134126089036024015,0x69a67857a48b45938a37b2ab258247236179146135089056034012,0x78969a57a48b46745938a37b2ab258236156134127068035024019,0x67a59a56848b46945738a37b2ab278235179134126089036024015,0x67a59a57848b47945638a37b2ab268235169134127089036024015,0x78967a59a48b45638a37b2ab268247235157149136069058034012,0x78967a59a48b46945738a37b2ab258236156134127068035024019]
theorem sub18_48 : reps18_48 ⊆ reps18_48 := fun _ h => h
private def u18_48_0x0 := Classify.Keys.row 7 0x2ab38b47b37a59a68a278
private def u18_48_0x0x0 := Classify.Keys.row 8 0x2ab38b47b37a59a68a278179
private def u18_48_0x0x1 := Classify.Keys.row 8 0x2ab38b47b37a59a68a278679
private def u18_48_0x1 := Classify.Keys.row 7 0x2ab38b47b37a59a68a578
private def u18_48_0x1x0 := Classify.Keys.row 8 0x2ab38b47b37a59a68a578179
private def u18_48_0x1x1 := Classify.Keys.row 8 0x2ab38b47b37a59a68a578679
private def u18_48_0x2 := Classify.Keys.row 7 0x2ab38b47b37a59a68a789
private def u18_48_0x2x0 := Classify.Keys.row 8 0x2ab38b47b37a59a68a789127
private def u18_48_0x2x1 := Classify.Keys.row 8 0x2ab38b47b37a59a68a789157
private def u18_48_0x2x2 := Classify.Keys.row 8 0x2ab38b47b37a59a68a789167
private def u18_48_1x0 := Classify.Keys.row 7 0x2ab38b47b37a56a89a278
private def u18_48_1x1 := Classify.Keys.row 7 0x2ab38b47b37a56a89a578
private def u18_48_1x2 := Classify.Keys.row 7 0x2ab38b47b37a56a89a678
private def u18_48_2x0 := Classify.Keys.row 7 0x2ab38b47b36a59a78a179
private def u18_48_2x1 := Classify.Keys.row 7 0x2ab38b47b36a59a78a679
private def u18_48_3x0 := Classify.Keys.row 7 0x2ab38b47b36a58a79a278
private def u18_48_3x1 := Classify.Keys.row 7 0x2ab38b47b36a58a79a678
private def u18_48_5x0 := Classify.Keys.row 7 0x2ab34b78b38a59a67a179
private def u18_48_5x1 := Classify.Keys.row 7 0x2ab34b78b38a59a67a479
private def u18_48_6x0 := Classify.Keys.row 7 0x2ab34b78b38a56a79a137
private def u18_48_6x1 := Classify.Keys.row 7 0x2ab34b78b38a56a79a237
private def u18_48_6x2 := Classify.Keys.row 7 0x2ab34b78b38a56a79a357
private def u18_48_6x2x0 := Classify.Keys.row 8 0x2ab34b78b38a56a79a357013
private def u18_48_6x2x1 := Classify.Keys.row 8 0x2ab34b78b38a56a79a357023
private def u18_48_6x2x2 := Classify.Keys.row 8 0x2ab34b78b38a56a79a357036
private def u18_48_6x3 := Classify.Keys.row 7 0x2ab34b78b38a56a79a367
private def u18_48_6x3x0 := Classify.Keys.row 8 0x2ab34b78b38a56a79a367013
private def u18_48_6x3x1 := Classify.Keys.row 8 0x2ab34b78b38a56a79a367023
private def u18_48_6x3x2 := Classify.Keys.row 8 0x2ab34b78b38a56a79a367035
private def u18_48_7x0 := Classify.Keys.row 7 0x2ab34b78b36a58a79a038
private def u18_48_7x1 := Classify.Keys.row 7 0x2ab34b78b36a58a79a238
private def u18_48_8x0 := Classify.Keys.row 7 0x28b34b7ab26a38a59a023
private def u18_48_8x1 := Classify.Keys.row 7 0x28b34b7ab26a38a59a123
private def u18_48_8x2 := Classify.Keys.row 7 0x28b34b7ab26a38a59a235
private def u18_48_8x3 := Classify.Keys.row 7 0x28b34b7ab26a38a59a237
private def u18_48_9x0 := Classify.Keys.row 7 0x28b34b7ab26a35a89a023
private def u18_48_9x1 := Classify.Keys.row 7 0x28b34b7ab26a35a89a123
private def u18_48_9x2 := Classify.Keys.row 7 0x28b34b7ab26a35a89a237
private def u18_48_10x0 := Classify.Keys.row 7 0x28b34b7ab23a59a68a038
private def u18_48_10x1 := Classify.Keys.row 7 0x28b34b7ab23a59a68a358
private def u18_48_10x2 := Classify.Keys.row 7 0x28b34b7ab23a59a68a378
private def u18_48_11x0 := Classify.Keys.row 7 0x28b34b7ab23a56a89a012
private def u18_48_11x1 := Classify.Keys.row 7 0x28b34b7ab23a56a89a024
private def u18_48_11x2 := Classify.Keys.row 7 0x28b34b7ab23a56a89a025
private def u18_48_11x3 := Classify.Keys.row 7 0x28b34b7ab23a56a89a026
private def u18_48_12x0 := Classify.Keys.row 7 0x23b48b7ab28a36a59a038
private def u18_48_12x1 := Classify.Keys.row 7 0x23b48b7ab28a36a59a358
private def u18_48_12x2 := Classify.Keys.row 7 0x23b48b7ab28a36a59a378
private def u18_48_13x0 := Classify.Keys.row 7 0x23b48b7ab26a35a89a028
private def u18_48_13x1 := Classify.Keys.row 7 0x23b48b7ab26a35a89a258
private def u18_48_13x2 := Classify.Keys.row 7 0x23b48b7ab26a35a89a278
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_48_0x0x0 : Remainder graph18_48.1 u18_48_0x0x0 18 reps18_48 :=
    close reps18_48 [x46,x60,x7,x41,x8,x42,x11,x12,x0,x13,x14,x21,x1,x22,x23,x2,x30] [946133230363475757609326408122701, 946133302899024934487334588531024, 946151799464134213669697003716866, 946151799464134213669697003716865, 946151871999683390547705184125194, 946151871999683390547705184125193, 946151871999683390547705184125190, 946151871999683390547705184125191, 946151871981974516236943951659229, 946151871999683390547705184125192, 946151871981974516236943951659230, 946151871981974516236943951659231] sub18_48 (by decide +kernel)
  private theorem end18_48_0x0x1 : Remainder graph18_48.1 u18_48_0x0x1 18 reps18_48 :=
    close reps18_48 [x16,x60,x7,x41,x8,x18,x21,x24,x1,x11,x22,x32,x2,x12,x30,x5,x15,x39] [946133230345766883298565175656756, 946133230363475757609326408122700, 946151871981974516236943951659228, 946151871999683390547705184125189, 946151799446425339358935771250898, 946151799464134213669697003716864, 946151799446425339358935771250897, 946151799464134213669697003716862, 946133230345766883298565175656755, 946133230363475757609326408122698, 946133230363475757609326408122699, 946151799464134213669697003716863] sub18_48 (by decide +kernel)
  private theorem end18_48_0x0 : Remainder graph18_48.1 u18_48_0x0 18 reps18_48 := by
    apply split_at [x57]
    have h : ends graph18_48.1 u18_48_0x0 [x57] = [u18_48_0x0x0,u18_48_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_0x0x0,List.forall_mem_cons.mpr ⟨end18_48_0x0x1,(by simp)⟩⟩
  private theorem end18_48_0x1x0 : Remainder graph18_48.1 u18_48_0x1x0 18 reps18_48 :=
    close reps18_48 [x25,x60,x7,x26,x8,x42,x12,x14,x0,x11,x13,x31,x2,x21,x30,x4,x23,x38] [946133230345766883298565175656760, 946133230345766883298565175656759, 946151799446425339358935771250905, 946133230363475757609326408122702, 946151799446425339358935771250904, 946151799464134213669697003716867, 946133302881316060176573356065083, 946133302881316060176573356065082, 946133302881316060176573356065085, 946133302881316060176573356065084, 946133302899024934487334588531025, 946133230345766883298565175656758] sub18_48 (by decide +kernel)
  private theorem end18_48_0x1x1 : Remainder graph18_48.1 u18_48_0x1x1 18 reps18_48 :=
    close reps18_48 [x16,x60,x7,x26,x8,x18,x31,x32,x2,x12,x21,x45,x4,x14,x23,x5,x15,x24] [946151799446425339358935771250903, 946151799446425339358935771250902, 946151871981974516236943951659236, 946151799446425339358935771250901, 946151871981974516236943951659235, 946151871981974516236943951659234, 946151871981974516236943951659233, 946133302881316060176573356065081, 946151799446425339358935771250900, 946151871981974516236943951659232, 946133230345766883298565175656757, 946151799446425339358935771250899] sub18_48 (by decide +kernel)
  private theorem end18_48_0x1 : Remainder graph18_48.1 u18_48_0x1 18 reps18_48 := by
    apply split_at [x57]
    have h : ends graph18_48.1 u18_48_0x1 [x57] = [u18_48_0x1x0,u18_48_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_0x1x0,List.forall_mem_cons.mpr ⟨end18_48_0x1x1,(by simp)⟩⟩
  private theorem end18_48_0x2x0 : Remainder graph18_48.1 u18_48_0x2x0 18 reps18_48 :=
    close reps18_48 [x46,x26,x7,x41,x18,x8,x42,x12,x0,x13,x14,x21,x1,x22,x23,x2,x30] [946151871981974516236943951659237, 946133302881316060176573356065086, 946151799446425339358935771250907, 946151799446425339358935771250906, 946151871981974516236943951659238, 946151871981974516236943951659239] sub18_48 (by decide +kernel)
  private theorem end18_48_0x2x1 : Remainder graph18_48.1 u18_48_0x2x1 18 reps18_48 :=
    close reps18_48 [x25,x47,x7,x26,x18,x8,x42,x12,x0,x11,x13,x31,x2,x21,x30,x4,x38] [946151871999683390547705184125197, 946133302899024934487334588531026, 946151799464134213669697003716868, 946151871999683390547705184125195, 946133230363475757609326408122703, 946133302881316060176573356065087] sub18_48 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_48_0x2x2 : Remainder graph18_48.1 u18_48_0x2x2 18 reps18_48 :=
    close reps18_48 [x25,x7,x26,x41,x18,x53,x12,x0,x11,x13,x32,x2,x21,x30,x5,x24,x39] [946133302899024934487334588531027, 946133302881316060176573356065089, 946133302881316060176573356065088, 946151871999683390547705184125196] sub18_48 (by decide +kernel)
  private theorem end18_48_0x2 : Remainder graph18_48.1 u18_48_0x2 18 reps18_48 := by
    apply split_at [x16]
    have h : ends graph18_48.1 u18_48_0x2 [x16] = [u18_48_0x2x0,u18_48_0x2x1,u18_48_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_0x2x0,List.forall_mem_cons.mpr ⟨end18_48_0x2x1,List.forall_mem_cons.mpr ⟨end18_48_0x2x2,(by simp)⟩⟩⟩
  theorem end18_48_0 : Remainder graph18_48.1 s18_48_0 18 reps18_48 := by
    apply split_at [x56]
    have h : ends graph18_48.1 s18_48_0 [x56] = [u18_48_0x0,u18_48_0x1,u18_48_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_0x0,List.forall_mem_cons.mpr ⟨end18_48_0x1,List.forall_mem_cons.mpr ⟨end18_48_0x2,(by simp)⟩⟩⟩
  private theorem end18_48_1x0 : Remainder graph18_48.1 u18_48_1x0 18 reps18_48 :=
    close reps18_48 [x46,x57,x16,x7,x41,x47,x21,x1,x11,x22,x23,x2,x12,x30,x31,x8,x18,x42] [946151799464134213669697003716859, 946133230363475757609326408122696, 946151799464134213669697003716860, 946151799446425339358935771250890, 946151871999683390547705184125180, 946151871981974516236943951659210, 946151871999683390547705184125179, 946133302899024934487334588531016] sub18_48 (by decide +kernel)
  private theorem end18_48_1x1 : Remainder graph18_48.1 u18_48_1x1 18 reps18_48 :=
    close reps18_48 [x57,x16,x25,x7,x26,x41,x31,x2,x12,x21,x30,x48,x4,x14,x23,x8,x18,x42,x0,x11,x13] [946133230345766883298565175656754, 946133302899024934487334588531017, 946151799464134213669697003716861, 946151799446425339358935771250896, 946133230345766883298565175656753, 946151799446425339358935771250893, 946151799446425339358935771250894, 946151799446425339358935771250895, 946151871981974516236943951659212, 946151871981974516236943951659211] sub18_48 (by decide +kernel)
  private theorem end18_48_1x2 : Remainder graph18_48.1 u18_48_1x2 18 reps18_48 :=
    close reps18_48 [x57,x16,x25,x7,x26,x41,x32,x2,x12,x21,x30,x53,x5,x15,x24,x8,x18,x42,x0,x11,x13] [946133302881316060176573356065074, 946133230363475757609326408122697, 946151871999683390547705184125181, 946151871981974516236943951659216, 946133302881316060176573356065073, 946151871981974516236943951659213, 946151871981974516236943951659214, 946151871981974516236943951659215, 946151799446425339358935771250892, 946151799446425339358935771250891] sub18_48 (by decide +kernel)
  theorem end18_48_1 : Remainder graph18_48.1 s18_48_1 18 reps18_48 := by
    apply split_at [x56]
    have h : ends graph18_48.1 s18_48_1 [x56] = [u18_48_1x0,u18_48_1x1,u18_48_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_1x0,List.forall_mem_cons.mpr ⟨end18_48_1x1,List.forall_mem_cons.mpr ⟨end18_48_1x2,(by simp)⟩⟩⟩
  private theorem end18_48_2x0 : Remainder graph18_48.1 u18_48_2x0 18 reps18_48 :=
    close reps18_48 [x33,x25,x46,x60,x8,x42,x12,x0,x11,x13,x14,x2,x21,x30,x7,x26,x41,x47,x1,x3,x4,x22,x38] [946151799464134213669697003716851, 946151799446425339358935771250872, 946151871981974516236943951659201, 946151871999683390547705184125176, 946133302881316060176573356065065, 946133230345766883298565175656739, 946133230345766883298565175656743, 946151799446425339358935771250878, 946133302881316060176573356065070, 946133302881316060176573356065072, 946133302881316060176573356065071, 946151799446425339358935771250879] sub18_48 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_48_2x1 : Remainder graph18_48.1 u18_48_2x1 18 reps18_48 :=
    close reps18_48 [x60,x33,x16,x25,x8,x18,x2,x12,x21,x30,x52,x5,x15,x24,x39,x7,x26,x41,x0,x1,x3,x11,x13,x22] [946151871999683390547705184125172, 946151871999683390547705184125174, 946151799446425339358935771250871, 946151871981974516236943951659202, 946151871981974516236943951659208, 946151799446425339358935771250876, 946151799464134213669697003716841, 946133230363475757609326408122691, 946151871999683390547705184125178, 946133230345766883298565175656741, 946151871981974516236943951659209, 946151799446425339358935771250877] sub18_48 (by decide +kernel)
  theorem end18_48_2 : Remainder graph18_48.1 s18_48_2 18 reps18_48 := by
    apply split_at [x57]
    have h : ends graph18_48.1 s18_48_2 [x57] = [u18_48_2x0,u18_48_2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_2x0,List.forall_mem_cons.mpr ⟨end18_48_2x1,(by simp)⟩⟩
  private theorem end18_48_3x0 : Remainder graph18_48.1 u18_48_3x0 18 reps18_48 :=
    close reps18_48 [x33,x16,x46,x60,x7,x41,x21,x1,x11,x22,x23,x2,x12,x30,x8,x18,x42,x48,x0,x3,x4,x13,x38] [946151799464134213669697003716848, 946151871981974516236943951659200, 946151799464134213669697003716843, 946151799464134213669697003716846, 946151799464134213669697003716844, 946151799464134213669697003716849, 946133302881316060176573356065068, 946151799446425339358935771250874, 946151871981974516236943951659206, 946133302881316060176573356065069, 946151871981974516236943951659207, 946151799446425339358935771250875] sub18_48 (by decide +kernel)
  private theorem end18_48_3x1 : Remainder graph18_48.1 u18_48_3x1 18 reps18_48 :=
    close reps18_48 [x60,x33,x16,x25,x7,x26,x2,x12,x21,x30,x53,x5,x15,x24,x39,x8,x18,x42,x0,x1,x3,x11,x13,x22] [946151799464134213669697003716842, 946151871999683390547705184125173, 946151871981974516236943951659203, 946133302899024934487334588531015, 946151871981974516236943951659205, 946151799446425339358935771250873, 946133230363475757609326408122690, 946133230363475757609326408122692, 946133302881316060176573356065064, 946133230345766883298565175656742, 946151871981974516236943951659204, 946133302881316060176573356065067] sub18_48 (by decide +kernel)
  theorem end18_48_3 : Remainder graph18_48.1 s18_48_3 18 reps18_48 := by
    apply split_at [x56]
    have h : ends graph18_48.1 s18_48_3 [x56] = [u18_48_3x0,u18_48_3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_3x0,List.forall_mem_cons.mpr ⟨end18_48_3x1,(by simp)⟩⟩
  theorem end18_48_4 : Remainder graph18_48.1 s18_48_4 18 reps18_48 :=
    close reps18_48 [x33,x2,x12,x21,x30,x56,x57,x7,x26,x41,x47,x8,x18,x42,x48,x0,x1,x11,x13,x14,x22,x23] [946151799464134213669697003716845, 946151799464134213669697003716840, 946151799446425339358935771250870, 946151799464134213669697003716847, 946151799464134213669697003716850, 946151871999683390547705184125175, 946133230345766883298565175656738, 946133302881316060176573356065066, 946133230363475757609326408122693, 946151871999683390547705184125177, 946133230345766883298565175656740, 946133302899024934487334588531014] sub18_48 (by decide +kernel)
  private theorem end18_48_5x0 : Remainder graph18_48.1 u18_48_5x0 18 reps18_48 :=
    close reps18_48 [x33,x25,x40,x60,x8,x42,x12,x0,x11,x13,x14,x2,x21,x31,x7,x26,x41,x47,x1,x3,x4,x22,x23,x38] [946151871999683390547705184125083, 946151799464134213669697003716761, 946151871981974516236943951659061, 946133230345766883298565175656487, 946133302881316060176573356064808, 946133302899024934487334588530835, 946133302899024934487334588530836, 946151871999683390547705184125084, 946133302881316060176573356064809, 946151871999683390547705184125085, 946133302881316060176573356064810, 946133302881316060176573356064811] sub18_48 (by decide +kernel)
  private theorem end18_48_5x1 : Remainder graph18_48.1 u18_48_5x1 18 reps18_48 :=
    close reps18_48 [x60,x33,x16,x25,x8,x18,x2,x12,x21,x31,x41,x3,x13,x22,x38,x7,x26,x47,x0,x1,x4,x11,x14,x23] [946151871999683390547705184125086, 946151871999683390547705184125087, 946133302881316060176573356064812, 946133302881316060176573356064813, 946151871981974516236943951659063, 946151871981974516236943951659062, 946151799464134213669697003716762, 946133302899024934487334588530837, 946133230363475757609326408122513, 946133230363475757609326408122514, 946151799446425339358935771250740, 946151799446425339358935771250739] sub18_48 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_48_5 : Remainder graph18_48.1 s18_48_5 18 reps18_48 := by
    apply split_at [x57]
    have h : ends graph18_48.1 s18_48_5 [x57] = [u18_48_5x0,u18_48_5x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_5x0,List.forall_mem_cons.mpr ⟨end18_48_5x1,(by simp)⟩⟩
  private theorem end18_48_6x0 : Remainder graph18_48.1 u18_48_6x0 18 reps18_48 :=
    close reps18_48 [x31,x2,x21,x25,x40,x46,x18,x0,x11,x13,x14,x60,x7,x26,x41,x47,x8] [946133230363475757609326408122511, 946151871999683390547705184125080, 946151799464134213669697003716760, 946133302899024934487334588530831] sub18_48 (by decide +kernel)
  private theorem end18_48_6x1 : Remainder graph18_48.1 u18_48_6x1 18 reps18_48 :=
    close reps18_48 [x31,x2,x12,x16,x40,x46,x26,x1,x11,x22,x23,x60,x7,x41,x8,x18,x42] [946133230363475757609326408122510, 946151871999683390547705184125079, 946151799464134213669697003716759, 946133302899024934487334588530830] sub18_48 (by decide +kernel)
  private theorem end18_48_6x2x0 : Remainder graph18_48.1 u18_48_6x2x0 18 reps18_48 :=
    close reps18_48 [x21,x16,x25,x40,x4,x7,x8,x1,x3,x14,x18,x11,x13,x47,x60,x26,x41] [946151871981974516236943951659055, 946151799446425339358935771250734, 946133302881316060176573356064804, 946133302881316060176573356064803] sub18_48 (by decide +kernel)
  private theorem end18_48_6x2x1 : Remainder graph18_48.1 u18_48_6x2x1 18 reps18_48 :=
    close reps18_48 [x12,x25,x16,x40,x4,x7,x8,x0,x3,x23,x26,x11,x22,x47,x48,x60,x18,x42] [946151871981974516236943951659058, 946151871981974516236943951659057, 946151871999683390547705184125078, 946151799446425339358935771250736] sub18_48 (by decide +kernel)
  private theorem end18_48_6x2x2 : Remainder graph18_48.1 u18_48_6x2x2 18 reps18_48 :=
    close reps18_48 [x12,x51,x16,x25,x4,x7,x8,x0,x1,x47,x48,x14,x23,x52,x53] [946133302899024934487334588530829, 946133230345766883298565175656486, 946133302881316060176573356064805, 946133302899024934487334588530832] sub18_48 (by decide +kernel)
  private theorem end18_48_6x2 : Remainder graph18_48.1 u18_48_6x2 18 reps18_48 := by
    apply split_at [x2]
    have h : ends graph18_48.1 u18_48_6x2 [x2] = [u18_48_6x2x0,u18_48_6x2x1,u18_48_6x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_6x2x0,List.forall_mem_cons.mpr ⟨end18_48_6x2x1,List.forall_mem_cons.mpr ⟨end18_48_6x2x2,(by simp)⟩⟩⟩
  private theorem end18_48_6x3x0 : Remainder graph18_48.1 u18_48_6x3x0 18 reps18_48 :=
    close reps18_48 [x21,x16,x25,x40,x5,x7,x8,x1,x3,x15,x18,x11,x13,x52,x60,x26,x41] [946151799446425339358935771250735, 946151871981974516236943951659054, 946133230345766883298565175656484, 946133230345766883298565175656483] sub18_48 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_48_6x3x1 : Remainder graph18_48.1 u18_48_6x3x1 18 reps18_48 :=
    close reps18_48 [x12,x25,x16,x40,x5,x7,x8,x0,x3,x24,x26,x11,x22,x52,x53,x60,x18,x42] [946151799446425339358935771250738, 946151799446425339358935771250737, 946151799464134213669697003716758, 946151871981974516236943951659056] sub18_48 (by decide +kernel)
  private theorem end18_48_6x3x2 : Remainder graph18_48.1 u18_48_6x3x2 18 reps18_48 :=
    close reps18_48 [x12,x46,x16,x25,x5,x7,x8,x0,x1,x47,x48,x14,x23,x52,x53,x15,x24] [946133230363475757609326408122509, 946133302881316060176573356064806, 946133230345766883298565175656485, 946133230363475757609326408122512] sub18_48 (by decide +kernel)
  private theorem end18_48_6x3 : Remainder graph18_48.1 u18_48_6x3 18 reps18_48 := by
    apply split_at [x2]
    have h : ends graph18_48.1 u18_48_6x3 [x2] = [u18_48_6x3x0,u18_48_6x3x1,u18_48_6x3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_6x3x0,List.forall_mem_cons.mpr ⟨end18_48_6x3x1,List.forall_mem_cons.mpr ⟨end18_48_6x3x2,(by simp)⟩⟩⟩
  theorem end18_48_6 : Remainder graph18_48.1 s18_48_6 18 reps18_48 := by
    apply split_at [x33]
    have h : ends graph18_48.1 s18_48_6 [x33] = [u18_48_6x0,u18_48_6x1,u18_48_6x2,u18_48_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_6x0,List.forall_mem_cons.mpr ⟨end18_48_6x1,List.forall_mem_cons.mpr ⟨end18_48_6x2,List.forall_mem_cons.mpr ⟨end18_48_6x3,(by simp)⟩⟩⟩⟩
  private theorem end18_48_7x0 : Remainder graph18_48.1 u18_48_7x0 18 reps18_48 :=
    close reps18_48 [x60,x33,x12,x21,x26,x8,x0,x1,x3,x4,x16,x25,x40,x46,x18,x42,x48,x11,x13,x14,x22,x23,x38] [946133302899024934487334588530825, 946151871999683390547705184125066, 946133302899024934487334588530824, 946133302899024934487334588530823, 946133302899024934487334588530822, 946133230363475757609326408122494, 946133230363475757609326408122493, 946151799464134213669697003716736, 946133230363475757609326408122492, 946133302899024934487334588530821, 946133302899024934487334588530820, 946133230363475757609326408122491] sub18_48 (by decide +kernel)
  private theorem end18_48_7x1 : Remainder graph18_48.1 u18_48_7x1 18 reps18_48 :=
    close reps18_48 [x33,x2,x60,x7,x41,x25,x1,x11,x22,x23,x16,x40,x46,x8,x18,x42,x48,x0,x3,x4,x13,x14,x38] [946151799464134213669697003716738, 946151799464134213669697003716737, 946151871999683390547705184125068, 946151871999683390547705184125067, 946151799464134213669697003716739, 946133230363475757609326408122495, 946151799446425339358935771250719, 946151871981974516236943951659042, 946151799446425339358935771250718, 946151799446425339358935771250717, 946151799446425339358935771250721, 946151799446425339358935771250720] sub18_48 (by decide +kernel)
  theorem end18_48_7 : Remainder graph18_48.1 s18_48_7 18 reps18_48 := by
    apply split_at [x34]
    have h : ends graph18_48.1 s18_48_7 [x34] = [u18_48_7x0,u18_48_7x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_7x0,List.forall_mem_cons.mpr ⟨end18_48_7x1,(by simp)⟩⟩
  private theorem end18_48_8x0 : Remainder graph18_48.1 u18_48_8x0 18 reps18_48 :=
    close reps18_48 [x11,x22,x23,x12,x31,x32,x7,x8,x0,x3,x4,x60,x41,x47,x52,x18,x42,x53,x13,x38,x39] [946151799464134213669697003716714, 946151799464134213669697003716713, 946151871999683390547705184125045, 946151871999683390547705184125044, 946151871999683390547705184125047, 946151871999683390547705184125046, 946151871999683390547705184125048, 946151799464134213669697003716715, 946151871981974516236943951659034, 946151871981974516236943951659033, 946151871981974516236943951659036, 946151871981974516236943951659035] sub18_48 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_48_8x1 : Remainder graph18_48.1 u18_48_8x1 18 reps18_48 :=
    close reps18_48 [x1,x22,x23,x2,x31,x32,x18,x0,x13,x14,x15,x60,x7,x41,x47,x52,x42] [946133302899024934487334588530763, 946133230363475757609326408122438, 946133302899024934487334588530764, 946133302899024934487334588530769] sub18_48 (by decide +kernel)
  private theorem end18_48_8x2 : Remainder graph18_48.1 u18_48_8x2 18 reps18_48 :=
    close reps18_48 [x1,x11,x22,x2,x12,x32,x47,x4,x14,x38,x45,x60,x7,x41,x52,x8,x18,x42,x53] [946151799464134213669697003716712, 946151799464134213669697003716711, 946151871981974516236943951659032, 946151871981974516236943951659029] sub18_48 (by decide +kernel)
  private theorem end18_48_8x3 : Remainder graph18_48.1 u18_48_8x3 18 reps18_48 :=
    close reps18_48 [x1,x11,x22,x2,x12,x31,x56,x57,x16,x40,x46,x60,x7,x41,x47,x8,x18,x42,x3,x13,x38] [946151871999683390547705184125042, 946151871999683390547705184125043, 946133302899024934487334588530768, 946133302899024934487334588530767, 946151871981974516236943951659030, 946151871981974516236943951659031, 946151871999683390547705184125049, 946151871999683390547705184125050, 946133302881316060176573356064774, 946133302881316060176573356064773, 946133302899024934487334588530765, 946133302899024934487334588530766] sub18_48 (by decide +kernel)
  theorem end18_48_8 : Remainder graph18_48.1 s18_48_8 18 reps18_48 := by
    apply split_at [x21]
    have h : ends graph18_48.1 s18_48_8 [x21] = [u18_48_8x0,u18_48_8x1,u18_48_8x2,u18_48_8x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_8x0,List.forall_mem_cons.mpr ⟨end18_48_8x1,List.forall_mem_cons.mpr ⟨end18_48_8x2,List.forall_mem_cons.mpr ⟨end18_48_8x3,(by simp)⟩⟩⟩⟩
  private theorem end18_48_9x0 : Remainder graph18_48.1 u18_48_9x0 18 reps18_48 :=
    close reps18_48 [x34,x11,x22,x23,x12,x7,x8,x0,x3,x4,x41,x47,x18,x42,x48,x53,x13,x14,x38,x39,x45] [946151799464134213669697003716710, 946151799464134213669697003716709, 946151871999683390547705184125039, 946151799464134213669697003716708, 946151871999683390547705184125037, 946151871999683390547705184125038, 946151871999683390547705184125036, 946151799446425339358935771250704, 946151871981974516236943951659026, 946151871981974516236943951659025] sub18_48 (by decide +kernel)
  private theorem end18_48_9x1 : Remainder graph18_48.1 u18_48_9x1 18 reps18_48 :=
    close reps18_48 [x1,x22,x23,x34,x2,x32,x18,x0,x13,x14,x15,x7,x41,x47,x52,x8,x42,x48,x53] [946133302899024934487334588530760, 946133230363475757609326408122432, 946133302899024934487334588530759, 946133230363475757609326408122431, 946133302899024934487334588530762, 946133230363475757609326408122433, 946133302899024934487334588530761, 946133230345766883298565175656450] sub18_48 (by decide +kernel)
  private theorem end18_48_9x2 : Remainder graph18_48.1 u18_48_9x2 18 reps18_48 :=
    close reps18_48 [x34,x1,x11,x22,x2,x12,x56,x57,x16,x40,x46,x7,x41,x47,x8,x18,x42,x48,x3,x4,x13,x14,x38] [946133230363475757609326408122435, 946133230363475757609326408122434, 946151871999683390547705184125041, 946151871999683390547705184125040, 946133230363475757609326408122437, 946133230363475757609326408122436, 946151871981974516236943951659027, 946151871981974516236943951659028, 946133302881316060176573356064772, 946133230345766883298565175656451] sub18_48 (by decide +kernel)
  theorem end18_48_9 : Remainder graph18_48.1 s18_48_9 18 reps18_48 := by
    apply split_at [x21]
    have h : ends graph18_48.1 s18_48_9 [x21] = [u18_48_9x0,u18_48_9x1,u18_48_9x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_9x0,List.forall_mem_cons.mpr ⟨end18_48_9x1,List.forall_mem_cons.mpr ⟨end18_48_9x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_48_10x0 : Remainder graph18_48.1 u18_48_10x0 18 reps18_48 :=
    close reps18_48 [x60,x12,x31,x32,x41,x47,x1,x8,x0,x3,x4,x11,x22,x23,x24,x18,x42,x53,x13,x38,x39] [946133302899024934487334588530749, 946133230363475757609326408122426, 946151871999683390547705184125023, 946151799464134213669697003716695, 946133302899024934487334588530747, 946151799464134213669697003716694, 946151871999683390547705184125022, 946151871999683390547705184125021, 946151871999683390547705184125020, 946133302899024934487334588530748] sub18_48 (by decide +kernel)
  private theorem end18_48_10x1 : Remainder graph18_48.1 u18_48_10x1 18 reps18_48 :=
    close reps18_48 [x2,x12,x32,x60,x7,x41,x23,x1,x11,x22,x24,x4,x14,x38,x45,x8,x18,x42,x53] [946151799446425339358935771250697, 946133230345766883298565175656448, 946151871981974516236943951659019, 946151871981974516236943951659020, 946151799464134213669697003716696, 946151871999683390547705184125025, 946133302899024934487334588530750, 946151871999683390547705184125024] sub18_48 (by decide +kernel)
  private theorem end18_48_10x2 : Remainder graph18_48.1 u18_48_10x2 18 reps18_48 :=
    close reps18_48 [x60,x2,x12,x31,x7,x41,x25,x1,x11,x22,x23,x57,x16,x40,x46,x8,x18,x42,x0,x3,x13,x38] [946151871981974516236943951659023, 946133302881316060176573356064769, 946151871999683390547705184125026, 946151799464134213669697003716699, 946151799446425339358935771250698, 946151871999683390547705184125027, 946151871981974516236943951659022, 946151871981974516236943951659021, 946151799464134213669697003716698, 946151799464134213669697003716697] sub18_48 (by decide +kernel)
  theorem end18_48_10 : Remainder graph18_48.1 s18_48_10 18 reps18_48 := by
    apply split_at [x34]
    have h : ends graph18_48.1 s18_48_10 [x34] = [u18_48_10x0,u18_48_10x1,u18_48_10x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_10x0,List.forall_mem_cons.mpr ⟨end18_48_10x1,List.forall_mem_cons.mpr ⟨end18_48_10x2,(by simp)⟩⟩⟩
  private theorem end18_48_11x0 : Remainder graph18_48.1 u18_48_11x0 18 reps18_48 :=
    close reps18_48 [x23,x22,x24,x2,x7,x8,x3,x4,x12,x18,x13,x14,x15,x34,x31,x32,x41,x47,x52,x42,x48,x53] [946151871999683390547705184125010, 946133302899024934487334588530744, 946133230363475757609326408122424, 946151799464134213669697003716690] sub18_48 (by decide +kernel)
  private theorem end18_48_11x1 : Remainder graph18_48.1 u18_48_11x1 18 reps18_48 :=
    close reps18_48 [x23,x11,x24,x2,x7,x8,x0,x4,x34,x12,x31,x32,x41,x42,x13,x38,x18,x48,x53] [946151871981974516236943951659015, 946151871999683390547705184125011, 946151799446425339358935771250695, 946151799464134213669697003716691] sub18_48 (by decide +kernel)
  private theorem end18_48_11x2 : Remainder graph18_48.1 u18_48_11x2 18 reps18_48 :=
    close reps18_48 [x11,x22,x24,x2,x7,x8,x0,x3,x31,x34,x12,x32,x47,x48,x14,x38,x41,x52,x18,x42] [946151871999683390547705184125012, 946133230363475757609326408122425, 946151871981974516236943951659016, 946151871999683390547705184125013] sub18_48 (by decide +kernel)
  private theorem end18_48_11x3 : Remainder graph18_48.1 u18_48_11x3 18 reps18_48 :=
    close reps18_48 [x11,x22,x23,x2,x7,x8,x0,x3,x32,x34,x12,x31,x52,x53,x15,x39,x41,x47,x18,x42] [946151799464134213669697003716692, 946133302899024934487334588530745, 946151799446425339358935771250696, 946151799464134213669697003716693] sub18_48 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_48_11 : Remainder graph18_48.1 s18_48_11 18 reps18_48 := by
    apply split_at [x1]
    have h : ends graph18_48.1 s18_48_11 [x1] = [u18_48_11x0,u18_48_11x1,u18_48_11x2,u18_48_11x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_11x0,List.forall_mem_cons.mpr ⟨end18_48_11x1,List.forall_mem_cons.mpr ⟨end18_48_11x2,List.forall_mem_cons.mpr ⟨end18_48_11x3,(by simp)⟩⟩⟩⟩
  private theorem end18_48_12x0 : Remainder graph18_48.1 u18_48_12x0 18 reps18_48 :=
    close reps18_48 [x60,x12,x30,x31,x47,x1,x8,x0,x3,x4,x11,x22,x23,x24,x18,x42,x13,x14,x15,x38,x39] [946133302899024934487334588530867, 946133230363475757609326408122541, 946151871999683390547705184125216, 946133302899024934487334588530866, 946133302881316060176573356064937, 946133302881316060176573356064936, 946133302899024934487334588530863, 946133302899024934487334588530864, 946151871999683390547705184125215, 946133302899024934487334588530865] sub18_48 (by decide +kernel)
  private theorem end18_48_12x1 : Remainder graph18_48.1 u18_48_12x1 18 reps18_48 :=
    close reps18_48 [x2,x12,x30,x60,x7,x52,x23,x1,x11,x22,x24,x4,x14,x38,x45,x8,x18,x42] [946151799446425339358935771250962, 946133230345766883298565175656611, 946133302881316060176573356064938, 946151871981974516236943951659289, 946151871999683390547705184125217, 946151871981974516236943951659292, 946151871981974516236943951659290, 946151871981974516236943951659291] sub18_48 (by decide +kernel)
  private theorem end18_48_12x2 : Remainder graph18_48.1 u18_48_12x2 18 reps18_48 :=
    close reps18_48 [x60,x2,x12,x30,x7,x47,x25,x1,x11,x22,x23,x57,x16,x40,x46,x8,x18,x42,x0,x3,x13,x14,x38] [946151871981974516236943951659293, 946133302881316060176573356064940, 946151799446425339358935771250964, 946133230363475757609326408122542, 946133302899024934487334588530869, 946151799464134213669697003716894, 946133302881316060176573356064939, 946133230345766883298565175656612, 946151799446425339358935771250963, 946133302899024934487334588530868] sub18_48 (by decide +kernel)
  theorem end18_48_12 : Remainder graph18_48.1 s18_48_12 18 reps18_48 := by
    apply split_at [x34]
    have h : ends graph18_48.1 s18_48_12 [x34] = [u18_48_12x0,u18_48_12x1,u18_48_12x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_12x0,List.forall_mem_cons.mpr ⟨end18_48_12x1,List.forall_mem_cons.mpr ⟨end18_48_12x2,(by simp)⟩⟩⟩
  private theorem end18_48_13x0 : Remainder graph18_48.1 u18_48_13x0 18 reps18_48 :=
    close reps18_48 [x34,x11,x22,x23,x47,x2,x8,x0,x3,x4,x12,x30,x18,x42,x48,x53,x13,x14,x15,x38,x39] [946151871981974516236943951659280, 946151799446425339358935771250966, 946133230345766883298565175656614, 946151799446425339358935771250965, 946133230345766883298565175656615, 946133302899024934487334588530853, 946133302881316060176573356064928, 946133302881316060176573356064930, 946151871981974516236943951659281, 946133302881316060176573356064929] sub18_48 (by decide +kernel)
  private theorem end18_48_13x1 : Remainder graph18_48.1 u18_48_13x1 18 reps18_48 :=
    close reps18_48 [x1,x11,x22,x34,x7,x52,x2,x12,x30,x32,x48,x4,x14,x38,x45,x8,x18,x42,x53] [946151871999683390547705184125205, 946133302899024934487334588530854, 946151799464134213669697003716878, 946151799464134213669697003716879, 946151871999683390547705184125206, 946151799464134213669697003716880, 946151799446425339358935771250967, 946151799446425339358935771250968] sub18_48 (by decide +kernel)
  private theorem end18_48_13x2 : Remainder graph18_48.1 u18_48_13x2 18 reps18_48 :=
    close reps18_48 [x34,x1,x11,x22,x7,x47,x33,x2,x12,x30,x57,x16,x40,x46,x8,x18,x42,x0,x3,x13,x14,x38] [946133230363475757609326408122528, 946133302899024934487334588530855, 946151799464134213669697003716881, 946133230345766883298565175656613, 946133230363475757609326408122529, 946133230363475757609326408122530, 946151871999683390547705184125207, 946151871999683390547705184125208, 946151871981974516236943951659278, 946151871981974516236943951659279] sub18_48 (by decide +kernel)
  theorem end18_48_13 : Remainder graph18_48.1 s18_48_13 18 reps18_48 := by
    apply split_at [x26]
    have h : ends graph18_48.1 s18_48_13 [x26] = [u18_48_13x0,u18_48_13x1,u18_48_13x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_48_13x0,List.forall_mem_cons.mpr ⟨end18_48_13x1,List.forall_mem_cons.mpr ⟨end18_48_13x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_48_0 : Remainder graph18_48.1 s18_48_14 18 reps18_48 := by
    apply branch18_48_0
    unfold kids18_48_0
    exact List.forall_mem_cons.mpr ⟨end18_48_0,List.forall_mem_cons.mpr ⟨end18_48_1,List.forall_mem_cons.mpr ⟨end18_48_2,List.forall_mem_cons.mpr ⟨end18_48_3,List.forall_mem_cons.mpr ⟨end18_48_4,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_48_1 : Remainder graph18_48.1 s18_48_15 18 reps18_48 := by
    apply branch18_48_1
    unfold kids18_48_1
    exact List.forall_mem_cons.mpr ⟨end18_48_5,List.forall_mem_cons.mpr ⟨end18_48_6,List.forall_mem_cons.mpr ⟨end18_48_7,(by simp)⟩⟩⟩
  private theorem joined18_48_2 : Remainder graph18_48.1 s18_48_16 18 reps18_48 := by
    apply branch18_48_2
    unfold kids18_48_2
    exact List.forall_mem_cons.mpr ⟨end18_48_8,List.forall_mem_cons.mpr ⟨end18_48_9,List.forall_mem_cons.mpr ⟨end18_48_10,List.forall_mem_cons.mpr ⟨end18_48_11,(by simp)⟩⟩⟩⟩
  private theorem joined18_48_3 : Remainder graph18_48.1 s18_48_17 18 reps18_48 := by
    apply branch18_48_3
    unfold kids18_48_3
    exact List.forall_mem_cons.mpr ⟨end18_48_12,List.forall_mem_cons.mpr ⟨end18_48_13,(by simp)⟩⟩
  private theorem joined18_48_4 : Remainder graph18_48.1 s18_48_18 18 reps18_48 := by
    apply branch18_48_4
    unfold kids18_48_4
    exact List.forall_mem_cons.mpr ⟨joined18_48_0,List.forall_mem_cons.mpr ⟨joined18_48_1,List.forall_mem_cons.mpr ⟨joined18_48_2,List.forall_mem_cons.mpr ⟨joined18_48_3,(by simp)⟩⟩⟩⟩
end
theorem checked18_48 : Pack.Checked graph18_48.1 18 reps18_48 :=
  Orchard.Stage.finish joined18_48_4
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_48LLLL : passes 18 ((((reps18_48.take 170).take 85).take 42).take 21) = true := by decide +kernel
  private theorem good18_48LLLR : passes 18 ((((reps18_48.take 170).take 85).take 42).drop 21) = true := by decide +kernel
  private theorem good18_48LLL : passes 18 (((reps18_48.take 170).take 85).take 42) = true := divide 21 good18_48LLLL good18_48LLLR
  private theorem good18_48LLRL : passes 18 ((((reps18_48.take 170).take 85).drop 42).take 21) = true := by decide +kernel
  private theorem good18_48LLRR : passes 18 ((((reps18_48.take 170).take 85).drop 42).drop 21) = true := by decide +kernel
  private theorem good18_48LLR : passes 18 (((reps18_48.take 170).take 85).drop 42) = true := divide 21 good18_48LLRL good18_48LLRR
  private theorem good18_48LL : passes 18 ((reps18_48.take 170).take 85) = true := divide 42 good18_48LLL good18_48LLR
  private theorem good18_48LRLL : passes 18 ((((reps18_48.take 170).drop 85).take 42).take 21) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_48LRLR : passes 18 ((((reps18_48.take 170).drop 85).take 42).drop 21) = true := by decide +kernel
  private theorem good18_48LRL : passes 18 (((reps18_48.take 170).drop 85).take 42) = true := divide 21 good18_48LRLL good18_48LRLR
  private theorem good18_48LRRL : passes 18 ((((reps18_48.take 170).drop 85).drop 42).take 21) = true := by decide +kernel
  private theorem good18_48LRRR : passes 18 ((((reps18_48.take 170).drop 85).drop 42).drop 21) = true := by decide +kernel
  private theorem good18_48LRR : passes 18 (((reps18_48.take 170).drop 85).drop 42) = true := divide 21 good18_48LRRL good18_48LRRR
  private theorem good18_48LR : passes 18 ((reps18_48.take 170).drop 85) = true := divide 42 good18_48LRL good18_48LRR
  private theorem good18_48L : passes 18 (reps18_48.take 170) = true := divide 85 good18_48LL good18_48LR
  private theorem good18_48RLLL : passes 18 ((((reps18_48.drop 170).take 85).take 42).take 21) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_48RLLR : passes 18 ((((reps18_48.drop 170).take 85).take 42).drop 21) = true := by decide +kernel
  private theorem good18_48RLL : passes 18 (((reps18_48.drop 170).take 85).take 42) = true := divide 21 good18_48RLLL good18_48RLLR
  private theorem good18_48RLRL : passes 18 ((((reps18_48.drop 170).take 85).drop 42).take 21) = true := by decide +kernel
  private theorem good18_48RLRR : passes 18 ((((reps18_48.drop 170).take 85).drop 42).drop 21) = true := by decide +kernel
  private theorem good18_48RLR : passes 18 (((reps18_48.drop 170).take 85).drop 42) = true := divide 21 good18_48RLRL good18_48RLRR
  private theorem good18_48RL : passes 18 ((reps18_48.drop 170).take 85) = true := divide 42 good18_48RLL good18_48RLR
  private theorem good18_48RRLL : passes 18 ((((reps18_48.drop 170).drop 85).take 42).take 21) = true := by decide +kernel
  private theorem good18_48RRLR : passes 18 ((((reps18_48.drop 170).drop 85).take 42).drop 21) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_48RRL : passes 18 (((reps18_48.drop 170).drop 85).take 42) = true := divide 21 good18_48RRLL good18_48RRLR
  private theorem good18_48RRRL : passes 18 ((((reps18_48.drop 170).drop 85).drop 42).take 21) = true := by decide +kernel
  private theorem good18_48RRRR : passes 18 ((((reps18_48.drop 170).drop 85).drop 42).drop 21) = true := by decide +kernel
  private theorem good18_48RRR : passes 18 (((reps18_48.drop 170).drop 85).drop 42) = true := divide 21 good18_48RRRL good18_48RRRR
  private theorem good18_48RR : passes 18 ((reps18_48.drop 170).drop 85) = true := divide 42 good18_48RRL good18_48RRR
  private theorem good18_48R : passes 18 (reps18_48.drop 170) = true := divide 85 good18_48RL good18_48RR
  private theorem good18_48 : passes 18 reps18_48 = true := divide 170 good18_48L good18_48R
end
theorem valid18_48 : ∀ k ∈ reps18_48, Packing (Keys.row 18 k) := sound good18_48
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_48 : List Nat := []
def set18_48_0 : List Pair := (Classify.Pack.Term.reps18_48.drop 0).zip [.a 0xb2437a235790817726848253660514f51300123412340 0x100020127 3 [0x40180108a0344400301810c080030201ec00007459,0x40840200100028ab],.s 0x6030201030009003000120192060600200022213c0440003a01400158000a01000002,.s 0x600000000000000000004000400c10004002000200300001000020100020100da0000,.s 0x2201000009000100000003110a01680000000405060016016a100005100004041a,.s 0xa00000001004200080002040301060100200001c00400010a005c000a046804a80707,.a 0xb2437a273690614716456258480523f51300123412340 0x60060346 1 [0x1030182000259a,0x241014000028ab],.s 0xa020609030040022000020011030a0024200008da0444012200400112001001bc0915,.s 0x2001000000020000405040000000006040120000802020002003e031e]
def set18_48_8 : List Pair := (Classify.Pack.Term.reps18_48.drop 8).zip [.s 0x10000000050000003009000108000000000a040014020a0302020200380614,.s 0x20002000a002000000003002c05060000000c00000100000c050a016200360306,.a 0xb2438a235890815827467135660312f34500142514250 0x100020000 14 [0xd8a02344029a1818f0809d82028c00006479,0x4182019c0000269a,0xd840164100027ab],.a 0xb2438a235990614804254735671526f61300123512350 0xa0060000 17 [0x914020401a0c0f42000468a,0xdc00001789,0x10200017ab],.s 0x48220220002007000002031104000e0000002801001400020800421108032c061f,.s 0x600030000001300000013060000360000090c00060122006201000500000c0106,.s 0xa020a00020011004000020110020000221012003c0004001a00000508025a0188000d,.s 0x60222004110020002000600921204200c0012103c01020002012a00400110014e021b]
def set18_48_16 : List Pair := (Classify.Pack.Term.reps18_48.drop 16).zip [.s 0x4040600000002000400000801e500400010011500800000004000400048004800d80007,.s 0x603000400000402001100800205010400040090000044d102000000001901440113,.s 0x120003021400320106000100050060092822300010020006d0060b001400010290011c,.s 0x2000000020202000100000003002e012200000014000001220042010a007200360306,.a 0xb2438a253680526201377169551364f14900346934690 0x4000012a 1 [0x3100a180c20003478,0x410081000289a],.s 0x908000123085002630001060304120504100000180004281001da0c680010049c041d,.s 0xa0002000a0000006000020000000a0132100000ca0404002201040110000a01800201,.a 0xb2438a283690614805466712572345f51300123412340 0xa0060000 1 [0x110406c0000259a,0x84300c0806410003789]]
def set18_48_24 : List Pair := (Classify.Pack.Term.reps18_48.drop 24).zip [.s 0x900010008024a01430001060304120102100001160500040201fe001a055805ba0619,.s 0x10500050014004600000504007404010500000004400609005d0040022100460514,.s 0x30002000103010201000102010001000101710010000000da0851004c000c04d3061e,.a 0xb2438a2836908148475660412f4530713250152315230 0x80000468 1 [0x2440081814080d820280000559a,0x10080c82020000037ab],.s 0x410002001200440107200500010214280800240200000112c302290810009000550006,.s 0x8220000008000322000042110402060090001c04000002010a000a054a0032041c,.a 0xb243aa256890615805235637471326f61400123412340 0xa0080000 19 [0x52001c700e1800c500d100b030006489,0x41001c3000278b,0x140409c0000279a],.s 0x300000012020808000000000000280918000000080044041001000002002200320210]
def set18_48_32 : List Pair := (Classify.Pack.Term.reps18_48.drop 32).zip [.a 0xb243aa256890614804234735671526f61300123512350 0xc0060000 23 [0x4d0c04c1007040003589,0x382000178b,0xcc0000179a],.a 0xb243aa256890614804234635771326f61500123512350 0x120060000 33 [0x411c0574602151401003009d10027020006589,0x410c02742000278b,0x610400580000279a],.s 0x60006000002020209001200e1000a00640012101a0604000200020008051000100018,.s 0x2000000000200020000000202000a00660000004401000000010000420022002e0200,.s 0x2000000020200000000000100000a01600000004400000012010000420022013c0202,.a 0xb243aa275690614713466128380425f45300152315230 0x40020156 1 [0x20c06081420003579,0x608100000278b],.s 0x6000a00000008010c0004050410650010017112100001001000390508020801c8031b,.a 0xb243aa275890815823467135660312f34500142514250 0x20060000 1 [0x800001479]]
def set18_48_40 : List Pair := (Classify.Pack.Term.reps18_48.drop 40).zip [.s 0x220022000300010000000011000060000000080040002401001000001200020810,.s 0x1200120022090500000022000a0820000001520006080003220300010200120005,.s 0x300030000000902440003020105000116001200500050040402d000040000031a0a10,.a 0xb243aa2759908148253471345f4601612350152315230 0x120000000 34 [0x18604059000002679,0x2704026f0c0610200c2040a140000568a,0x138040e940000278b],.s 0x6000a000000630000006306000066000008080600010201020300000200040114,.s 0x20201040000002100000360030a0042000000400646002a01220440004000040810,.s 0x90003000a000000600003020100000014001201440402050200f00008000a01000100,.s 0x30009000300220003000511410a000062120001160006003003f2090000000004000a]
def set18_48_48 : List Pair := (Classify.Pack.Term.reps18_48.drop 48).zip [.s 0x60000000500050201000000650005001100650000030304120054010000000004060a,.s 0x30009000600000012000504010045000000601200010200f006010008000901120101,.s 0x30088001600240002220400040074280c007012800203406002200804110141dc0034,.s 0x90004040503050005000500611069021100451200030304d2085003400010110b0628,.s 0x30002000103010201000102010001000101710010000000da0851004c000c04d3061e,.s 0x600020000000100000042020001620000080800040022010601080040000a0218,.s 0x3030000000000000000030003000a0056001201080000010200d80000000201020104,.s 0x1200120022030500000022000a08260000014a0006010202200a000102011a010d]
def set18_48_56 : List Pair := (Classify.Pack.Term.reps18_48.drop 56).zip [.s 0x12000000060004000000000800003c00000100010202200804030a000c0305,.s 0x800000108000c0006000000000a0200000401020002200003003901200720,.a 0xb2734a2357908157138682435f3601612450142514250 0xc0020000 28 [0x345019080410c064100d410005479,0x240807c0000269a,0x180806c000028ab],.s 0x6000900030001020200010022000a0080002a20280044110e013a0102120200680113,.a 0xb2734a235990614713453805682546f61200152415240 0x40000153 1 [0x3080600101000367a,0x6101010002789],.s 0x60905090200210943000000220006002203a029240146283209660902082000700510,.s 0x20200000100010201000801020002001204b201210003014b014d044900d90111062e,.s 0x600000000000000000010002000200010008900200300000400100100020000dc0000]
def set18_48_64 : List Pair := (Classify.Pack.Term.reps18_48.drop 64).zip [.s 0x3120004000c1200030806040000000000081258004206200201000000010454010d,.a 0xb2734a2536713453025889024f2610914560154615460 0x80020000 14 [0x70c020406010003678,0x60206c0000279a],.s 0x2200000081000900032102000311000100002c08c20154050c008a0100050200460912,.a 0xb2734a2536713843508280695f5140691240124912490 0x40060127 1 [0x4200850002567,0xc3000179a,0x10000018ab],.a 0xb2734a253671346350828069461295f51400192419240 0x60040000 7 [0xc500c403c20141014302000006578,0xc200810240000379a],.a 0xb2734a2536713843508280695f5140612940192419240 0x40000197 2 [0x188040c04100c50004567,0xc2000179a,0x8000018ab],.s 0x60303000602080210030906440020001000900078044004400a08002400010a850120,.a 0xb2734a263571583302616809582594f24100194519450 0xe0040000 7 [0xdc3031c203001016400004467,0x2880000179a]]
def set18_48_72 : List Pair := (Classify.Pack.Term.reps18_48.drop 72).zip [.s 0xa00180000034410300021120021000009000004d0020006110a880604002002100132,.s 0x606000402140200080800500000000000500008000004010401091400110014000c,.s 0x600051100050308140000001065008000100184004100422049001d00000441008a040f,.s 0x5060a02080044055001100000000003480000005222000401050500090410110a,.a 0xb2734a263730261251488069771456f69400194519450 0xa0000197 7 [0x3040330c0b8201d0404c00005358,0x240401c0000259a,0xd0402c000028ab],.a 0xb2734a263735061240515647871496f48900196819680 0x2a0020000 12579 [0x3c77d1c007f4286001fd0b140dccf1c403e2d630c05121302037c44a040548c6000008238,0x2f7dd50805a2d141000259a,0x3c77d0400729cc000028ab],.s 0xa00000008000800080040000220000002000002c00400000000020003004d019f0006,.s 0xd0402010101030043000000000106016a11020114111001580052111a215a0614]
def set18_48_80 : List Pair := (Classify.Pack.Term.reps18_48.drop 80).zip [.s 0xa00110001002200470502220000060000000400c608440026002e0802010001780002,.s 0x8000401020408000901240000000001000a21000200600015030004790112042a,.s 0x12000001020804000000000800003c00000102030000220016030a04200305,.s 0x1100000801000c000500000000090100000200001b040904000201000d060a,.s 0x18001000000800080400000000090100000600000302030a0304010019000c,.s 0x30000000a000604030000000000300000040200300b090101020003290201,.s 0x1000400040001000300000000000305000003034100030041060500170a0a,.s 0x5000400040005000000210000000001000c0100030c06014000090c0901510c00]
def set18_48_88 : List Pair := (Classify.Pack.Term.reps18_48.drop 88).zip [.s 0x50001000300050124000000000006002808000056012c03060204031200500101,.a 0xb2834a235880637350616724571495f51200192419240 0x60120246 1 [0x248030701860003489,0x184000169a,0x10000017ab],.s 0x900080200040004100054052710000001001000210002021001d001430819008d003a,.s 0x90a0000110842012a0a2200000000003000210303082902640601001112210234,.s 0x3000a0800000a0000005c04010003000a04b20114140000c20001000003480301030c,.s 0x500412001200611050008200300120003042315050003037000fb014001410310012f,.s 0x70802000d0208004d00270000000000320409021200000043004012500409141e,.s 0x30824024018041001004328030003000600a30d10201204c40803100109590052001e]
def set18_48_96 : List Pair := (Classify.Pack.Term.reps18_48.drop 96).zip [.s 0x432209280010250842080300000000013100212402041712560911000801191218,.s 0x30000020100060105000402270003000a00a10514002103d1082902220220010d0113,.a 0xb2834a2359908148374571524f4601613250123512350 0xe0000000 6 [0x1c00001679,0xd44020c30298201d0101ec0000568a,0x1a0000017ab],.s 0x100011000908080926022500000000061201000202027900040622007000010322,.s 0x220181010000031100000100201204000501c10002083312520010031110980b09,.s 0x600000001040050060d060d00800008010906980000421802090614000004d10101,.s 0x8000a020001410220010800011100001101a103100241021904900551000d025a003a,.s 0x30021016301080147140300030006050604c2101c0154042a00f4102600180236000c]
def set18_48_104 : List Pair := (Classify.Pack.Term.reps18_48.drop 104).zip [.s 0x300030010000000440403000300060c0600f001060806010600f00042010a02200101,.a 0xb2834a253890817847567263560413f41200152315230 0x20060157 1 [0x2080c00002459,0xc1000169a],.a 0xb2834a253890417806477263561345f41200152315230 0x140040000 91 [0x6c2805d44024306068b0808c008075400006589,0x1d41006141000269a,0x6e180198200027ab],.s 0x300000104010002460609001500010004062400c1000208f0000a00200211128c0919,.s 0x60000010e0108000d001000100004000400c10003023000200408060800dc0737,.s 0x60000020400110200001000100008000806d8040102010629001000110acd0201,.a 0xb2834a263580637302616749579125f24100154915490 0xe0000000 7 [0x786019c502c04016c102ec302582009000007458,0x78200c8000341000389a],.s 0x140000000400042000002c2028000000000200000002020c000001004d06050417000c]
def set18_48_112 : List Pair := (Classify.Pack.Term.reps18_48.drop 112).zip [.s 0x220182000800080001000300021000110001c104110048010504090090011d0006,.s 0x8000000000104004d00200001000000000500040000110242010d0403065404010022,.a 0xb2834a2638908148475660413f4520715230123512350 0x40020468 1 [0x608080000259a,0x6180820002679,0x2100a1808200037ab],.s 0x4200000010004200032802002222000000011410d601040002002208020300116e0308,.a 0xb2834a2638908168456760435f4120713250152315230 0x60040468 7 [0x14400c3028101020200000559a,0x1040183008200037ab],.s 0x30040210a0101024c2409045100010008030020c1004110c80229061504100489211e,.s 0x902080308004c040100040000000001400a0100030079200000400040014a0436,.s 0x300080000016402010004000000000520020800020278000404080041114e0308]
def set18_48_120 : List Pair := (Classify.Pack.Term.reps18_48.drop 120).zip [.a 0xb2834a263830271251477859680694f61400194519450 0xa0000234 7 [0x21c024501a1001030210801c101c0001c60008356,0x3040200000259a,0x20401c000027ab],.s 0x29036008090040080200000000040300110011010108490043104004160624,.s 0x412210002002000001200200000000084210000010010124020041004d0416100c,.s 0x60003030c00020047002d062900010004006009d5000108d3082a0200030002cc0329,.s 0x2100810010100408000006008112000001050006000090404b000304130019000c,.s 0x20000030000000203000002000a00800010004e014200000108000000040092021b,.s 0x2100810000002410050004008112000001020004010890406804080008414e0314,.a 0xb2a34a356780326361727149560594f51200192419240 0x120060000 7 [0x78900ad20066870231180798500f91000d830007458,0x3d0800b01000278b,0xb0400600000289a]]
def set18_48_128 : List Pair := (Classify.Pack.Term.reps18_48.drop 128).zip [.s 0x90009020a010100400001120300060106194200460100102603f60002012e016a0106,.s 0x30010000000090a000a020003000a048201140000009200030000045001000008,.s 0x30003000000050102000200030003000600e10112000305f502250002042103010532,.s 0x110082221000011024080018070082220600c000530613014010020103005a0115140c,.s 0x420200220322000003000010000200001410e401790002040a0a030005009c010b0a00,.s 0x80011000000881040020600810a000140000001000004020400900044202000140204,.s 0x4000000140014080008000060000000000001000000010401000300400800000c0030,.s 0x90002020200020002120300060000006a010e0100000002900006110800780211]
def set18_48_136 : List Pair := (Classify.Pack.Term.reps18_48.drop 136).zip [.s 0x8000000180018080000600800000000000001000004010001000300400400000c0030,.s 0x2001b0090001200030a0412810a14008610700456000403000392000201020162011d,.s 0x3008120000013000200070081220008060122000a0002030600f60004010e014e0004,.s 0x9000300180001000800600a030003001200820118000300d000050903040001101406,.s 0x4100002010002028010011080100000000100300051003014300130441044c00161206,.s 0x4400002014001408002800107500000000000502080101041100000100061801150018,.s 0x600000010000000000a020012001209c110100203000904010003084501080000,.s 0x8000500080018090c0049090200120003040308002400030200d9000211690510002b]
def set18_48_144 : List Pair := (Classify.Pack.Term.reps18_48.drop 144).zip [.s 0x60006020500100008021000100008000004980400060006050014000102d9011a,.a 0xb2a34a375880623350616724571495f51200192419240 0x60100000 8 [0x108014702060003489,0x830202000269a,0xc0000178b],.s 0x5000802000000001000400500001200030003104d0001000101d1054100100118000a,.a 0xb2a34a3759908148234571524f4601613250123512350 0x20020000 2 [0x810001679,0x208080000268a,0xc0000178b],.s 0xa020001000000000c030000041200001405c112580041000900240048041108120002,.s 0x502000000000a02080040050200120003046100110001000101d10002114c130a0022,.s 0x60000000402240200080000600000000000600008000004010401094400110014000c,.s 0x820010002000062804008222000004000212d20000000202200802030211700016]
def set18_48_152 : List Pair := (Classify.Pack.Term.reps18_48.drop 152).zip [.s 0x300090003002200050a03120300060064114603140006003000f2090200001104011f,.s 0x100011000108000800000100000000000001000000005900040003006900340006,.s 0x40024002408000800006000000000000100000001040100030041080000180018,.s 0x300011100480800000208030000000004020042004010400808004300210021001e,.s 0x2203830108000800400405010000801204110400d800410050002d0040044940920035,.a 0xb2a34a385990617805267243561345f51200142314230 0x20060000 1 [0x3040800002489,0xc1000178b],.a 0xb2a34a3859908168264560435f4120713250152315230 0x2000015a 1 [0x810001479],.s 0x1200100020000300020000000008040022004e00040102010209020102016e0119]
def set18_48_160 : List Pair := (Classify.Pack.Term.reps18_48.drop 160).zip [.a 0xb2347a2536713823504880695f5140691240124912490 0x40040356 1 [0x820001567,0x40814000028ab],.s 0x20000000000140004080000020407080a00220220000007000100000000d8008c0003,.a 0xb2347a2536713823504880695f5140612940192419240 0x20000356 1 [0x830001567,0xc1000179a],.s 0x2000b0000001000030003012a010a040600000500000a0158000a006801320e0b,.s 0x100010000020003030112030a0112010600000252000a016c0000017801060b01,.s 0x60000000200010000000100000022000a02402120000200a104020001010000a8021e,.s 0x20000000300010006000200030006000e004a02220110000403080004012400c4021a,.s 0xa0800010200620022020b000a01000222013e0022010001040018005a031800360a0c]
def set18_48_168 : List Pair := (Classify.Pack.Term.reps18_48.drop 168).zip [.s 0x2000800000804000402100002040b000a004a0220100007000102001100d804b8000b,.s 0x60000000000000004000000060043000a004a22200002011001000103010100890000,.s 0x2000a0000004b00120001060a042e001400000700040001100012011200200400,.s 0x600000002020000060004004000000024006c222201000100000000060012006c0300,.s 0xa08000000004200220012021306000222201000220000000200100048010a01020004,.s 0x10029110000000808000208220003000300000203012000791203026901340805,.s 0xc00080000001101d8002904200020000002032100020208a900120623007100350213,.s 0x600030302000200060304004100440050026622220142012002300000010a006e0500]
def set18_48_176 : List Pair := (Classify.Pack.Term.reps18_48.drop 176).zip [.s 0x440001000001022100000100051049210000132100000302d2041f0212010900141212,.s 0x8000100140800001401c00c040467000000030200020302300032081101d800240103,.s 0x2000502000205000000060061000301320000021101000841000b031910140628,.s 0x600000002030200060004004b001402560076222201000100021400060010017c0307,.s 0x9000202090000002900030002000a0422000005030011010a0002015112160a24,.s 0x600030021002200020603002100140252007020220c06002000740800010809880011,.a 0xb283aa256780637712955036162394f34100192419240 0xe0060000 21 [0x4050170402b0302a82021810005458,0x20100680000247b,0x34300a42000289a],.s 0xa00060000008a0293061002a0060c0084007601520002012000060202011240aa010f]
def set18_48_184 : List Pair := (Classify.Pack.Term.reps18_48.drop 184).zip [.s 0x303110800001000800a21000a048206020a41015100630220244004000009128d0315,.s 0x84008c0a00000112000000040c181800800080000104010824000402014008031a,.s 0x30012020900000812000006020000003a0918081204440414010400000020011e0200,.a 0xb283aa256890614804377152661345f42300123512350 0x20040000 1 [0xc00001589],.s 0x30000000003000000000300030012009a001201080102000000d20000000201040201,.s 0x602010005000500040004006100010029000800030204009a0000020000de0614,.s 0x60012020c00000811000004440414000000390a18050104010028000000110205032f,.a 0xb283aa256990417806347263561345f41200152315230 0x20040000 1 [0xc00001589]]
def set18_48_192 : List Pair := (Classify.Pack.Term.reps18_48.drop 192).zip [.s 0x50000001000100898002100220ca0060200030801000308210161060001101089020d,.s 0x20000100023002100220012038206060a22000200160c0400100004000800500000000b,.s 0x22000000121022000000000222000018060070005c0900030000060a00011201140302,.s 0x9030300030001008406060201001200840150021401501014001600060102012e0300,.s 0xa02850000002112a0060000001418008800fa411a01040810080a0004012009180200,.s 0x850084120000040a000000002c18180080008000200809080002040a1940080002,.s 0x300120003000000000000020401180000090000700240000400050a11000508151400,.s 0x3000400000005020500040000007900010308006903400201029a0005020904c6120c]
def set18_48_200 : List Pair := (Classify.Pack.Term.reps18_48.drop 200).zip [.a 0xb283aa2659908148364560415f4230713250123512350 0xc002012b 1 [0x100603108040080240000447b,0x80502c8805c0c0621002810005679,0x1c8605408072080380000478a],.s 0x30a00000604200321000900a508010609000000f8010202d1188200010205100d0022,.s 0x404020010000001120000056100000a000030000a0d12010008140012016a09240502,.a 0xb283aa275690415713858063461423f45200123512350 0x4000012b 1 [0x82000147b,0x6181420002679],.a 0xb283aa2756806347139661423f3501512940192419240 0x4000019b 1 [0x101000189a],.a 0xb283aa275690614713868034561234f35200152415240 0x20040156 1 [0xc0000189a],.s 0x104000205060004000c0085005102000005026901000a100448000400991115052b,.s 0x2401000005210000022001000a08e102000003019800030414004f0990040a0010060a]
def set18_48_208 : List Pair := (Classify.Pack.Term.reps18_48.drop 208).zip [.s 0x400820004128400040600004400e01200068008080000040000010008006058140027,.s 0x300000003000000210020048000080601030800600242000810880011000018d50c00,.s 0x220022001201930022058006060a06007000060012012001040802011209240101,.a 0xb283aa275880394713953624560514f51200192419240 0x40080000 6 [0x81000147b,0x18602080a080c0000469a],.s 0x20400200021080100820600000000220c8041811003080508010001091908520622,.s 0x2100030021112200000000002200001800002000160952030a00280a00010001100306,.a 0xb283aa27589081483467f713046052612350152315230 0x40000000 6 [0x408140000247b,0xc00001579,0x100000169a],.a 0xb283aa27589081483467f713036052612450152415240 0x60000000 4 [0x1010180000247b,0x14102800002579]]
def set18_48_216 : List Pair := (Classify.Pack.Term.reps18_48.drop 216).zip [.s 0x2000020085008201100c04040100840a04140100101401000810710000007910c80a20,.s 0x220003000600000211000004400005000012000070140100100229000000010808022a,.s 0x8000000000101000000001000000000000022000201000102020c0014111201280305,.a 0xb283aa2758806347135661423f3501512940192419240 0x18002019b 33 [0x18108018d0200af00000347b,0xc022813191009f78601a542000469a],.s 0x22000300030000021200001402000011000070081404400006092a00000100001a0807,.s 0x1200120022012300000000050200000006007800560c2401000108000a092209240102,.s 0x1200000042010200220022058006060a0600700006002201100120010a082209220101,.s 0x50221000600060004000400610004000100290801000104650910000000da0101]
def set18_48_224 : List Pair := (Classify.Pack.Term.reps18_48.drop 224).zip [.a 0xb283aa275980394713963624560514f51200192419240 0x20080000 2 [0xc00001578],.s 0x24000500241024080100000000086200001800000010000800090900010c10090f0a22,.a 0xb283aa27599081483457f713046052615230123512350 0x20000000 2 [0x3040c0000247b,0xc10001679],.s 0x24000500241122000000000860022900001800001002010c10082b0a04020101010915,.a 0xb283aa27599081483457f713036052612450152415240 0xc0000000 24 [0x1708012080680000347b,0x160801e081300000368a],.a 0xb283aa275990614803457135661234f35200152415240 0x60020156 3 [0x100000147b,0x2410180000268a],.s 0x800000000080500000010000000020000000000110400040400071112040b01060012,.s 0x800000000010000000000000400200000000002011201000300280210121101100407]
def set18_48_232 : List Pair := (Classify.Pack.Term.reps18_48.drop 232).zip [.s 0x3000008000c00850604000100340020008902180200024900110305060812d8032d,.s 0xa00030201000000a5060c0380000506090061029002430204408a00050214504b0c14,.s 0xa008200850a820010180000000211141401e002090100040900190008002800080137,.s 0x3001400020202002206000a050054002404a400780102006004000000093012040021,.s 0x30000021000120004020400010021002008a000100202026004010a0003b110cd0125,.s 0x3000010001000040204000100010020088400090001024008290800039110cc0139,.s 0x3009000050200000212080a81122400a40142104200020104046400080a20009e0019,.s 0x300000002020200020300000600040040005c014200000108000000080098021b]
def set18_48_240 : List Pair := (Classify.Pack.Term.reps18_48.drop 240).zip [.a 0xb2a38a356890815827457135660312f34200142514250 0xa0000000 14 [0x170c0b820150404c00004469,0x340000147b,0x580000179a],.a 0xb2a38a356880427713563604261294f45100192519250 0x20000198 1 [0xc00001589],.s 0x120010020100350002080102002802002208e00198041201040004019300480103061e,.s 0x2030100080800110180003106030000000a04c10141046310a00032046300380221021a,.a 0xb2a38a3659908148245660412f4530713250152315230 0x2000015a 1 [0x800001679],.s 0x210000001410240000000018050070000008010220030208610402090402210108001d,.s 0x2090207040203880191061100c1061803e800b0114c0112002809da016601202054061a,.a 0xb2a38a365790415713828064561425f42300123512350 0x400c0000 1 [0xc0000147b,0x51006300850003679,0x84000189a]]
def set18_48_248 : List Pair := (Classify.Pack.Term.reps18_48.drop 248).zip [.s 0x301000021012000200602020000120182000001500c66003200240842002810a80404,.s 0x400820a000111001200820a000000000209860406000001200018000800020019,.s 0xa00000002020000a1000106110080060800a100510003108b001202010040509f0024,.s 0xa0209001800000001017800000a0000000463011008010004081f0512081808020612,.a 0xb2a38a3756906147168280546f6230513240123412340 0x8000012b 3 [0x2020200000247b,0x60c080402010003579,0x3840341000289a],.a 0xb2a38a3756906177258680524f5130614230123412340 0x80020000 4 [0xe200408040602c10004459,0x68203c0000247b,0x3040401000289a],.s 0x300220003000000000000090000010000080800690142080900010011000100070c00,.s 0x20000000000021000006030a0200220c8001010003108908010003085108010000]
def set18_48_256 : List Pair := (Classify.Pack.Term.reps18_48.drop 256).zip [.a 0xb2a38a37589081482746f716060523513240123412340 0x60000000 6 [0xc10140000247b,0x1010280000269a],.s 0x1100200014800120092081006000902002204c2109004410800022c0061004810350835,.s 0x1000120108000008080831000000020000002200500502002800080503007800200628,.a 0xb2a38a37589081782467f725056013614230123412340 0x60020000 6 [0x80000147b,0x2410180000269a],.s 0x100000081008500010804060100010c010101004100121050409b0005029908ce1212,.s 0x220003000300000012000011000000140a0070001e05420006092a0000010001000207,.s 0x1200110002010100000000000300000106001a0056002201200060080a093000240909,.a 0xb2a38a37599061780527f756061324514230123412340 0x20040000 6 [0xc0000147b]]
def set18_48_264 : List Pair := (Classify.Pack.Term.reps18_48.drop 264).zip [.a 0xb2a38a37599061780527f756061324512340142314230 0x20000000 2 [0x800001489],.s 0x10001101080000080808320000000100000422001801020060000c0522007802180020,.s 0x1000000148000901010a8006030a02002200820811000310a900280003007802310407,.s 0x3000000000000000a0000000000000520011001020516001200280100000201100419,.s 0x1010000000000000101000000000000000201000108010400300104001800220014050f,.a 0xb2a38a375990614805247152661345f52300123412340 0xc0040000 6 [0x280806c0000247b,0x280c0a6100381000368a],.a 0xb2348a253680526340515946779124f46100126912690 0xa0060000 1 [0x94300c0807410003378,0xd80000189a],.s 0x200000009000000020011000302200122050800000304040a017a010a01680026071d]
def set18_48_272 : List Pair := (Classify.Pack.Term.reps18_48.drop 272).zip [.s 0x1404000188080000040005046b00011100100000030041041500090090011a0012,.a 0xb2348a253680327371457469590614f61200152415240 0x400a0153 1 [0xc50001568,0x60814000027ab],.a 0xb2348a253890817826577243660514f51300123412340 0x20060127 1 [0x3080c10002459,0x80000169a],.s 0x30004000000130004000402050062090b00300310000202d40514084200080099000a,.a 0xb2348a253890814827567134660312f34500152415240 0xc0060000 13 [0x3038110600e0a0600c0342014020006579,0xa8180882000269a,0x3208054000027ab],.s 0x3000300010006000300030006010e014a03120110000400ce0004012e03040119,.s 0x20005000300020004000500040042000900681201000002130cc80002026000910229,.s 0x804000a000000220062022802280014021401620012010401200100024a0048002e0206]
def set18_48_280 : List Pair := (Classify.Pack.Term.reps18_48.drop 280).zip [.s 0x20003020000020103000b010901320330001c01120140000000da0018037001940e11,.s 0x3020100020000000600010211000c0028015203120002000000f2030600320060010c,.s 0x201000300000000000800120500030a002a000004400402101803010104000b1430,.s 0x502100002002200040800000400410009102112010401000311c1000100500196003c,.s 0xb000a00000009005800020002040a042a000000220021090a0100015906040013,.s 0x600000002014000060a07004000140936006c12120100010001540006001210780700,.s 0x60001010600010000000100090010000900411110000300b004710003047100b00606,.a 0xb2348a283690614803566127471325f34500152415240 0xc0000000 1 [0x1908016080ac0000359a,0xc860310405a0014c20004789]]
def set18_48_288 : List Pair := (Classify.Pack.Term.reps18_48.drop 288).zip [.s 0x30000000400040004000402050062000001430310020006c90101004b0605009c0006,.s 0x900070802002003610209024a020c0120005a01000022200208ec0442005a01aa0218,.s 0x6008a0a000002001201830a0000060162088e0100040a0002000a002a002e0504,.a 0xb273aa256990814823567134660312f34500152415240 0x20020000 1 [0x800001579],.s 0x1100140000000408040006044300020a0306010000070004500000000900980003,.s 0xa0a0508030003000400610006206000020053021410130006244400010011019f0e22,.s 0x500000001000400010006004200020003020000020903014d0003010400980606,.s 0x60012000206050821000c06850050001101b80a180001001010b4050004110010032d]
def set18_48_296 : List Pair := (Classify.Pack.Term.reps18_48.drop 296).zip [.s 0x810084120000030a00002218120082002a008203001032050a0200000000040203,.s 0x2700100011100300060006014300061812000a121601560004010400040038000c0210,.a 0xb273aa265890814823677153460413f45200123512350 0xa0040000 1 [0x2420050403c0000348b,0x4440210c0c4201f0403c00005569],.s 0xa0206008400a001200c0000020c00000a007a4008010200020d220010002209100213,.s 0x200900012001402850a04020400410c1008880078080002000c0c0555003048d40900,.s 0x810000002100000a00060101090c110080011103004058089400050010481b0000,.s 0x1200120260000009010000002200000018103200040206080200220300012a01160000,.s 0x22000000000600000000121180000a1212019010100010000009000000000200100203]
def set18_48_304 : List Pair := (Classify.Pack.Term.reps18_48.drop 304).zip [.s 0x12002206000900001002a0081100080a0802a90202022110080304003002dd0112,.s 0x2150000052200800801060004410c2100800651000008020d5800000918119d0608,.s 0x900080008000a012000e800030420000205000298060301e100200602003901540631,.a 0xb273aa285780637716946253450413f41200192319230 0x20040000 2 [0x800001589],.a 0xb273aa28579041780637f746061325412530152315230 0x20040000 2 [0xc00001589],.s 0x1000500040001000600420003000201010003050301590003030501990606,.a 0xb273aa28579081583567f713036042612450142514250 0x60000000 4 [0x3800001479,0x80000148b,0x240000169a],.s 0x12000001185008201040c04010002a504010a0400001243002908750048084009c20329]
def set18_48_312 : List Pair := (Classify.Pack.Term.reps18_48.drop 312).zip [.a 0xb273aa28579081783567f734046012613250152315230 0x20000000 2 [0xc00001459],.s 0x2000400040004000400060062000000020149000306000101004b060501980006,.s 0x3010001830aa201220602002304240ca60068001403461034013a06680102408a0417,.s 0x5012201e30aa00120060002430e280ca00032400c01461032093a0c62013001220417,.s 0x4000400800aa0002606000064106006200ca0022103000a010800060800495104013f,.a 0xb273aa28599081683657f713060425412530152315230 0x20040000 2 [0x800001479],.s 0x900000000000a00000011000004030000000002101002003005010001010000250201,.s 0x900000000000000110000000300000000002201100006110a00300100050001020104]
def set18_48_320 : List Pair := (Classify.Pack.Term.reps18_48.drop 320).zip [.s 0x100830000008100011404010100810408120100510011405810950155001108d41212,.s 0x10980000a00810240140100050854040811010238010302f812b10350041802c8010e,.s 0x8100800a0000000030180a00811212048200150402086101090401000900380204,.s 0xc0c030a0501040200006100020053001200a2001110122547010a200b1482110b0f00,.s 0x20082008102000a000000180a0080121200e200101010090109050000004004070028,.s 0x82008a1811008900090c09008212000000010c040208b1040200020121000d0218,.s 0x81008018020022121002820a0c008611600000012001080100040800620088040a,.s 0x40082000201030a1000820a00000001a6080201060000082000180008009a0911]
def set18_48_328 : List Pair := (Classify.Pack.Term.reps18_48.drop 328).zip [.a 0xb2a37a385680627716456239450312f34100192419240 0x8002019b 3 [0x240000148b,0x20c04450002589,0x303000179a],.a 0xb2a37a3856908168265771246f6031341520152415240 0xa0020000 6 [0x28100e0300d0805c10004459,0xa040440000248b,0x150804c1000279a],.s 0x10220030000000a0102000000000100000868000901420008080b0051080010150a2e,.a 0xb2a37a385780627716946234550312f34100192419240 0x8002019b 6 [0x140000148b,0x2880403000269a],.s 0x800040a24001400d108040604086800200c00000000000001080c00400a0808c90033,.s 0x1000120008000009090830000200000000002200480500000000080502006000100036,.s 0x20200810080000306030a020c06014601b0001001040000095a0020001010980b1c,.a 0xb2a37a385780625712466152350394f34100192419240 0xe006019b 6 [0x203003c20030100140000448b,0xa470198602745022840134300502000669a]]
def set18_48_336 : List Pair := (Classify.Pack.Term.reps18_48.drop 336).zip [.a 0xb2a37a38599081782756f745060312341520152415240 0x80000000 12 [0x5020580000248b,0xf820440000267a],.a 0xb2a37a38599081682657f712060345341520152415240 0x40020000 6 [0x610140000248b,0x3080408140000367a],.s 0x388000900820043060012001400004609ca000200440404090a0002000210260116,.s 0x900000000000000090030000000000000040100010403000700100003001502001200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_48_0 : good 18 openCases18_48 set18_48_0 = true := by decide +kernel
  private theorem pass18_48_8 : good 18 openCases18_48 set18_48_8 = true := by decide +kernel
  private theorem pass18_48_16 : good 18 openCases18_48 set18_48_16 = true := by decide +kernel
  private theorem pass18_48_24 : good 18 openCases18_48 set18_48_24 = true := by decide +kernel
  private theorem pass18_48_32 : good 18 openCases18_48 set18_48_32 = true := by decide +kernel
  private theorem pass18_48_40 : good 18 openCases18_48 set18_48_40 = true := by decide +kernel
  private theorem pass18_48_48 : good 18 openCases18_48 set18_48_48 = true := by decide +kernel
  private theorem pass18_48_56 : good 18 openCases18_48 set18_48_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_48_64 : good 18 openCases18_48 set18_48_64 = true := by decide +kernel
  private theorem pass18_48_72 : good 18 openCases18_48 set18_48_72 = true := by decide +kernel
  private theorem pass18_48_80 : good 18 openCases18_48 set18_48_80 = true := by decide +kernel
  private theorem pass18_48_88 : good 18 openCases18_48 set18_48_88 = true := by decide +kernel
  private theorem pass18_48_96 : good 18 openCases18_48 set18_48_96 = true := by decide +kernel
  private theorem pass18_48_104 : good 18 openCases18_48 set18_48_104 = true := by decide +kernel
  private theorem pass18_48_112 : good 18 openCases18_48 set18_48_112 = true := by decide +kernel
  private theorem pass18_48_120 : good 18 openCases18_48 set18_48_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_48_128 : good 18 openCases18_48 set18_48_128 = true := by decide +kernel
  private theorem pass18_48_136 : good 18 openCases18_48 set18_48_136 = true := by decide +kernel
  private theorem pass18_48_144 : good 18 openCases18_48 set18_48_144 = true := by decide +kernel
  private theorem pass18_48_152 : good 18 openCases18_48 set18_48_152 = true := by decide +kernel
  private theorem pass18_48_160 : good 18 openCases18_48 set18_48_160 = true := by decide +kernel
  private theorem pass18_48_168 : good 18 openCases18_48 set18_48_168 = true := by decide +kernel
  private theorem pass18_48_176 : good 18 openCases18_48 set18_48_176 = true := by decide +kernel
  private theorem pass18_48_184 : good 18 openCases18_48 set18_48_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_48_192 : good 18 openCases18_48 set18_48_192 = true := by decide +kernel
  private theorem pass18_48_200 : good 18 openCases18_48 set18_48_200 = true := by decide +kernel
  private theorem pass18_48_208 : good 18 openCases18_48 set18_48_208 = true := by decide +kernel
  private theorem pass18_48_216 : good 18 openCases18_48 set18_48_216 = true := by decide +kernel
  private theorem pass18_48_224 : good 18 openCases18_48 set18_48_224 = true := by decide +kernel
  private theorem pass18_48_232 : good 18 openCases18_48 set18_48_232 = true := by decide +kernel
  private theorem pass18_48_240 : good 18 openCases18_48 set18_48_240 = true := by decide +kernel
  private theorem pass18_48_248 : good 18 openCases18_48 set18_48_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_48_256 : good 18 openCases18_48 set18_48_256 = true := by decide +kernel
  private theorem pass18_48_264 : good 18 openCases18_48 set18_48_264 = true := by decide +kernel
  private theorem pass18_48_272 : good 18 openCases18_48 set18_48_272 = true := by decide +kernel
  private theorem pass18_48_280 : good 18 openCases18_48 set18_48_280 = true := by decide +kernel
  private theorem pass18_48_288 : good 18 openCases18_48 set18_48_288 = true := by decide +kernel
  private theorem pass18_48_296 : good 18 openCases18_48 set18_48_296 = true := by decide +kernel
  private theorem pass18_48_304 : good 18 openCases18_48 set18_48_304 = true := by decide +kernel
  private theorem pass18_48_312 : good 18 openCases18_48 set18_48_312 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_48_320 : good 18 openCases18_48 set18_48_320 = true := by decide +kernel
  private theorem pass18_48_328 : good 18 openCases18_48 set18_48_328 = true := by decide +kernel
  private theorem pass18_48_336 : good 18 openCases18_48 set18_48_336 = true := by decide +kernel
end
def table18_48 := set18_48_0 ++ set18_48_8 ++ set18_48_16 ++ set18_48_24 ++ set18_48_32 ++ set18_48_40 ++ set18_48_48 ++ set18_48_56 ++ set18_48_64 ++ set18_48_72 ++ set18_48_80 ++ set18_48_88 ++ set18_48_96 ++ set18_48_104 ++ set18_48_112 ++ set18_48_120 ++ set18_48_128 ++ set18_48_136 ++ set18_48_144 ++ set18_48_152 ++ set18_48_160 ++ set18_48_168 ++ set18_48_176 ++ set18_48_184 ++ set18_48_192 ++ set18_48_200 ++ set18_48_208 ++ set18_48_216 ++ set18_48_224 ++ set18_48_232 ++ set18_48_240 ++ set18_48_248 ++ set18_48_256 ++ set18_48_264 ++ set18_48_272 ++ set18_48_280 ++ set18_48_288 ++ set18_48_296 ++ set18_48_304 ++ set18_48_312 ++ set18_48_320 ++ set18_48_328 ++ set18_48_336
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_48 : Eliminate 18 Classify.Pack.Term.reps18_48 openCases18_48 := by
  exact Audit.Short.finish table18_48 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_48_0 pass18_48_8) pass18_48_16) pass18_48_24) pass18_48_32) pass18_48_40) pass18_48_48) pass18_48_56) pass18_48_64) pass18_48_72) pass18_48_80) pass18_48_88) pass18_48_96) pass18_48_104) pass18_48_112) pass18_48_120) pass18_48_128) pass18_48_136) pass18_48_144) pass18_48_152) pass18_48_160) pass18_48_168) pass18_48_176) pass18_48_184) pass18_48_192) pass18_48_200) pass18_48_208) pass18_48_216) pass18_48_224) pass18_48_232) pass18_48_240) pass18_48_248) pass18_48_256) pass18_48_264) pass18_48_272) pass18_48_280) pass18_48_288) pass18_48_296) pass18_48_304) pass18_48_312) pass18_48_320) pass18_48_328) pass18_48_336) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_48 : List Nat := []
theorem final18_48 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_48 retained18_48 :=
  finish18 _ _ _ screened18_48 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_49 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(1,10),(1,11),(2,9),(3,9),(4,11),(5,11),(6,11),(9,10)],[9,10,11,0,1,7,8,2,3,4,5,6],1536628,24)
end Orchard.Orbit
namespace Orchard.Stage
def s18_49_0 : List Triple := Classify.Keys.row 6 0x2ab38b79b089169459
def s18_49_1 : List Triple := Classify.Keys.row 6 0x2ab38b79b069159489
def s18_49_2 : List Triple := Classify.Keys.row 6 0x2ab38b79b019489569
def s18_49_3 : List Triple := Classify.Keys.row 6 0x23b7ab89b069179459
def s18_49_4 : List Triple := Classify.Keys.row 6 0x23b7ab89b069159479
def s18_49_5 : List Triple := Classify.Keys.row 6 0x23b7ab89b019479569
def s18_49_6 : List Triple := Classify.Keys.row 3 0x2ab38b79b
def s18_49_7 : List Triple := Classify.Keys.row 3 0x23b7ab89b
def s18_49_8 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_49_0 : List (List Triple) := [s18_49_0,s18_49_1,s18_49_2]
private def maps18_49_0 : List Nat := [946151722395113213237054903943170,946151867466211566992829672849410,946151799464134213669697003716610,946151717861641389681937800757249,946151790397190566559704389255169,946151722395113213237054903943169,946151799464134213669697003716609,946151867466211566992829672849409,946151871999683390547705184124929,946151790397190566559704389255168,946151799464134213669697003716608,946151867466211566992829672849408]
def kids18_49_1 : List (List Triple) := [s18_49_3,s18_49_4,s18_49_5]
private def maps18_49_1 : List Nat := [946151722395113213237054903943170,946151867466211566992829672849410,946151799446425339358935771250690,946151717861641389681937800757249,946151790397190566559704389255169,946151790397190566559704389255168,946151722395113213237054903943169,946151799464134213669697003716609,946151799464134213669697003716608,946151867466211566992829672849409,946151871981974516236943951659009,946151867448502692682068440383488]
def kids18_49_2 : List (List Triple) := [s18_49_6,s18_49_7]
private def maps18_49_2 : List Nat := [946133302899024934487334588530689,946151717843932515371176568291329,946133302881316060176573356064768,946151871981974516236943951659008,946133302899024934487334588530688,946151717861641389681937800757248]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_49_0 : allSteps graph18_49.1 kids18_49_0 (starPaths graph18_49.1 s18_49_6 0xba8765432109 8) maps18_49_0 = true := by decide +kernel
  theorem branch18_49_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_49_0, Remainder graph18_49.1 B m keys) :
      Remainder graph18_49.1 s18_49_6 m keys :=
    reduce 0xba8765432109 8 maps18_49_0 pass18_49_0 h
  private theorem pass18_49_1 : allSteps graph18_49.1 kids18_49_1 (starPaths graph18_49.1 s18_49_7 0xba8765432109 8) maps18_49_1 = true := by decide +kernel
  theorem branch18_49_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_49_1, Remainder graph18_49.1 B m keys) :
      Remainder graph18_49.1 s18_49_7 m keys :=
    reduce 0xba8765432109 8 maps18_49_1 pass18_49_1 h
  private theorem pass18_49_2 : allSteps graph18_49.1 kids18_49_2 (starPaths graph18_49.1 s18_49_8 0xa9876543210b 6) maps18_49_2 = true := by decide +kernel
  theorem branch18_49_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_49_2, Remainder graph18_49.1 B m keys) :
      Remainder graph18_49.1 s18_49_8 m keys :=
    reduce 0xa9876543210b 6 maps18_49_2 pass18_49_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_49 : List Nat := [0x8ab79b68957a47845936734a26a25823b146135127056038024019,0x8ab79b58956747a46936a34827825a23b145137126068035024019,0x8ab79b56748947a36835a27826a24523b159146137069058034012,0x8ab79b67a48945736835a27825624a23b159146137069058034012,0x8ab79b67857a48935634a26a25824723b159146137069045038012,0x8ab79b67a57848935634a26825a24723b159146137069045038012,0x8ab79b57a56848946736a34527824a23b159137126069038025014,0x8ab79b67856a46945735834a27a24823b159137126089036025014,0x8ab79b67a56846945735a34827824a23b159137126089036025014,0x8ab79b57846a45937a36826725a24823b169147135089056034012,0x8ab79b57a46845937836a26725824a23b169147135089056034012,0x79b78a58956746945a3ab34828b26a237147136125068035024019,0x79b78a56948946a3ab35834728b26725a157136124068045023019,0x79b67858a48947a3ab35628b26a257234159146137069045038012,0x79b67858a48946a4573ab35628b27a234159137126069038025014,0x79b68a57848946745a3ab35628b27a234159137126069038025014,0x79b78a56748945a3ab36828b26a247235159146137069058034012,0x79b78a56a4894573ab36828b26724a235159146137069058034012,0x79b78a56748946a3ab36834528b25a247159137126069058023014,0x79b78a56a4894673ab36834528b25724a159137126069058023014,0x79b67856a48a4694573ab35828b27a234159137126089036025014,0x79b68a56747846945a3ab35828b27a234159137126089036025014,0x79b67a58a4684593ab37828b25724a236169147135089056034012,0x79b67a57848a4593ab36828b25a246237169147135089056034012,0x79b67857a48a4593ab35834628b26a247169137125089056023014,0x79b68a57a4784593ab35834628b26724a169137125089056023014,0x79b58957a48a46938b36a3472ab278256167135124068045023019,0x79b67a58948a46938b35a3472ab278256157136124068045023019,0x79b58956a48a46945738b37a2ab278236167134125068035024019,0x79b78a56948946a38b35a3472ab267258157136124068045023019,0x79b58a56948946a45738b37a2ab278236167134125068035024019,0x79b67a58a56948945738b34a2ab278236146137125068035024019,0x79b78a56748945a38b36a2ab268247235159146137069058034012,0x79b68a56748947a38b35a2ab278245236159146137069058034012,0x79b68a56748947a38b35a3462ab278245159137126069058023014,0x79b68a57a48946738b35634a2ab278245159137126069058023014,0x79b67a56848a46945738b35a2ab278234159137126089036025014,0x79b68a56747a46945838b35a2ab278234159137126089036025014,0x79b67858a46a45938b37a2ab257248236169147135089056034012,0x79b67857a48a45938b36a2ab258246237169147135089056034012,0x79b67a57848a45938b35a3462ab268247169137125089056023014,0x79b68a57847a45938b35a3462ab267248169137125089056023014,0x89b7ab57956a46945837834a28a26723b147136125068035024019,0x89b7ab57856947945a36a34828a26723b146137125068035024019,0x89b7ab57946845a37836a28a25624723b167149135069058034012,0x89b7ab57948a45637836a26825a24723b167149135069058034012,0x89b7ab57947846a36835a28a26724523b156149137069058034012,0x89b7ab57948a46736835a27826a24523b156149137069058034012,0x89b7ab67847945a38a35626a25724823b159146137069058034012,0x89b7ab56748a47936835a27826a24523b159146137069058034012,0x89b7ab58a56747946836a34527824a23b159137126069038025014,0x89b7ab67856a47945835734a28a24623b159136127069038025014,0x89b7ab67858a47945635734a26a24823b159136127069038025014,0x89b67957856a47a4593ab34828a27b236146137125068035024019,0x89b67a57856947945a3ab34828a27b236146137125068035024019,0x89b67a57856948a4793ab34627b25a238145137126068035024019,0x89b67a57947845a3ab36828a27b246235156149137069058034012,0x89b78a57946745a3ab36827b26a248235156149137069058034012,0x89b57956a47a4683ab37828a27b245236167149135069058034012,0x89b68a57947a4563ab37827b25a248236167149135069058034012,0x89b78a56747945a3ab36827b26a248235159146137069058034012,0x89b67857a48a4793ab35627b26a245238159146137069058034012,0x89b67857a48a4793ab35627b26a258234159146137069045038012,0x89b67857a47946a3ab35634828a27b245159137126069058023014,0x89b78a56747946a3ab36834527b25a248159137126069058023014,0x89b67856a47a4593ab35734828a27b246179136125069058023014,0x89b78a56a4674593ab35734827b26824a179136125069058023014,0x89b68a67957a47845937b34a2ab258236146135127056038024019,0x89b58a57947a46937b36a3482ab278256167135124068045023019,0x89b78a56947946a37b35a3482ab267258157136124068045023019,0x89b78a57946845a37b36a2ab256247238167149135069058034012,0x89b57956a47a46838a37b2ab278245236167149135069058034012,0x89b67a57848a47945637b35a2ab268234159136127069038025014,0x89b78a56747946a45837b35a2ab268234159136127069038025014,0x89b68a56747a45937b35a3482ab278246179136125069058023014,0x89b78a56746a45937b35a3482ab268247179136125069058023014]
theorem sub18_49 : reps18_49 ⊆ reps18_49 := fun _ h => h
private def u18_49_0x0 := Classify.Keys.row 7 0x2ab38b79b089169459012
private def u18_49_0x1 := Classify.Keys.row 7 0x2ab38b79b089169459013
private def u18_49_0x2 := Classify.Keys.row 7 0x2ab38b79b089169459014
private def u18_49_0x3 := Classify.Keys.row 7 0x2ab38b79b089169459015
private def u18_49_1x0 := Classify.Keys.row 7 0x2ab38b79b069159489028
private def u18_49_1x1 := Classify.Keys.row 7 0x2ab38b79b069159489058
private def u18_49_2x0 := Classify.Keys.row 7 0x2ab38b79b019489569028
private def u18_49_2x1 := Classify.Keys.row 7 0x2ab38b79b019489569058
private def u18_49_2x2 := Classify.Keys.row 7 0x2ab38b79b019489569068
private def u18_49_4x0 := Classify.Keys.row 7 0x23b7ab89b069159479012
private def u18_49_4x1 := Classify.Keys.row 7 0x23b7ab89b069159479013
private def u18_49_4x2 := Classify.Keys.row 7 0x23b7ab89b069159479014
private def u18_49_5x0 := Classify.Keys.row 7 0x23b7ab89b019479569024
private def u18_49_5x1 := Classify.Keys.row 7 0x23b7ab89b019479569025
private def u18_49_5x2 := Classify.Keys.row 7 0x23b7ab89b019479569026
private def u18_49_5x3 := Classify.Keys.row 7 0x23b7ab89b019479569028
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_49_0x0 : Remainder graph18_49.1 u18_49_0x0 18 reps18_49 :=
    close reps18_49 [x3,x2,x4,x12,x13,x14,x26,x21,x22,x23,x61,x41,x47,x52,x36,x43,x49] [946151871999683390547705184124966, 946151871999683390547705184124967, 946151867466211566992829672849447, 946151867466211566992829672849446] sub18_49 (by decide +kernel)
  private theorem end18_49_0x1 : Remainder graph18_49.1 u18_49_0x1 18 reps18_49 :=
    close reps18_49 [x3,x1,x4,x11,x13,x14,x36,x21,x30,x31,x61,x26,x41,x47,x54] [946151871981974516236943951659030, 946151871981974516236943951659031, 946151867448502692682068440383511, 946151867448502692682068440383510] sub18_49 (by decide +kernel)
  private theorem end18_49_0x2 : Remainder graph18_49.1 u18_49_0x2 18 reps18_49 :=
    close reps18_49 [x1,x2,x4,x11,x12,x14,x41,x43,x22,x30,x39,x61,x26,x47,x52,x36,x49,x54,x24,x32,x45] [946151871999683390547705184124969, 946151871999683390547705184124968, 946151871981974516236943951659033, 946151871981974516236943951659032, 946133302899024934487334588530763, 946133302899024934487334588530762, 946151799446425339358935771250709, 946151799446425339358935771250708, 946133302881316060176573356064834, 946133302881316060176573356064833, 946151799464134213669697003716645, 946151799464134213669697003716644] sub18_49 (by decide +kernel)
  private theorem end18_49_0x3 : Remainder graph18_49.1 u18_49_0x3 18 reps18_49 :=
    close reps18_49 [x1,x2,x3,x11,x12,x13,x47,x49,x23,x31,x45,x61,x26,x41,x52,x36,x43,x54,x24,x32,x39] [946151867466211566992829672849449, 946151867466211566992829672849448, 946151867448502692682068440383513, 946151867448502692682068440383512, 946133298365553110932459077255243, 946133298365553110932459077255242, 946151790379481692248943156789269, 946151790379481692248943156789268, 946133298347844236621697844789314, 946133298347844236621697844789313, 946151790397190566559704389255205, 946151790397190566559704389255204] sub18_49 (by decide +kernel)
  theorem end18_49_0 : Remainder graph18_49.1 s18_49_0 18 reps18_49 := by
    apply split_at [x0]
    have h : ends graph18_49.1 s18_49_0 [x0] = [u18_49_0x0,u18_49_0x1,u18_49_0x2,u18_49_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_49_0x0,List.forall_mem_cons.mpr ⟨end18_49_0x1,List.forall_mem_cons.mpr ⟨end18_49_0x2,List.forall_mem_cons.mpr ⟨end18_49_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_49_1x0 : Remainder graph18_49.1 u18_49_1x0 18 reps18_49 :=
    close reps18_49 [x0,x2,x3,x61,x47,x52,x11,x12,x13,x15,x21,x22,x23,x24,x36,x43,x49,x30,x31,x32,x38,x39] [946133153276745882865923075883064, 946151871981974516236943951659021, 946133230345766883298565175656509, 946133230345766883298565175656510, 946133230345766883298565175656508, 946133153276745882865923075883065, 946133230363475757609326408122440, 946151871981974516236943951659022, 946133230345766883298565175656511, 946151871981974516236943951659023, 946133230345766883298565175656512, 946133230363475757609326408122441] sub18_49 (by decide +kernel)
  private theorem end18_49_1x1 : Remainder graph18_49.1 u18_49_1x1 18 reps18_49 :=
    close reps18_49 [x61,x0,x1,x2,x26,x11,x12,x13,x49,x23,x31,x38,x45,x36,x43,x21,x22,x30,x32,x39] [946133153294454757176684308348999, 946151871999683390547705184124961, 946133153276745882865923075883066, 946133153276745882865923075883067, 946151871999683390547705184124962, 946151871999683390547705184124963, 946133153294454757176684308348998, 946151871999683390547705184124960, 946151871981974516236943951659024, 946151871981974516236943951659025, 946151871981974516236943951659026, 946151871981974516236943951659027] sub18_49 (by decide +kernel)
  theorem end18_49_1 : Remainder graph18_49.1 s18_49_1 18 reps18_49 := by
    apply split_at [x7]
    have h : ends graph18_49.1 s18_49_1 [x7] = [u18_49_1x0,u18_49_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_49_1x0,List.forall_mem_cons.mpr ⟨end18_49_1x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_49_2x0 : Remainder graph18_49.1 u18_49_2x0 18 reps18_49 :=
    close reps18_49 [x4,x2,x3,x61,x47,x52,x11,x12,x13,x14,x15,x21,x22,x23,x24,x36,x43] [946133230345766883298565175656503, 946133148760982933621567205163075, 946133302881316060176573356064822, 946133148743274059310805972697141, 946133230345766883298565175656502, 946133221278823236188572561195061, 946133302881316060176573356064823, 946133221296532110499333793660995] sub18_49 (by decide +kernel)
  private theorem end18_49_2x1 : Remainder graph18_49.1 u18_49_2x1 18 reps18_49 :=
    close reps18_49 [x61,x1,x2,x3,x26,x14,x11,x12,x13,x15,x49,x23,x31,x38,x36,x43,x21,x22,x30,x32,x39] [946151722395113213237054903943195, 946151722395113213237054903943194, 946151799464134213669697003716639, 946151799464134213669697003716638, 946133153294454757176684308348996, 946151722395113213237054903943196, 946151799446425339358935771250700, 946151799464134213669697003716637, 946151722377404338926293671477259, 946133302899024934487334588530757] sub18_49 (by decide +kernel)
  private theorem end18_49_2x2 : Remainder graph18_49.1 u18_49_2x2 18 reps18_49 :=
    close reps18_49 [x61,x1,x2,x3,x26,x15,x11,x12,x13,x14,x54,x24,x32,x39,x36,x43,x21,x22,x30,x31,x38] [946151867466211566992829672849435, 946151867466211566992829672849434, 946151871999683390547705184124959, 946151871999683390547705184124958, 946133298365553110932459077255236, 946151867466211566992829672849436, 946151871981974516236943951659020, 946151871999683390547705184124957, 946151867448502692682068440383499, 946133230363475757609326408122437] sub18_49 (by decide +kernel)
  theorem end18_49_2 : Remainder graph18_49.1 s18_49_2 18 reps18_49 := by
    apply split_at [x7]
    have h : ends graph18_49.1 s18_49_2 [x7] = [u18_49_2x0,u18_49_2x1,u18_49_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_49_2x0,List.forall_mem_cons.mpr ⟨end18_49_2x1,List.forall_mem_cons.mpr ⟨end18_49_2x2,(by simp)⟩⟩⟩
  theorem end18_49_3 : Remainder graph18_49.1 s18_49_3 18 reps18_49 :=
    close reps18_49 [x0,x1,x2,x3,x4,x11,x12,x13,x14,x25,x33,x40,x46,x28,x36,x43,x49,x24,x32,x39,x45] [946133298365553110932459077255178, 946133298365553110932459077255177, 946133302899024934487334588530697, 946133302899024934487334588530698, 946133298347844236621697844789257, 946133298347844236621697844789258, 946133302881316060176573356064777, 946133302881316060176573356064778, 946133230363475757609326408122375, 946133230363475757609326408122376, 946133230345766883298565175656456, 946133230345766883298565175656455, 946133221296532110499333793660935, 946133221296532110499333793660936, 946133221278823236188572561195016, 946133221278823236188572561195015] sub18_49 (by decide +kernel)
  private theorem end18_49_4x0 : Remainder graph18_49.1 u18_49_4x0 18 reps18_49 :=
    close reps18_49 [x16,x2,x3,x4,x12,x13,x25,x28,x22,x23,x24,x33,x46,x51,x36,x43,x49,x54,x31,x32,x38,x39,x45] [946151871999683390547705184124976, 946151871999683390547705184124977, 946151867466211566992829672849454, 946151867466211566992829672849455, 946133230363475757609326408122373, 946133230363475757609326408122372, 946151867466211566992829672849453, 946151867466211566992829672849452, 946133230363475757609326408122371, 946133230363475757609326408122370] sub18_49 (by decide +kernel)
  private theorem end18_49_4x1 : Remainder graph18_49.1 u18_49_4x1 18 reps18_49 :=
    close reps18_49 [x16,x1,x3,x4,x11,x13,x33,x36,x30,x31,x32,x25,x46,x51,x28,x43,x49,x54,x23,x24,x38,x39,x45] [946151871981974516236943951659056, 946151871981974516236943951659057, 946151867448502692682068440383534, 946151867448502692682068440383535, 946133230345766883298565175656453, 946133230345766883298565175656452, 946151867448502692682068440383533, 946151867448502692682068440383532, 946133230345766883298565175656451, 946133230345766883298565175656450] sub18_49 (by decide +kernel)
  private theorem end18_49_4x2 : Remainder graph18_49.1 u18_49_4x2 18 reps18_49 :=
    close reps18_49 [x1,x2,x16,x11,x12,x43,x22,x30,x38,x39,x25,x33,x46,x51,x28,x36,x49,x54] [946151871999683390547705184124979, 946151871999683390547705184124980, 946151871999683390547705184124978, 946133230363475757609326408122374, 946151871981974516236943951659058, 946133230345766883298565175656454, 946151871981974516236943951659059, 946151871981974516236943951659060] sub18_49 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_49_4 : Remainder graph18_49.1 s18_49_4 18 reps18_49 := by
    apply split_at [x0]
    have h : ends graph18_49.1 s18_49_4 [x0] = [u18_49_4x0,u18_49_4x1,u18_49_4x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_49_4x0,List.forall_mem_cons.mpr ⟨end18_49_4x1,List.forall_mem_cons.mpr ⟨end18_49_4x2,(by simp)⟩⟩⟩
  private theorem end18_49_5x0 : Remainder graph18_49.1 u18_49_5x0 18 reps18_49 :=
    close reps18_49 [x4,x2,x5,x11,x13,x16,x12,x14,x25,x28,x23,x24,x43,x30,x38,x39,x33,x46,x51,x36] [946151871999683390547705184124971, 946151867448502692682068440383530, 946151722377404338926293671477290, 946151799464134213669697003716651] sub18_49 (by decide +kernel)
  private theorem end18_49_5x1 : Remainder graph18_49.1 u18_49_5x1 18 reps18_49 :=
    close reps18_49 [x2,x3,x5,x11,x14,x16,x12,x13,x25,x28,x22,x24,x46,x49,x31,x38,x33,x51,x36,x43,x54] [946151867466211566992829672849450, 946151871981974516236943951659051, 946133153294454757176684308348929, 946133148743274059310805972697088] sub18_49 (by decide +kernel)
  private theorem end18_49_5x2 : Remainder graph18_49.1 u18_49_5x2 18 reps18_49 :=
    close reps18_49 [x2,x3,x4,x11,x15,x16,x12,x13,x25,x28,x22,x23,x51,x54,x32,x39,x33,x46,x36,x43,x49] [946151722395113213237054903943210, 946151799446425339358935771250731, 946133298365553110932459077255169, 946133221278823236188572561195008] sub18_49 (by decide +kernel)
  private theorem end18_49_5x3 : Remainder graph18_49.1 u18_49_5x3 18 reps18_49 :=
    close reps18_49 [x4,x2,x3,x11,x16,x12,x13,x14,x25,x28,x22,x23,x56,x61,x34,x41,x47,x36] [946133153276745882865923075883009, 946133148760982933621567205163008, 946133298347844236621697844789249, 946133221296532110499333793660928] sub18_49 (by decide +kernel)
  theorem end18_49_5 : Remainder graph18_49.1 s18_49_5 18 reps18_49 := by
    apply split_at [x1]
    have h : ends graph18_49.1 s18_49_5 [x1] = [u18_49_5x0,u18_49_5x1,u18_49_5x2,u18_49_5x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_49_5x0,List.forall_mem_cons.mpr ⟨end18_49_5x1,List.forall_mem_cons.mpr ⟨end18_49_5x2,List.forall_mem_cons.mpr ⟨end18_49_5x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_49_0 : Remainder graph18_49.1 s18_49_6 18 reps18_49 := by
    apply branch18_49_0
    unfold kids18_49_0
    exact List.forall_mem_cons.mpr ⟨end18_49_0,List.forall_mem_cons.mpr ⟨end18_49_1,List.forall_mem_cons.mpr ⟨end18_49_2,(by simp)⟩⟩⟩
  private theorem joined18_49_1 : Remainder graph18_49.1 s18_49_7 18 reps18_49 := by
    apply branch18_49_1
    unfold kids18_49_1
    exact List.forall_mem_cons.mpr ⟨end18_49_3,List.forall_mem_cons.mpr ⟨end18_49_4,List.forall_mem_cons.mpr ⟨end18_49_5,(by simp)⟩⟩⟩
  private theorem joined18_49_2 : Remainder graph18_49.1 s18_49_8 18 reps18_49 := by
    apply branch18_49_2
    unfold kids18_49_2
    exact List.forall_mem_cons.mpr ⟨joined18_49_0,List.forall_mem_cons.mpr ⟨joined18_49_1,(by simp)⟩⟩
end
theorem checked18_49 : Pack.Checked graph18_49.1 18 reps18_49 :=
  Orchard.Stage.finish joined18_49_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_49LL : passes 18 ((reps18_49.take 38).take 19) = true := by decide +kernel
  private theorem good18_49LR : passes 18 ((reps18_49.take 38).drop 19) = true := by decide +kernel
  private theorem good18_49L : passes 18 (reps18_49.take 38) = true := divide 19 good18_49LL good18_49LR
  private theorem good18_49RL : passes 18 ((reps18_49.drop 38).take 19) = true := by decide +kernel
  private theorem good18_49RR : passes 18 ((reps18_49.drop 38).drop 19) = true := by decide +kernel
  private theorem good18_49R : passes 18 (reps18_49.drop 38) = true := divide 19 good18_49RL good18_49RR
  private theorem good18_49 : passes 18 reps18_49 = true := divide 38 good18_49L good18_49R
end
theorem valid18_49 : ∀ k ∈ reps18_49, Packing (Keys.row 18 k) := sound good18_49
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_49 : List Nat := []
def set18_49_0 : List Pair := (Classify.Pack.Term.reps18_49.drop 0).zip [.s 0x30104000000070003000a000300000200014505170103031101150000,.s 0x1103000000000300010901001200000001005601150803010408010000,.s 0xa00000a0004022303a00109000301340030013200900104001005520002033801220b10,.s 0x6000900010100000a00080228000a000005000130080201000508010c031c,.s 0x20003000300060102020400040000014e002c01300022031205a80006000600e4030b,.s 0x5000501010002010c0002020000000000002402400c0c0006024005200016,.s 0x200030004001402140916000404650c2200200130020306a10228040306e00869041a,.s 0x800000108000c0006000000000a0200000401020002200003003901200720]
def set18_49_8 : List Pair := (Classify.Pack.Term.reps18_49.drop 8).zip [.s 0x80101010c000e0004022000050a000000042102010231020302790231071f,.s 0x30000000b00000021000800000024000006040002001a030205000020001e,.s 0x30002000000020003000e00060006000000000102014c00000102011c010e,.a 0xb283aa264571423240514836980695f61300193519350 0x80060000 13 [0x20e0486010280d10040602420006567,0xe8605c2000278a,0xc820540000279b],.s 0x600000200000400050004000500a4001000a800010300021100450105000500cd000a,.s 0x3000000060000030300030041000a030000e001440102014200e0000400220500070a,.s 0x210089080000080028004a00010001100005000001040300e01039100100c80231023a,.s 0xc000d01180008040a0000004200000002024004210504012004030c210279121b]
def set18_49_16 : List Pair := (Classify.Pack.Term.reps18_49.drop 16).zip [.s 0x30203000b000b0200000303010006002404e0005c0406051401f4000a05500038010a,.a 0xb283aa245690615805366147271345f52300123412340 0x40020000 3 [0xc10001489,0x140000178a,0x80000179b],.a 0xb283aa2546906158053661275f5340713240142314230 0x60000586 1 [0x242010101000003489,0x102008101c0000378a],.s 0x410003050020140012001100850024220000000011020300f002650400002010140014,.a 0xb283aa274890815835677134560312f34200142514250 0xc0080000 68 [0x1c3803c5026080430c09c1005460006469,0x1c080540000279b],.a 0xb283aa274590815835477135660312f34200142514250 0x80040000 4 [0xc10078600c20003469,0x482000168a,0x6020280000279b],.s 0x800080008000800000000000001040c000002040009020008000a006a0136030c,.a 0xb283aa2548908168365760524f5130714230123412340 0x2000012a 1 [0x3080c10002459]]
def set18_49_24 : List Pair := (Classify.Pack.Term.reps18_49.drop 24).zip [.a 0xb283aa2648908168356760534f5120713240142314230 0x20020568 2 [0x3040c00002459,0x20c080000257a,0x3040c0000279b],.s 0x90004030d00860014000900800075060001000611020206e90a450008027811140019,.s 0x20003001402000000060500110000020001780100004d0401051400150c00000c,.s 0x600010200020000040004000100b40020026901000303024c10030051021408d70022,.a 0xb2a38a374880627716456239450312f34100192419240 0x6000019b 8 [0x1450144000256a,0xcb0187014800ca02860005589,0xc400c3000279b],.s 0x600000200000403000004000100a4001000a800000300004004060005020500da000a,.s 0x800080008000901000000000100000000000100030045000a0003005d00120006,.s 0x30008000900090001000005020000000201580451000a000501030251010e0600]
def set18_49_32 : List Pair := (Classify.Pack.Term.reps18_49.drop 32).zip [.a 0xb2a38a3645906158052661475f5230713240123412340 0x2004012b 1 [0x820304080000378a],.s 0x90000300020302120a0a831222008601681446010001040146000a0a02017e021e,.s 0x30081000102040000120900800030120001a10010000300b440740208033050440020,.s 0x30000030002100012000100210001002005240008020200f502010600002100d40125,.s 0x30000000d00820008011006090082060005a21018042200b5000501010401013d002d,.s 0x80800001201000008000000020000000000490001010000200002007901050416,.a 0xb2a38a374690816824677142560523f51300123412340 0x80060000 2 [0x38801030002459,0x483000158a,0x38203c0000279b],.s 0x10008000a0023000002000000000400620002012405080000040a007a0032051f]
def set18_49_40 : List Pair := (Classify.Pack.Term.reps18_49.drop 40).zip [.a 0xb2a38a3548908168265760534f5120713240142314230 0x2002014a 1 [0xc203040800003459,0xc50310083000367a,0x8202040c0000379b],.s 0x900040305008e0014000904800070060000000211020206b108110008007141440111,.s 0x100000101010200020003010300000011010900540011005401110000,.s 0x100010005010000420200000100000042000300070041020401090606,.s 0xa000a000a00000600000c006605040000000404080102010205000422010f,.s 0x100020002010200020106000600020000001000020128000800180156040d,.s 0x10110002200090022060605000102000002000004001e0008001201120502,.s 0x1001200000409000a0100060601120000000200040014000803180502090b]
def set18_49_48 : List Pair := (Classify.Pack.Term.reps18_49.drop 48).zip [.s 0x201000000000002010000000a0008000000020102012200100008000c0111,.s 0xa0a00000100a203210203000201340014000200a00006010600340000001a01540913,.s 0x40004001400120006006604060002000002010700032004010511017d0104,.s 0x20008010800000400060000040412000004010101082000110009026d0a24,.s 0x2000401080002040000060002000a00000401010108200011050902780a26,.s 0x10100010000050001000000430200000000010042021b000e0053000d01030a0a,.s 0x14008203880028000c0004120604a300201882405004000311000a0900000501570000,.s 0x500000401000400050000006300000001020000020a03014c000304010050060c]
def set18_49_56 : List Pair := (Classify.Pack.Term.reps18_49.drop 56).zip [.s 0x300010102012200000003040000000048011601400004001e0008055201100210,.s 0x180001000311180000000000000500100201100444000400060008110201100410,.s 0x2000200120052000004000400000000680006000001000100000a005209340113,.s 0xa0008000a0142000002020000000608100150000004000104000a001000320010,.a 0xb273aa264590615713566148380524f52300123412340 0x20080000 2 [0xc4020c082000378a,0x2080c0000289b],.s 0x105000402030101000000420000030601020940000601520c300012005201360412,.s 0x80202098402a000200c0100000900000a005a40160000010004c40006090000fa0900,.a 0xb273aa284690615713868053461235f52400142314230 0xa0040000 46 [0x290c03c20002479,0x283010080701000357a,0xcc0000189b]]
def set18_49_64 : List Pair := (Classify.Pack.Term.reps18_49.drop 64).zip [.a 0xb273aa254690615713566128380524f53400142314230 0x80040000 2 [0x820120c050400810004479,0x4040301000278a,0x28203c0000289b],.a 0xb273aa2847906177358680534f5120613240142314230 0xc0040000 2 [0xa10044180ac20003459,0x1381000156a,0x540000189b],.s 0x60006000c0006000c0004004002b4001000b506100000060102110500020100c80115,.s 0x100010008000900010000050000000400000500520306000a014a000c02020a0a,.s 0x600030201009500050614068501b9060002a101590702005c40580314000544500614,.s 0x4200000003200103042200020510110018008000a800010254040e010502410a060612,.s 0x6000a000a00020000001000000520054c10160304040801060102050201600719,.s 0x2000200120052040000000000040400680006000001000100000a005211340113]
def set18_49_72 : List Pair := (Classify.Pack.Term.reps18_49.drop 72).zip [.s 0x90000000a0008007a00000003000004020050000201610008040000090300002a,.s 0x18000c001800181012000014000000000202110402052000000401000003300207,.s 0x60012000500880114060c0c8002a0060000a1005005010001003c0008080149420a13,.s 0x60006000c0306010c0004001502b1001001a004510001065102200508000801ca061f]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_49_0 : good 18 openCases18_49 set18_49_0 = true := by decide +kernel
  private theorem pass18_49_8 : good 18 openCases18_49 set18_49_8 = true := by decide +kernel
  private theorem pass18_49_16 : good 18 openCases18_49 set18_49_16 = true := by decide +kernel
  private theorem pass18_49_24 : good 18 openCases18_49 set18_49_24 = true := by decide +kernel
  private theorem pass18_49_32 : good 18 openCases18_49 set18_49_32 = true := by decide +kernel
  private theorem pass18_49_40 : good 18 openCases18_49 set18_49_40 = true := by decide +kernel
  private theorem pass18_49_48 : good 18 openCases18_49 set18_49_48 = true := by decide +kernel
  private theorem pass18_49_56 : good 18 openCases18_49 set18_49_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_49_64 : good 18 openCases18_49 set18_49_64 = true := by decide +kernel
  private theorem pass18_49_72 : good 18 openCases18_49 set18_49_72 = true := by decide +kernel
end
def table18_49 := set18_49_0 ++ set18_49_8 ++ set18_49_16 ++ set18_49_24 ++ set18_49_32 ++ set18_49_40 ++ set18_49_48 ++ set18_49_56 ++ set18_49_64 ++ set18_49_72
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_49 : Eliminate 18 Classify.Pack.Term.reps18_49 openCases18_49 := by
  exact Audit.Short.finish table18_49 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_49_0 pass18_49_8) pass18_49_16) pass18_49_24) pass18_49_32) pass18_49_40) pass18_49_48) pass18_49_56) pass18_49_64) pass18_49_72) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_49 : List Nat := []
theorem final18_49 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_49 retained18_49 :=
  finish18 _ _ _ screened18_49 (by decide +kernel) K
end Audit.Short
namespace Classify.Site
open Classify.Twelve Classify.Pack.Term
theorem index18_37 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 0) : Pack.Match xs 18 reps18_37 :=
  by_index hp hu he Orchard.Stage.checked18_37 (by decide +kernel)
theorem index18_38 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 1) : Pack.Match xs 18 reps18_38 :=
  by_index hp hu he Orchard.Stage.checked18_38 (by decide +kernel)
theorem index18_39 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 2) : Pack.Match xs 18 reps18_39 :=
  by_index hp hu he Orchard.Stage.checked18_39 (by decide +kernel)
theorem index18_40 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 3) : Pack.Match xs 18 reps18_40 :=
  by_index hp hu he Orchard.Stage.checked18_40 (by decide +kernel)
theorem index18_41 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 4) : Pack.Match xs 18 reps18_41 :=
  by_index hp hu he Orchard.Stage.checked18_41 (by decide +kernel)
theorem index18_42 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 5) : Pack.Match xs 18 reps18_42 :=
  by_index hp hu he Orchard.Stage.checked18_42 (by decide +kernel)
theorem index18_43 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 6) : Pack.Match xs 18 reps18_43 :=
  by_index hp hu he Orchard.Stage.checked18_43 (by decide +kernel)
theorem index18_44 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 7) : Pack.Match xs 18 reps18_44 :=
  by_index hp hu he Orchard.Stage.checked18_44 (by decide +kernel)
theorem index18_45 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 8) : Pack.Match xs 18 reps18_45 :=
  by_index hp hu he Orchard.Stage.checked18_45 (by decide +kernel)
theorem index18_46 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 9) : Pack.Match xs 18 reps18_46 :=
  by_index hp hu he Orchard.Stage.checked18_46 (by decide +kernel)
theorem index18_47 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 10) : Pack.Match xs 18 reps18_47 :=
  by_index hp hu he Orchard.Stage.checked18_47 (by decide +kernel)
theorem index18_48 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 11) : Pack.Match xs 18 reps18_48 :=
  by_index hp hu he Orchard.Stage.checked18_48 (by decide +kernel)
theorem index18_49 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 12) : Pack.Match xs 18 reps18_49 :=
  by_index hp hu he Orchard.Stage.checked18_49 (by decide +kernel)
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem group18_B4 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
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
      ∀ i j : V, i < j → ((0x39c060c0202000004c60983008080000170838810202000004ca0e01408080000131834050202000000f9028140808000013a01a050202000000f501814080800001390160502020000020c230e0180800000c098238060200000212248e01808000008188638060200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
    ∃ r ∈ ([0x67a59a56848a46945738937b2ab27823417913512608b036025014] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 18 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he⟩ := code
  have h : Survives p 18 [0x67a59a56848a46945738937b2ab27823417913512608b036025014] := by
    have range : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result np shape size (index18_37 hp hu he) valid18_37 (Audit.Short.final18_37 K) (by decide +kernel)
    · exact result np shape size (index18_38 hp hu he) valid18_38 (Audit.Short.final18_38 K) (by decide +kernel)
    · exact result np shape size (index18_39 hp hu he) valid18_39 (Audit.Short.final18_39 K) (by decide +kernel)
    · exact result np shape size (index18_40 hp hu he) valid18_40 (Audit.Short.final18_40 K) (by decide +kernel)
    · exact result np shape size (index18_41 hp hu he) valid18_41 (Audit.Short.final18_41 K) (by decide +kernel)
    · exact result np shape size (index18_42 hp hu he) valid18_42 (Audit.Short.final18_42 K) (by decide +kernel)
    · exact result np shape size (index18_43 hp hu he) valid18_43 (Audit.Short.final18_43 K) (by decide +kernel)
    · exact result np shape size (index18_44 hp hu he) valid18_44 (Audit.Short.final18_44 K) (by decide +kernel)
    · exact result np shape size (index18_45 hp hu he) valid18_45 (Audit.Short.final18_45 K) (by decide +kernel)
    · exact result np shape size (index18_46 hp hu he) valid18_46 (Audit.Short.final18_46 K) (by decide +kernel)
    · exact result np shape size (index18_47 hp hu he) valid18_47 (Audit.Short.final18_47 K) (by decide +kernel)
    · exact result np shape size (index18_48 hp hu he) valid18_48 (Audit.Short.final18_48 K) (by decide +kernel)
    · exact result np shape size (index18_49 hp hu he) valid18_49 (Audit.Short.final18_49 K) (by decide +kernel)
  exact h
end Classify.Site

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H2_R1.H4 :=
  Classify.Site.group18_B4 ℝ
