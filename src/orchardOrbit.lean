-- SPDX-License-Identifier: MIT
import classify
namespace Orchard.Orbit
open Classify.Twelve

abbrev G := List Edge
abbrev Certificate := G × List V × Nat × Nat

def connected (g : G) (x y : V) : Bool :=
  g.contains (x,y) || g.contains (y,x)

def nbr (g : G) (x : V) := vs.filter (connected g x)

def add (L : List V) (h : V → Nat) : Nat := (L.map h).sum

def c0 (g : G) (x : V) := (nbr g x).length
def c1 (g : G) (x : V) := add (nbr g x) (c0 g)
def c2 (g : G) (x : V) := add (nbr g x) (c1 g)
def triangles (g : G) (x : V) :=
  add (nbr g x) fun y => ((nbr g x).filter (connected g y)).length

def colour (g : G) (x : V) : Nat :=
  c0 g x + 13*c1 g x + 17*c2 g x + 31*triangles g x

def fingerprint (g : G) := add vs fun x => colour g x * colour g x

def choices (g : G) (fixed : List V) (x : V) :=
  vs.filter fun y =>
    (y == x || !fixed.contains y) && (colour g x == colour g y) &&
    fixed.all (fun u => connected g x u == connected g y u)

def cap (g : G) : List V → List V → Nat
  | _, [] => 1
  | fixed,x::xs => (choices g fixed x).length * cap g (x::fixed) xs

def valid (e : Nat) (t : Certificate) : Bool :=
  let (g,order,key,b) := t
  (g.length == e) && (decide g.Nodup) && (g.all pairs.contains) &&
  (vs.all fun x => decide (degree x g % 2 = 1)) &&
  (vs.all order.contains) && (fingerprint g == key) && (cap g [] order == b)

def check (e target : Nat) (C : List Certificate) : Bool :=
  C.all (valid e) && (decide (C.map (fun t => t.2.2.1)).Nodup) &&
  ((C.map fun t => 479001600 / t.2.2.2).sum == target)

theorem filter_mono {X : Type} (L : List X) (p q : X → Bool) :
    ((L.filter p).filter q).length ≤ (L.filter q).length := by
  rw [List.filter_filter]
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] <;> omega

theorem bucket {X Y : Type} [DecidableEq Y] (U : List X) (W : List Y)
    (f : X → Y) (b : Nat)
    (toW : ∀ x ∈ U, f x ∈ W)
    (each : ∀ y ∈ W, (U.filter fun x => decide (f x = y)).length ≤ b) :
    U.length ≤ W.length * b := by
  induction W generalizing U with
  | nil =>
    cases U with
    | nil => exact Nat.zero_le _
    | cons x U => exact (List.not_mem_nil (toW x List.mem_cons_self)).elim
  | cons y W ih =>
    let p := fun x => decide (f x = y)
    have split := (List.filter_append_perm p U).length_eq
    rw [List.length_append] at split
    have head : (U.filter p).length ≤ b := each y List.mem_cons_self
    have tail : (U.filter fun x => !p x).length ≤ W.length*b := by
      apply ih
      · intro x hx
        obtain ⟨hm,hn⟩ := List.mem_filter.mp hx
        have ne : f x ≠ y := by simpa [p] using hn
        exact (List.mem_cons.mp (toW x hm)).resolve_left ne
      · intro z hz
        exact Nat.le_trans (filter_mono _ _ _) (each z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons, Nat.succ_mul]
    omega

structure Iso (g h : G) (p : V → V) : Prop where
  inj : Function.Injective p
  onto : Function.Surjective p
  adj : ∀ x y, connected g x y = connected h (p x) (p y)

variable {g h : G} {p : V → V}

theorem vs_fixed : vs.Nodup := List.nodup_finRange _
theorem vs_mem (v : V) : v ∈ vs := List.mem_finRange _

theorem add_perm {s t : List V} (q : s.Perm t) (f : V → Nat) :
    add s f = add t f := by
  induction q with
  | nil => rfl
  | cons x q ih =>
    unfold add at *
    simp [ih]
  | swap x y r =>
    unfold add
    simp only [List.map_cons,List.sum_cons]
    omega
  | trans _ _ ih ik => exact ih.trans ik

theorem map_universe (hp : Iso g h p) : (vs.map p).Perm vs := by
  have hn : (vs.map p).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun e w => e (hp.inj w)) vs_fixed
  apply (List.perm_ext_iff_of_nodup hn vs_fixed).mpr
  intro x
  obtain ⟨y,rfl⟩ := hp.onto x
  exact ⟨fun _ => vs_mem _, fun _ => List.mem_map.mpr ⟨_,vs_mem _,rfl⟩⟩

theorem map_nbr (hp : Iso g h p) (x : V) : ((nbr g x).map p).Perm (nbr h (p x)) := by
  have t := (map_universe hp).filter (connected h (p x))
  rw [List.filter_map] at t
  simpa only [nbr,Function.comp_def,← hp.adj] using t

theorem add_eq {s t : List V} {u v : V → Nat}
    (h1 : (s.map p).Perm t) (h2 : ∀ i, u i = v (p i)) : add s u = add t v := by
  rw [← add_perm h1]
  unfold add
  rw [List.map_map]
  exact congrArg List.sum (List.map_inj_left.mpr fun x _ => h2 x)

theorem colours (hp : Iso g h p) (x : V) : colour g x = colour h (p x) := by
  have h0 (i : V) : c0 g i = c0 h (p i) := by
    simpa only [List.length_map,c0] using (map_nbr hp i).length_eq
  have h1 (i : V) : c1 g i = c1 h (p i) := add_eq (map_nbr hp i) h0
  have h2 (i : V) : c2 g i = c2 h (p i) := add_eq (map_nbr hp i) h1
  have h3 : triangles g x = triangles h (p x) := by
    apply add_eq (map_nbr hp x)
    intro y
    have hh := ((map_nbr hp x).filter (connected h (p y))).length_eq
    rw [List.filter_map,List.length_map] at hh
    simpa only [Function.comp_def,← hp.adj] using hh
  unfold colour
  rw [h0,h1,h2,h3]

theorem fingerprint_eq (hp : Iso g h p) : fingerprint g = fingerprint h :=
  add_eq (map_universe hp) fun x => by rw [colours hp]

theorem cap_pos (g : G) (F L : List V) : 0 < cap g F L := by
  induction L generalizing F with
  | nil => exact Nat.zero_lt_one
  | cons x L ih =>
    rw [cap]
    apply Nat.mul_pos _ (ih _)
    have h : x ∈ choices g F x := by simp [choices,vs_mem]
    exact List.length_pos_of_mem h

theorem fibre_bound (U : List (V → V)) (fixed order : List V)
    (nd : U.Nodup) (all : ∀ f ∈ U, Iso g h f)
    (agree : ∀ i ∈ fixed, ∀ f ∈ U, ∀ q ∈ U, f i = q i)
    (covers : ∀ x, x ∈ order ∨ x ∈ fixed) :
    U.length ≤ cap g fixed order := by
  induction order generalizing U fixed with
  | nil =>
    cases U with
    | nil => exact Nat.zero_le _
    | cons f U =>
      cases U with
      | nil => exact Nat.le_refl 1
      | cons q U =>
        have h : f = q := by
          funext x
          exact agree x ((covers x).resolve_left List.not_mem_nil)
            _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl h))).elim
  | cons v L ih =>
    by_cases he : U = []
    · rw [he]; exact Nat.zero_le _
    obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ he
    have H := all f hf
    rw [cap, ← List.length_map (f := f)]
    apply bucket U _ (fun q => q v)
    · intro q hq
      have Q := all q hq
      obtain ⟨w,hw⟩ := H.onto (q v)
      refine List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨vs_mem _,?_⟩,hw⟩
      have col : colour g v = colour g w := by rw [colours Q, colours H, hw]
      have cond : w = v ∨ w ∉ fixed := by
        by_cases hfix : w ∈ fixed
        · have e := agree w hfix f hf q hq
          exact Or.inl (Q.inj (e.symm.trans hw))
        · exact Or.inr hfix
      have rel : ∀ i ∈ fixed, connected g v i = connected g w i := by
        intro i hi
        rw [Q.adj, H.adj, hw, agree i hi f hf q hq]
      simpa only [Bool.and_eq_true_iff,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
        ← Bool.not_eq_true, List.contains_iff_mem,List.all_eq_true] using
        (show ((w=v ∨ w∉fixed) ∧ colour g v=colour g w) ∧
          (∀ i ∈ fixed, connected g v i = connected g w i) from ⟨⟨cond,col⟩,rel⟩)
    · intro y _
      apply ih
      · exact nd.filter _
      · intro q hm; exact all q (List.mem_filter.mp hm).1
      · intro i hi q hq r hr
        obtain ⟨aq,eq⟩ := List.mem_filter.mp hq
        obtain ⟨ar,er⟩ := List.mem_filter.mp hr
        rcases List.mem_cons.mp hi with rfl|hk
        · exact (of_decide_eq_true eq).trans (of_decide_eq_true er).symm
        · exact agree i hk q aq r ar
      · intro x
        have := covers x
        simp only [List.mem_cons] at *
        grind

#print axioms fibre_bound
end Orchard.Orbit

