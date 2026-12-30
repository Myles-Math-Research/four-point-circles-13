-- SPDX-License-Identifier: MIT
import Std

/-!
A certificate theorem for the independent enumeration in classify_verify.py.
A block is a triangle, its footprint the three pairs, S the still uncovered
pairs of the complement of the leave. The theorem is generic in the types.
It requires the external verification of each orbit union and its size.
-/
namespace Classify

variable {B E : Type} [DecidableEq B] [DecidableEq E]
variable (U : List B) (f : B → List E)

def Exact (S : List E) (n : Nat) (xs : List B) : Prop :=
  xs ⊆ U ∧ xs.length = n ∧ (xs.flatMap f).Perm S

def options (e : E) (tail : List E) : List B :=
  U.filter fun b => (f b).contains e && (f b).all (e :: tail).contains

def rest (S : List E) (b : B) : List E :=
  S.filter fun e => ! (f b).contains e

def countWays : Nat → List E → Nat
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _+1, [] => 0
  | n+1, e :: tail =>
      ((options U f e tail).map fun b => countWays n (rest f (e :: tail) b)).sum

/-- The fixed target. A list of distinct exact covers of the counted size
accounts for every exact cover, regardless of its order of blocks. -/
def Claim : Prop :=
  ∀ (S : List E) (n : Nat) (rows : List (List B)),
    S.Nodup → (∀ b, b ∈ U → f b ≠ []) →
    (∀ xs, xs ∈ rows → Exact U f S n xs) →
    rows.Pairwise (fun x y => ¬ x.Perm y) →
    countWays U f n S ≤ rows.length →
    ∀ zs, Exact U f S n zs → ∃ xs, xs ∈ rows ∧ zs.Perm xs

def walk : Nat → List E → List (List B)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _+1, [] => []
  | n+1, e :: tail =>
      (options U f e tail).flatMap fun b =>
        (walk n (rest f (e :: tail) b)).map (b :: ·)

omit [DecidableEq B] in
theorem walk_length (n : Nat) (S : List E) :
    (walk U f n S).length = countWays U f n S := by
  induction n generalizing S with
  | zero => cases S <;> rfl
  | succ n ih =>
    cases S with
    | nil => rfl
    | cons e t =>
      rw [walk, countWays, List.length_flatMap]
      simp only [List.length_map, ih]

omit [DecidableEq B] in
theorem peel {S : List E} {b : B} {R : List E}
    (hs : S.Nodup) (hp : (f b ++ R).Perm S) :
    R.Perm (rest f S b) := by
  let p := fun e => ! (f b).contains e
  have hd := (List.nodup_append.mp (hp.nodup_iff.mpr hs)).2.2
  have hb : (f b).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [p, he]
  have hr : R.filter p = R := by
    apply List.filter_eq_self.mpr
    intro e he
    have hn : e ∉ f b := fun h => hd e h e he rfl
    simp [p, hn]
  have hk := hp.filter p
  rw [List.filter_append, hb, hr, List.nil_append] at hk
  exact hk

theorem walk_complete (nonempty : ∀ b, b ∈ U → f b ≠ [])
    (n : Nat) (S : List E) (hs : S.Nodup) (xs : List B)
    (valid : Exact U f S n xs) :
    ∃ ys, ys ∈ walk U f n S ∧ xs.Perm ys := by
  induction n generalizing S xs with
  | zero =>
    obtain ⟨_, h, p⟩ := valid
    have hz := List.eq_nil_of_length_eq_zero h
    subst xs
    have : S = [] := List.eq_nil_of_length_eq_zero p.length_eq.symm
    subst S
    exact ⟨[], List.mem_cons_self, List.Perm.refl _⟩
  | succ n ih =>
    obtain ⟨hu, hx, hp⟩ := valid
    cases S with
    | nil =>
      obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil xs (by intro h; simp [h] at hx)
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil (f b) (nonempty b (hu hb))
      exact False.elim (List.not_mem_nil (hp.subset (List.mem_flatMap.mpr ⟨b,hb,he⟩)))
    | cons e t =>
      obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp (hp.symm.subset List.mem_cons_self)
      have perm := List.perm_cons_erase hb
      have split := (perm.flatMap_right f).symm.trans hp
      rw [List.flatMap_cons] at split
      have option : b ∈ options U f e t := by
        apply List.mem_filter.mpr
        refine ⟨hu hb, Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr he, ?_⟩⟩
        exact List.all_eq_true.mpr fun a ha =>
          List.contains_iff_mem.mpr (split.subset (List.mem_append_left _ ha))
      have sub : Exact U f (rest f (e :: t) b) n (xs.erase b) := by
        refine ⟨fun _ hz => hu (List.mem_of_mem_erase hz), ?_, peel f hs split⟩
        rw [List.length_erase_of_mem hb, hx]
        rfl
      obtain ⟨ys,hy,hperm⟩ := ih _ (hs.filter _) _ sub
      refine ⟨b :: ys, ?_, perm.trans (List.Perm.cons b hperm)⟩
      rw [walk]
      exact List.mem_flatMap.mpr ⟨b,option,List.mem_map.mpr ⟨ys,hy,rfl⟩⟩

theorem distinct_fit (A C : List (List B))
    (d : A.Pairwise fun x y => ¬ x.Perm y)
    (h : ∀ x, x ∈ A → ∃ y, y ∈ C ∧ x.Perm y) :
    A.length ≤ C.length := by
  induction A generalizing C with
  | nil => exact Nat.zero_le _
  | cons a A ih =>
    obtain ⟨y, hy, p⟩ := h a List.mem_cons_self
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp d
    have hh : A.length ≤ (C.erase y).length := by
      apply ih _ h2
      intro x hx
      obtain ⟨z,hz,q⟩ := h x (List.mem_cons_of_mem a hx)
      have ne : z ≠ y := by
        intro eq
        subst z
        exact h1 x hx (p.trans q.symm)
      exact ⟨z, (List.mem_erase_of_ne ne).mpr hz, q⟩
    have hl := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at hh
    rw [List.length_cons]
    omega

theorem complete : Claim U f := by
  intro S n rows hs hn hr hd hc zs hz
  apply Classical.byContradiction
  intro miss
  have h : (zs :: rows).Pairwise (fun x y => ¬ x.Perm y) :=
    List.pairwise_cons.mpr ⟨fun x hx p => miss ⟨x,hx,p⟩,hd⟩
  have hh := distinct_fit (zs :: rows) (walk U f n S) h (by
    intro x hx
    apply walk_complete U f hn n S hs
    rcases List.mem_cons.mp hx with rfl | mem
    · exact hz
    · exact hr x mem)
  rw [walk_length, List.length_cons] at hh
  omega

#print axioms complete

end Classify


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

def LeaveClaim : Prop :=
  ∀ xs : List Triple, Packing xs →
    (leave xs).length + 3*xs.length = 66 ∧
    (∀ v, degree v (leave xs) % 2 = 1) ∧
    xs.length ≤ 20 ∧
    (18 ≤ xs.length → (leave xs).length = 6 ∨
      (leave xs).length = 9 ∨ (leave xs).length = 12) ∧
    Exact blocks sides (complement (leave xs)) xs.length xs

theorem mem_pairs (i j : V) : (i,j) ∈ pairs ↔ i < j := by
  simp [pairs, vs, List.mem_finRange]

theorem mem_blocks (i j k : V) : (i,j,k) ∈ blocks ↔ i < j ∧ j < k := by
  simp [blocks, vs, List.mem_finRange]
  constructor
  · rintro ⟨a,b,hab,c,hbc,rfl,rfl,rfl⟩
    exact ⟨hab,hbc⟩
  · rintro ⟨h1,h2⟩
    exact ⟨i,j,h1,k,h2,rfl,rfl,rfl⟩

set_option maxRecDepth 4096 in
theorem pairs_nodup : pairs.Nodup := by decide +kernel

theorem pairs_length : pairs.length = 66 := by decide +kernel

set_option maxRecDepth 4096 in
theorem pairs_degree : ∀ v : V, degree v pairs = 11 := by decide +kernel

theorem used_subset {xs : List Triple} (h : xs ⊆ blocks) : used xs ⊆ pairs := by
  intro e he
  obtain ⟨⟨i,j,k⟩, ht, ha⟩ := List.mem_flatMap.mp he
  obtain ⟨h1,h2⟩ := (mem_blocks i j k).mp (h ht)
  simp [sides] at ha
  rcases ha with rfl | rfl | rfl
  · exact (mem_pairs _ _).mpr h1
  · exact (mem_pairs _ _).mpr (Fin.lt_trans h1 h2)
  · exact (mem_pairs _ _).mpr h2

theorem used_length (xs : List Triple) : (used xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (sides x ++ used xs).length = 3*(xs.length+1)
    rw [List.length_append, ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rfl

theorem degree_append (v : V) (G H : List Edge) :
    degree v (G++H) = degree v G + degree v H := by
  simp [degree, List.filter_append]

theorem even_sides (v : V) {b : Triple} (hb : b ∈ blocks) :
    degree v (sides b) % 2 = 0 := by
  obtain ⟨i,j,k⟩ := b
  obtain ⟨h1,h2⟩ := (mem_blocks i j k).mp hb
  have hij := Fin.ne_of_lt h1
  have hjk := Fin.ne_of_lt h2
  have hik := Fin.ne_of_lt (Fin.lt_trans h1 h2)
  by_cases hi : i = v
  · subst v
    simp [sides,degree,touches,hij.symm,hik.symm]
  by_cases hj : j = v
  · subst v
    simp [sides,degree,touches,hij,hjk.symm]
  by_cases hk : k = v
  · subst v
    simp [sides,degree,touches,hik,hjk]
  simp [sides,degree,touches,hi,hj,hk]

theorem even_used (v : V) {xs : List Triple} (h : xs ⊆ blocks) :
    degree v (used xs) % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change degree v (sides b ++ used xs) % 2 = 0
    rw [degree_append]
    have ha := even_sides v (h List.mem_cons_self)
    have hr := ih (fun _ ht => h (List.mem_cons_of_mem _ ht))
    omega

theorem split {xs : List Triple} (h : Packing xs) :
    (used xs ++ leave xs).Perm pairs := by
  have hp := List.filter_append_perm (used xs).contains pairs
  have hq : (used xs).Perm (pairs.filter (used xs).contains) := by
    apply (List.perm_ext_iff_of_nodup h.2 (pairs_nodup.filter _)).mpr
    intro e
    simp only [List.mem_filter, List.contains_iff_mem]
    exact ⟨fun he => ⟨used_subset h.1 he, he⟩,And.right⟩
  exact (hq.append_right _).trans hp

theorem leave_odd {xs : List Triple} (h : Packing xs) (v : V) :
    degree v (leave xs) % 2 = 1 := by
  have hp : degree v (used xs ++ leave xs) = 11 :=
    ((split h).filter (touches v)).length_eq.trans (pairs_degree v)
  rw [degree_append] at hp
  have hu := even_used v h.1
  omega

theorem exact_for_leave {xs : List Triple} (h : Packing xs) :
    Exact blocks sides (complement (leave xs)) xs.length xs := by
  refine ⟨h.1,rfl,?_⟩
  apply (List.perm_ext_iff_of_nodup h.2 (pairs_nodup.filter _)).mpr
  intro e
  change e ∈ used xs ↔ _
  by_cases he : e ∈ pairs
  · simp [leave,he]
  · have hu : e ∉ used xs := fun hx => he (used_subset h.1 hx)
    simp [he,hu]



def weight (vs' : List V) (G : List Edge) :=
  (vs'.map fun v => degree v G).sum

theorem weight_lb (L : List V) (G : List Edge) (h : ∀ v, degree v G % 2 = 1) :
    L.length ≤ weight L G := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons v L ih =>
    change L.length+1 ≤ degree v G + weight L G
    have := h v
    omega

theorem weight_add (L : List V) (G H : List Edge) :
    weight L (G ++ H) = weight L G + weight L H := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    change degree v (G ++ H) + weight L (G ++ H) =
      (degree v G + weight L G) + (degree v H + weight L H)
    rw [degree_append,ih]
    omega

set_option maxRecDepth 4096 in
theorem weight_single : ∀ a b : V, a < b → weight vs [(a,b)] = 2 := by decide +kernel

theorem weight_eq {G : List Edge} (h : G ⊆ pairs) : weight vs G = 2*G.length := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    have he := (mem_pairs _ _).mp (h List.mem_cons_self)
    change weight vs ([(a,b)] ++ G) = 2*(G.length+1)
    rw [weight_add,weight_single a b he,ih (fun _ hm => h (List.mem_cons_of_mem _ hm))]
    omega

theorem leave_claim : LeaveClaim := by
  intro xs h
  have hc := (split h).length_eq
  rw [List.length_append,used_length,pairs_length] at hc
  have hb := weight_lb vs (leave xs) (leave_odd h)
  have hsub : leave xs ⊆ pairs := fun _ he => (List.mem_filter.mp he).1
  rw [weight_eq hsub] at hb
  have hv : vs.length = 12 := by decide +kernel
  rw [hv] at hb
  refine ⟨?_, leave_odd h, ?_,?_,exact_for_leave h⟩ <;> omega

theorem triangular_certificate (S : List Edge) (n : Nat) (rows : List (List Triple))
    (hs : S.Nodup)
    (hr : ∀ xs, xs ∈ rows → Exact blocks sides S n xs)
    (hd : rows.Pairwise fun x y => ¬ x.Perm y)
    (hc : countWays blocks sides n S ≤ rows.length) :
    ∀ zs, Exact blocks sides S n zs → ∃ xs, xs ∈ rows ∧ zs.Perm xs :=
  complete blocks sides S n rows hs (fun _ _ => by simp [sides]) hr hd hc

#print axioms leave_claim
#print axioms triangular_certificate

end Classify.Twelve

namespace Classify.Twelve

/-- The sole 12-edge odd leave absent from the representative tables,
up to vertex permutations. The star center is placed first for the pivot. -/
def void18 : List Edge :=
  [(0,7), (0,8), (0,9), (0,10), (0,11), (1,2), (1,3), (1,4), (2,3),
   (2,4), (3,4), (5,6)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem void_count : countWays blocks sides 18 (complement void18) = 0 := by
  decide +kernel

theorem void_impossible (xs : List Triple) :
    ¬ Exact blocks sides (complement void18) 18 xs := by
  intro h
  have c := triangular_certificate (complement void18) 18 []
    (pairs_nodup.filter _) (by simp) (by simp) (by simp [void_count]) xs h
  simp at c

#print axioms void_impossible

end Classify.Twelve
