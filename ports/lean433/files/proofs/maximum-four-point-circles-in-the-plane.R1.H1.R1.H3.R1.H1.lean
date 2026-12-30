import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H3_R1
-- SPDX-License-Identifier: MIT

/-!
Every listed triple covers three pairs. No pair is covered twice, so the
uncovered graph has 12 edges and odd degree at every vertex. Sign cancellation
counts its labelled possibilities. For each unlabelled candidate we check a
vertex invariant and a stabilizer bound. The resulting disjoint sets of
labellings exhaust the count. Bit j*(j-1)/2+i records the pair i<j.
-/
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
  simp [blocks, vs, List.mem_finRange]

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

end Classify.Twelve

-- SPDX-License-Identifier: MIT

/-!
Counting all labeled odd-degree leaves on twelve vertices. The target is
specified by selecting subsets of the 66 ordered pairs of distinct vertices,
then testing the twelve degrees directly. We evaluate it by sign cancellation,
without listing those subsets.
-/
namespace Classify.Parity
open Classify.Twelve

variable {A B : Type}

def choose : Nat → List A → List (List A)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,a :: L => choose (k+1) L ++ (choose k L).map (a :: ·)

def oddOn (L : List V) (G : List Edge) :=
  L.all fun v => decide (degree v G % 2 = 1)

def oddGraphs (k : Nat) := (choose k pairs).filter (oddOn vs)

def Claim : Prop :=
  (oddGraphs 6).length = 10395 ∧
  (oddGraphs 9).length = 16098720 ∧
  (oddGraphs 12).length = 2389603920

def total (L : List A) (f : A → Int) : Int := (L.map f).sum

theorem congr_total {L : List A} {f g : A → Int} (h : ∀ a, a ∈ L → f a = g a) :
    total L f = total L g := by
  unfold total
  rw [List.map_inj_left.mpr h]

theorem total_cons (a : A) (L : List A) (f : A → Int) :
    total (a :: L) f = f a + total L f := rfl

theorem total_append (K L : List A) (f : A → Int) :
    total (K ++ L) f = total K f + total L f := by
  induction K with
  | nil => simp [total]
  | cons a K ih =>
    rw [List.cons_append, total_cons, ih, total_cons, Int.add_assoc]

theorem total_map (L : List A) (g : A → B) (f : B → Int) :
    total (L.map g) f = total L (fun x => f (g x)) := by
  simp [total,Function.comp_def]

theorem total_flat (L : List A) (g : A → List B) (f : B → Int) :
    total (L.flatMap g) f = total L (fun x => total (g x) f) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons,total_append,ih,total_cons]

theorem total_filter (L : List A) (p : A → Bool) (f : A → Int) :
    total (L.filter p) f = total L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filter_cons, total_cons]
    split <;> simp only [total_cons, ih, Int.zero_add]

theorem total_const (L : List A) (q : Int) :
    total L (fun _ => q) = q * L.length := by
  induction L with
  | nil => simp [total]
  | cons a L ih => rw [total_cons, ih, List.length_cons]; grind

theorem total_scale (L : List A) (q : Int) (f : A → Int) :
    total L (fun x => q * f x) = q * total L f := by
  induction L with
  | nil => simp [total]
  | cons a L ih => rw [total_cons, ih, total_cons, Int.mul_add]

theorem total_add (L : List A) (f g : A → Int) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [total_cons, ih, total_cons, total_cons]; grind

theorem total_swap (L : List A) (M : List B) (f : A → B → Int) :
    total L (fun a => total M (f a)) =
    total M (fun b => total L (fun a => f a b)) := by
  induction L with
  | nil =>
    change 0 = total M (fun _ => 0)
    rw [total_const,Int.zero_mul]
  | cons a L ih =>
    simp only [total_cons, ih, total_add]

/- Weighted k-subset sum for signs s. -/
def coeff (s : A → Int) : Nat → List A → Int
  | 0,_ => 1
  | _+1,[] => 0
  | k+1,a :: L => coeff s (k+1) L + s a * coeff s k L

theorem coeff_one (s : A → Int) (L : List A) : coeff s 1 L = total L s := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [coeff, ih, coeff, total_cons]; grind

def K : Nat → Int → Int → Int
  | 0, _, _ => 1
  | 1, _, x => x
  | k+2, n, x => (x * K (k+1) n x - (n - k) * K k n x) / (k+2 : Int)

theorem coeff_step (s : A → Int) (sq : ∀ a, s a * s a = 1) (k : Nat) (L : List A) :
    (k+2 : Int) * coeff s (k+2) L =
      total L s * coeff s (k+1) L - (L.length - (k:Int)) * coeff s k L := by
  induction L generalizing k with
  | nil => cases k <;> simp [coeff,total]
  | cons a L ih =>
    have h := ih k
    have hh := sq a
    rw [total_cons, List.length_cons, coeff, coeff]
    cases k with
    | zero =>
      rw [coeff,coeff]
      rw [coeff_one] at h ⊢
      rw [coeff] at h
      clear ih sq
      grind
    | succ k =>
      have p := ih k
      rw [coeff]
      clear ih sq
      grind

theorem coeff_eval (s : A → Int) (sq : ∀ a, s a * s a = 1) (L : List A) (k : Nat) :
    coeff s k L = K k L.length (total L s) := by
  match k with
  | 0 => rw [K,coeff]
  | 1 => rw [K, coeff_one]
  | k+2 =>
    have h := coeff_step s sq k L
    rw [coeff_eval s sq L k, coeff_eval s sq L (k+1)] at h
    rw [K, ← h, Int.mul_ediv_cancel_left _ (by omega)]

/- Sum over sign choices, taking negative signs on the selected vertices. -/
def subsets : List A → List (List A)
  | [] => [[]]
  | x :: L => subsets L ++ (subsets L).map (x :: ·)

def tilt (v : V) (G : List Edge) : Int := if degree v G % 2 = 1 then 1 else -1

def signed : List V → List Edge → Int
  | [], _ => 1
  | v :: S, G => tilt v G * signed S G

def phase : List V → Edge → Int
  | [], _ => 1
  | v :: S, e => (if touches v e then -1 else 1) * phase S e

theorem tilt_cons (v : V) (e : Edge) (G : List Edge) :
    tilt v (e :: G) = (if touches v e then -1 else 1) * tilt v G := by
  simp only [tilt,degree,List.filter_cons]
  split
  · rw [List.length_cons]
    by_cases h : (G.filter (touches v)).length % 2 = 1
    · have z : ¬ ((G.filter (touches v)).length + 1) % 2 = 1 := by omega
      simp [h,z]
    · have z : ((G.filter (touches v)).length + 1) % 2 = 1 := by omega
      simp [h,z]
  · rw [Int.one_mul]
    rfl

theorem signed_cons (S : List V) (e : Edge) (G : List Edge) :
    signed S (e :: G) = phase S e * signed S G := by
  induction S with
  | nil => rfl
  | cons v S ih =>
    rw [signed, signed, phase, tilt_cons, ih]
    grind

theorem signed_nil (S : List V) : signed S [] = (-1 : Int)^S.length := by
  induction S with
  | nil => rfl
  | cons v S ih =>
    have h : tilt v [] = -1 := by simp [tilt,degree]
    rw [signed,h,ih,List.length_cons,Int.pow_succ,Int.mul_comm]

theorem phase_sq (S : List V) (e : Edge) : phase S e * phase S e = 1 := by
  induction S with
  | nil => rfl
  | cons v S ih => rw [phase]; split <;> grind

theorem sign_cancellation (L : List V) (G : List Edge) :
    total (subsets L) (fun S => signed S G) =
      if oddOn L G then (2 : Int)^L.length else 0 := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [subsets, total_append, total_map]
    simp only [signed,total_scale]
    rw [ih,List.length_cons,Int.pow_succ]
    have hd : oddOn (v::L) G = (decide (degree v G % 2 = 1) && oddOn L G) := rfl
    rw [hd]
    unfold tilt
    by_cases h : degree v G % 2 = 1 <;> cases hh : oddOn L G <;>
      simp [h] <;> grind

theorem signed_total (S : List V) (L : List Edge) (k : Nat) :
    total (choose k L) (signed S) = coeff (phase S) k L * signed S [] := by
  induction L generalizing k with
  | nil => cases k <;> simp [choose,coeff,total]
  | cons e L ih =>
    cases k with
    | zero => simp [choose,coeff,total]
    | succ k =>
      rw [choose,total_append,total_map]
      simp only [signed_cons,total_scale]
      rw [ih,ih,coeff]
      grind

theorem both_sums (V' : List V) (L : List (List Edge)) :
    total (subsets V') (fun S => total L (signed S)) =
      2^V'.length * (L.filter (oddOn V')).length := by
  rw [total_swap (subsets V') L signed]
  simp only [sign_cancellation]
  rw [← total_filter L (oddOn V') (fun _ => (2:Int)^V'.length), total_const]

def vertexSign (S : List V) (v : V) : Int := if v ∈ S then -1 else 1

theorem sign_cons (x v : V) {S : List V} (h : x ∉ S) :
    vertexSign (x :: S) v = (if v=x then -1 else 1)*vertexSign S v := by
  by_cases e : v=x
  · subst v
    simp [vertexSign,h]
  · simp [vertexSign,e]

theorem phase_product (i j : V) (h : i ≠ j) {S : List V} (hd : S.Nodup) :
    phase S (i,j) = vertexSign S i * vertexSign S j := by
  induction S with
  | nil => simp [vertexSign,phase]
  | cons v S ih =>
    obtain ⟨hv,hn⟩ := List.nodup_cons.mp hd
    rw [phase,ih hn,sign_cons _ i hv,sign_cons _ j hv]
    by_cases a : i=v
    · subst v
      simp [touches,h.symm,Int.neg_mul]
    · by_cases b : j=v
      · subst v
        simp [touches,a,Int.mul_neg]
      · simp [touches,a,b]

theorem vs_length : vs.length = 12 := by decide +kernel
theorem vs_distinct : vs.Nodup := List.nodup_finRange _
theorem vs_mem (x : V) : x ∈ vs := List.mem_finRange _

theorem delta (L : List V) (hd : L.Nodup) (x : V) :
    total L (fun y => if x=y then 1 else 0) = if x ∈ L then 1 else 0 := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hd
    rw [total_cons,ih hn]
    by_cases e : x=a
    · subst x
      simp [ha]
    · simp [e]

theorem sign_total {S : List V} (hd : S.Nodup) :
    total vs (vertexSign S) = 12 - 2*S.length := by
  have h : (vs.filter S.contains).Perm S := by
    apply (List.perm_ext_iff_of_nodup (vs_distinct.filter _) hd).mpr
    intro x
    simp [vs_mem]
  have h0 : total vs (vertexSign S) =
      total vs (fun _ => 1) + total vs (fun x => if S.contains x then -2 else 0) := by
    rw [← total_add]
    apply congr_total
    intro x _
    by_cases e : x ∈ S <;> simp [vertexSign,e]
  rw [h0, ← total_filter vs S.contains (fun _ => -2), total_const,total_const,h.length_eq,vs_length]
  omega

def above (s : V → Int) (i j : V) : Int := if i<j then s i * s j else 0

theorem upper_sum (s : V → Int) :
    total pairs (fun e => s e.1 * s e.2) =
      total vs (fun i => total vs (above s i)) := by
  unfold pairs
  rw [total_flat]
  apply congr_total
  intro i _
  rw [total_map, total_filter]
  simp
  rfl

theorem square_split (s : V → Int) (hs : ∀ i, s i * s i = 1) :
    total vs s * total vs s =
      2*total pairs (fun e => s e.1 * s e.2) + 12 := by
  have point : ∀ i j, s i * s j = above s i j + above s j i + if i=j then 1 else 0 := by
    intro i j
    unfold above
    cases (show i < j ∨ i = j ∨ j < i by
      rw [Fin.lt_def,Fin.lt_def,Fin.ext_iff]
      exact Nat.lt_trichotomy _ _) with
    | inl h => simp [h,Fin.not_lt.mpr (Fin.le_of_lt h), Fin.ne_of_lt h]
    | inr h =>
      rcases h with rfl | h
      · simp [hs]
      · simp [h,Fin.not_lt.mpr (Fin.le_of_lt h),(Fin.ne_of_lt h).symm, Int.mul_comm]
  have whole : total vs s * total vs s =
      total vs (fun i => total vs (fun j => s i * s j)) := by
    simp only [total_scale]
    rw [← total_scale vs (total vs s) s]
    apply congr_total
    intro i _
    exact Int.mul_comm _ _
  rw [whole,upper_sum]
  simp only [point, total_add,delta vs vs_distinct,vs_mem,ite_true]
  rw [total_swap vs vs (above s),total_const,vs_length]
  omega

theorem phase_total {S : List V} (hd : S.Nodup) :
    total pairs (phase S) = 66 - 2*S.length*(12 - (S.length : Int)) := by
  have h : total pairs (phase S) =
      total pairs (fun e => vertexSign S e.1 * vertexSign S e.2) := by
    apply congr_total
    rintro ⟨i,j⟩ he
    exact phase_product i j (Fin.ne_of_lt ((mem_pairs _ _).mp he)) hd
  have k := square_split (vertexSign S) (by intro i; unfold vertexSign; split <;> decide)
  rw [← h,sign_total hd] at k
  grind

theorem sub_nodup {L : List V} (h : L.Nodup) {S : List V} (m : S ∈ subsets L) :
    S.Nodup := by
  have aux : ∀ M : List V, ∀ T, T ∈ subsets M → T.Sublist M := by
    intro M
    induction M with
    | nil =>
      intro T ht
      simp [subsets] at ht
      subst T
      exact List.Sublist.refl _
    | cons a M ih =>
      intro T ht
      rw [subsets] at ht
      rcases List.mem_append.mp ht with h1 | h2
      · exact (ih _ h1).cons _
      · obtain ⟨R,hr,rfl⟩ := List.mem_map.mp h2
        exact (ih _ hr).cons_cons _
  exact h.sublist (aux L S m)

/-- Pascal recursion over the choice of signs, grouped by the number
of negative vertices. -/
def bySize (f : Nat → Int) : Nat → Nat → Int
  | 0,i => f i
  | n+1,i => bySize f n i + bySize f n (i+1)

theorem size_total (f : Nat → Int) (L : List V) (i : Nat) :
    total (subsets L) (fun S => f (i+S.length)) = bySize f L.length i := by
  induction L generalizing i with
  | nil => simp [subsets,bySize,total]
  | cons a L ih =>
    rw [subsets,total_append,total_map,ih,List.length_cons,bySize]
    congr 1
    rw [← ih]
    apply congr_total
    intro S _
    rw [List.length_cons]
    congr 1
    omega

def rhs (k : Nat) : Int :=
  bySize (fun i => K k 66 (66 - 2*i*(12 - (i:Int))) * (-1 : Int)^i) 12 0

theorem parity_formula (k : Nat) :
    rhs k = 4096 * (oddGraphs k).length := by
  have h := both_sums vs (choose k pairs)
  rw [vs_length] at h
  unfold oddGraphs
  rw [← (show (2:Int)^12 = 4096 by decide), ← h]
  unfold rhs
  rw [← vs_length, ← size_total]
  apply congr_total
  intro S hm
  rw [signed_total,coeff_eval _ (phase_sq S),pairs_length,phase_total (sub_nodup vs_distinct hm),
      signed_nil,Nat.zero_add]
  rfl

set_option maxRecDepth 5000 in
theorem rhs12 : rhs 12 = 9787817656320 := by decide +kernel

theorem count12 : (oddGraphs 12).length = 2389603920 := by
  have h := parity_formula 12
  rw [rhs12] at h
  omega

end Classify.Parity

namespace Classify.Parity
open Classify.Twelve

theorem choose_mem {A : Type} (k : Nat) (L G : List A) :
    G ∈ choose k L ↔ G.Sublist L ∧ G.length = k := by
  induction L generalizing G k with
  | nil => cases k <;> cases G <;> simp [choose]
  | cons a L ih =>
    cases k with
    | zero => cases G <;> simp [choose]
    | succ k =>
      rw [choose,List.mem_append,List.mem_map,List.sublist_cons_iff]
      constructor
      · rintro (h | ⟨R,hr,rfl⟩)
        · exact ⟨Or.inl ((ih _ _).mp h).1, ((ih _ _).mp h).2⟩
        · obtain ⟨hs,hl⟩ := (ih _ _).mp hr
          exact ⟨Or.inr ⟨R,rfl,hs⟩,congrArg Nat.succ hl⟩
      · rintro ⟨h,hl⟩
        rcases h with hs | ⟨R,rfl,hs⟩
        · exact Or.inl ((ih _ _).mpr ⟨hs,hl⟩)
        · exact Or.inr ⟨R,(ih _ _).mpr ⟨hs,Nat.succ.inj hl⟩,rfl⟩

theorem choose_nodup {A : Type} {L : List A} (h : L.Nodup) (k : Nat) :
    (choose k L).Nodup := by
  induction L generalizing k with
  | nil => cases k <;> simp [choose]
  | cons a L ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp h
    cases k with
    | zero => simp [choose]
    | succ k =>
      rw [choose,List.nodup_append]
      refine ⟨ih hd _,?_,?_⟩
      · exact List.Pairwise.map _ (fun _ _ h eq => h (List.cons.inj eq).2) (ih hd k)
      · intro G hg H hh eq
        subst G
        obtain ⟨R,_,rfl⟩ := List.mem_map.mp hh
        exact ha (((choose_mem _ _ _).mp hg).1.subset List.mem_cons_self)

theorem odd_nodup (k : Nat) : (oddGraphs k).Nodup :=
  (choose_nodup pairs_nodup k).filter _

theorem odd_mem (k : Nat) (G : List Edge) :
    G ∈ oddGraphs k ↔ G.Sublist pairs ∧ G.length=k ∧ ∀ v, degree v G % 2 = 1 := by
  simp [oddGraphs,choose_mem,oddOn,List.all_eq_true,vs_mem,and_assoc]

theorem packing_mem {xs : List Triple} (h : Packing xs) :
    leave xs ∈ oddGraphs (66-3*xs.length) := by
  rw [odd_mem]
  have hc := (split h).length_eq
  rw [List.length_append,used_length,pairs_length] at hc
  exact ⟨List.filter_sublist, by omega, leave_odd h⟩


end Classify.Parity

-- SPDX-License-Identifier: MIT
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

end Orchard.Orbit


-- SPDX-License-Identifier: MIT

namespace Orchard.Orbit
open Classify.Twelve

def words : Nat → List V → List (List V)
  | 0, _ => [[]]
  | n+1, L => L.flatMap (fun x => (words n (L.erase x)).map (x :: ·))

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

theorem sum_same {A : Type} (L : List A) (f : A → Nat) (k : Nat)
    (h : ∀ x ∈ L, f x = k) : (L.map f).sum = L.length * k := by
  induction L with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons,List.sum_cons,h x List.mem_cons_self,
      ih (fun _ a => h _ (List.mem_cons_of_mem _ a)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem words_count (n : Nat) (L : List V) (len : L.length = n) :
    (words n L).length = fac n := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [words,List.length_flatMap,fac,← len]
    apply sum_same
    intro x hx
    rw [List.length_map]
    exact ih _ (by rw [List.length_erase_of_mem hx,len]; rfl)

theorem words_perm (n : Nat) (L : List V) (len : L.length = n)
    (u : List V) (hu : u ∈ words n L) : u.Perm L := by
  induction n generalizing u L with
  | zero =>
    have := List.eq_nil_of_length_eq_zero len
    simp [words] at hu
    rw [hu,this]
  | succ n ih =>
    rw [words] at hu
    obtain ⟨x,hx,hn⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    exact (List.Perm.cons x (ih _ (by rw [List.length_erase_of_mem hx,len]; rfl) _ hv)).trans
      (List.perm_cons_erase hx).symm

theorem words_nd (n : Nat) (L : List V) (nd : L.Nodup) : (words n L).Nodup := by
  induction n generalizing L with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne h => ne (List.cons.inj h).2) (ih _ (nd.erase x))
    · apply List.Pairwise.imp _ nd
      intro x y h u hu v hv he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact h (List.cons.inj he).1

def atVertex (L : List V) (x : V) := if h : x.val < L.length then L[x.val] else x

def relabels := (words 12 vs).map atVertex

theorem vs_len : vs.length = 12 := by decide +kernel

theorem relabel_len : relabels.length = 479001600 := by
  rw [relabels,List.length_map,words_count 12 vs vs_len]
  decide +kernel

theorem relabel_nd : relabels.Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (words_nd 12 vs vs_fixed)
  intro u v hu hv he eq
  have lu := (words_perm _ _ vs_len u hu).length_eq.trans vs_len
  have lv := (words_perm _ _ vs_len v hv).length_eq.trans vs_len
  apply he
  apply List.ext_getElem (lu.trans lv.symm)
  intro i hi hj
  have e := congrFun eq (⟨i,by omega⟩ : V)
  simpa [atVertex,hi,hj] using e

theorem relabel_onto (p : V → V) (hp : p ∈ relabels) :
    Function.Injective p ∧ Function.Surjective p := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have perm := words_perm _ _ vs_len u hu
  have nd := perm.nodup_iff.mpr vs_fixed
  have len := perm.length_eq.trans vs_len
  constructor
  · intro i j e
    have x : i.val < u.length := by rw [len]; exact i.isLt
    have y : j.val < u.length := by rw [len]; exact j.isLt
    simp only [atVertex, x,y,dite_true] at e
    exact Fin.ext ((List.getElem_inj nd).mp e)
  · intro y
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (perm.symm.subset (vs_mem y))
    exact ⟨⟨i,by omega⟩,by simpa [atVertex,hi] using e⟩

def Good (e : Nat) (g : G) : Prop :=
  g.length = e ∧ g.Nodup ∧ g ⊆ pairs ∧ ∀ u, degree u g % 2 = 1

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

theorem degree_map (g : G) (p : V → V) (hp : Function.Injective p) (u : V) :
    degree (p u) (g.map (edgeMap p)) = degree u g := by
  have H : (touches (p u)) ∘ (edgeMap p) = touches u := by
    funext e
    unfold Function.comp touches edgeMap
    split <;> simp [hp.eq_iff,or_comm]
  unfold degree
  rw [List.filter_map,H,List.length_map]

theorem good_map {e : Nat} {g : G} (hg : Good e g) (p : V → V)
    (hin : Function.Injective p) (hon : Function.Surjective p) :
    Good e (g.map (edgeMap p)) := by
  obtain ⟨len,nd,sub,odd⟩ := hg
  refine ⟨(List.length_map _).trans len,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨a,b⟩ ⟨c,d⟩ ha hc ne eq
    have hab := (mem_pairs _ _).mp (sub ha)
    have hcd := (mem_pairs _ _).mp (sub hc)
    unfold edgeMap at eq
    simp only at eq
    split at eq <;> split at eq <;> simp only [Prod.mk.injEq,hin.eq_iff] at eq <;> grind
  · intro x hx
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp hx
    have hab := (mem_pairs _ _).mp (sub hm)
    have ne : p a ≠ p b := fun e => Fin.ne_of_lt hab (hin e)
    unfold edgeMap
    simp only
    split <;> rw [mem_pairs] <;> grind
  · intro x
    obtain ⟨y,rfl⟩ := hon x
    rw [degree_map _ _ hin]
    exact odd y

theorem canon_perm {e : Nat} {g : G} (hg : Good e g) : (canon g).Perm g := by
  apply (List.perm_ext_iff_of_nodup (pairs_nodup.filter _) hg.2.1).mpr
  intro x
  simp only [List.mem_filter, List.contains_iff_mem]
  exact ⟨And.right,fun h => ⟨hg.2.2.1 h,h⟩⟩

theorem canon_conn {e : Nat} {g : G} (hg : Good e g) (x y : V) :
    connected (canon g) x y = connected g x y := by
  rw [Bool.eq_iff_iff]
  simp only [connected,Bool.or_eq_true,List.contains_iff_mem,
    (canon_perm hg).mem_iff]

def labelled (g : G) (p : V → V) := canon (g.map (edgeMap p))

theorem labelled_valid {e : Nat} {g : G} (hg : Good e g)
    (p : V → V) (hp : p ∈ relabels) :
    (labelled g p).Sublist pairs ∧ Good e (labelled g p) ∧ Iso g (labelled g p) p := by
  obtain ⟨hin,hon⟩ := relabel_onto p hp
  have good := good_map hg p hin hon
  have h := canon_perm good
  refine ⟨List.filter_sublist,
    ⟨h.length_eq.trans good.1, h.nodup_iff.mpr good.2.1, ?_, ?_⟩,hin,hon,?_⟩
  · exact fun _ x => good.2.2.1 (h.subset x)
  · intro x
    unfold degree labelled
    rw [(h.filter _).length_eq]
    exact good.2.2.2 x
  · intro x y
    unfold labelled
    rw [canon_conn good]
    exact connected_map _ _ hin _ _

end Orchard.Orbit


-- SPDX-License-Identifier: MIT
namespace Orchard.Orbit
open Classify.Twelve

def code (t : Certificate) := t.2.2.1
def weight (t : Certificate) := 479001600 / t.2.2.2

theorem valid_parts {e : Nat} {t : Certificate} (h : valid e t = true) :
    Good e t.1 ∧ (∀ i, i ∈ t.2.1) ∧ fingerprint t.1 = code t ∧
      cap t.1 [] t.2.1 = t.2.2.2 := by
  obtain ⟨g,L,k,b⟩ := t
  simp only [valid,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a,c⟩,d⟩,f⟩,m⟩,n⟩,q⟩ := h
  exact ⟨⟨a,c,fun _ i => d _ i,fun _ => f _ (vs_mem _)⟩,fun _ => m _ (vs_mem _),n,q⟩

def member (t : Certificate) (g : G) := fingerprint g == code t

theorem member_true {e : Nat} {t : Certificate} (ht : valid e t = true) {p : V → V}
    (hp : p ∈ relabels) : member t (labelled t.1 p) = true := by
  obtain ⟨good,_,key,_⟩ := valid_parts ht
  have h := (labelled_valid good p hp).2.2
  exact beq_iff_eq.mpr ((fingerprint_eq h).symm.trans key)

theorem one_mass {e : Nat} {t : Certificate} {D : List G} (ht : valid e t = true)
    (incl : ∀ p ∈ relabels, labelled t.1 p ∈ D) :
    weight t ≤ (D.filter (member t)).length := by
  obtain ⟨good,cover,_,bd⟩ := valid_parts ht
  have h : relabels.length ≤ (D.filter (member t)).length * cap t.1 [] t.2.1 := by
    apply bucket _ _ (labelled t.1)
    · intro p hp
      exact List.mem_filter.mpr ⟨incl p hp,member_true ht hp⟩
    · intro g _
      apply fibre_bound (h := g)
      · exact relabel_nd.filter _
      · intro p hp
        obtain ⟨hm,hg⟩ := List.mem_filter.mp hp
        rw [← of_decide_eq_true hg]
        exact (labelled_valid good p hm).2.2
      · exact fun _ hn => (List.not_mem_nil hn).elim
      · exact fun i => Or.inl (cover i)
  rw [relabel_len] at h
  have q : 479001600 / cap t.1 [] t.2.1 ≤ _ := Nat.div_le_div_right h
  rw [Nat.mul_div_cancel _ (cap_pos _ _ _),bd] at q
  exact q

theorem mass {e : Nat} {C : List Certificate} {D : List G}
    (hv : ∀ t ∈ C, valid e t = true) (hk : (C.map code).Nodup)
    (incl : ∀ t ∈ C, ∀ p ∈ relabels, labelled t.1 p ∈ D) :
    (C.map weight).sum ≤ D.length := by
  induction C generalizing D with
  | nil => exact Nat.zero_le _
  | cons t C ih =>
    rw [List.map_cons,List.sum_cons]
    rw [List.map_cons,List.nodup_cons] at hk
    have b := (List.filter_append_perm (member t) D).length_eq
    rw [List.length_append] at b
    rw [← b]
    apply Nat.add_le_add
    · exact one_mass (hv t List.mem_cons_self) (incl t List.mem_cons_self)
    · apply ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) hk.2
      intro u hu p hp
      have m := member_true (hv u (List.mem_cons_of_mem _ hu)) hp
      refine List.mem_filter.mpr ⟨incl u (List.mem_cons_of_mem _ hu) p hp,?_⟩
      have ne : code u ≠ code t := fun eq => hk.1 (List.mem_map.mpr ⟨u,hu,eq⟩)
      simp [member,beq_iff_eq.mp m,ne]

theorem coverage {e : Nat} {C : List Certificate} {D : List G}
    (hc : check e D.length C = true)
    (all : ∀ g, g.Sublist pairs → Good e g → g ∈ D) :
    ∀ h ∈ D, ∃ t ∈ C, ∃ p : V → V, Iso t.1 h p := by
  intro h hh
  simp only [check,Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨hv,hk⟩,size⟩ := hc
  apply Classical.byContradiction
  intro miss
  have bound : (C.map weight).sum ≤ (D.erase h).length := by
    apply mass hv hk
    intro t ht p hp
    obtain ⟨sorted,good,H⟩ := labelled_valid (valid_parts (hv t ht)).1 p hp
    have ne : labelled t.1 p ≠ h := by
      intro eq
      exact miss ⟨t,ht,p,eq ▸ H⟩
    exact List.mem_erase_of_ne ne |>.mpr (all _ sorted good)
  change (C.map weight).sum = D.length at size
  rw [size,List.length_erase_of_mem hh] at bound
  have := List.length_pos_of_mem hh
  omega

end Orchard.Orbit


-- SPDX-License-Identifier: MIT
-- Generated by orchard_leaves.py --emit. Each graph gets a separate kernel proof.
namespace Orchard.Orbit
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem okCons {e : Nat} {t : Certificate} {ts : List Certificate}
    (a : valid e t = true) (b : ts.all (valid e) = true) :
    (t :: ts).all (valid e) = true := by
  simp only [List.all_cons,a,b,Bool.and_self]

open Classify.Twelve
def digit (word i : Nat) : V := Fin.ofNat 12 ((word >>> (4*i)) % 16)

def item (edges ord key b : Nat) : Certificate :=
  ([(digit edges 0,digit edges 1),(digit edges 2,digit edges 3),(digit edges 4,digit edges 5),(digit edges 6,digit edges 7),(digit edges 8,digit edges 9),(digit edges 10,digit edges 11),(digit edges 12,digit edges 13),(digit edges 14,digit edges 15),(digit edges 16,digit edges 17),(digit edges 18,digit edges 19),(digit edges 20,digit edges 21),(digit edges 22,digit edges 23)],
   [digit ord 0,digit ord 1,digit ord 2,digit ord 3,digit ord 4,digit ord 5,digit ord 6,digit ord 7,digit ord 8,digit ord 9,digit ord 10,digit ord 11],key,b)

def graph18_0 := item 0xb99483b2a272b1a161a09050 0x837621ba4950 1312684 8
def graph18_1 := item 0xb9b5a5948372b1a161a09050 0x8372a96410b5 1870108 16
def graph18_2 := item 0xb9b6a6948372b1a161a09050 0x837261ba9540 2127500 32
def graph18_3 := item 0xb9b5a5b4a494837261a09050 0x837261ba9540 2471052 576
def graph18_4 := item 0xb9a8b5a49382b19171a08060 0xb953714a2860 1339836 72
def graph18_5 := item 0xb9b8a5949382b1a171a08060 0x43a5287610b9 1074108 4
def graph18_6 := item 0xa9b8a5949382b1a171b08060 0x438620b5a971 1260988 4
def graph18_7 := item 0xa9b8a594b3a3938271b08060 0xa9542860b371 1677468 16
def graph18_8 := item 0xa9b8b686a5a4939271b08060 0xb8605432a971 2535372 384
def graph18_9 := item 0xb9a8a59483b2928271b0a060 0x71b863205a49 1517340 4
def graph18_10 := item 0xb9a895948382b1a171b0a060 0x5432ba987610 1121020 16
def graph18_11 := item 0xb9a895b4a494838271b0a060 0x3271ba986540 1578940 4
def graph18_12 := item 0xb9a8b6a69594838271b0a060 0x5432ba987160 1918156 32
def graph18_13 := item 0xb9a895b4a49483b2a2827160 0x7160ba429853 2054540 32
def graph18_14 := item 0xb9a8b5a595b4a49483827160 0x7160b95432a8 2210724 64
def graph18_15 := item 0xb5a493b2a282b19171a09060 0xb54a87321960 1031820 12
def graph18_16 := item 0xa59493b2a282b1a171b09060 0x438721b5a609 1084580 4
def graph18_17 := item 0xa594b3a39382b1a171b09060 0xa5497610b382 1320844 8
def graph18_18 := item 0xb6a6a5949382b1a171b09060 0x4382ba765190 1601068 8
def graph18_19 := item 0xb7a7a5949382b1a171b09060 0x438271ba9650 1840684 8
def graph18_20 := item 0xbab9b5a49382b1a171b09060 0xa741396082b5 2697108 16
def graph18_21 := item 0xbab9b5a4b3a3938271b09060 0x8271a96430b5 3629220 16
def graph18_22 := item 0xbab9b696b5a4a38271b09060 0x827196043ba5 4154276 96
def graph18_23 := item 0x959493b2a282b1a171b0a060 0x543872160ba9 1203972 72
def graph18_24 := item 0x9594b3a39382b1a171b0a060 0xba5482761039 1378228 16
def graph18_25 := item 0x95b4a494b3a3938271b0a060 0x8271ba439650 1649308 64
def graph18_26 := item 0xb5a595b4a494b3a393827160 0xba9543827160 2017212 3456
def graph18_27 := item 0xbab9b5b4a494b3a393827160 0x827160a943b5 4656060 384
def graph18_28 := item 0xb5b493b2a282b1a171b0a060 0x8721605493ba 1964020 24
def graph18_29 := item 0xb6a6b5b49382b1a171b0a060 0x93825460ba71 3025980 32
def graph18_30 := item 0xa9b8b7a6a594938271b08070 0x6543a98721b0 1575900 32
def graph18_31 := item 0xb8a6a59493b2a29281b08070 0x6543a98710b2 1305180 16
def graph18_32 := item 0xbab9b8b6a5a4939281b08070 0x5432a98710b6 2090892 16
def graph18_33 := item 0xb8b787a6a5a4939291b08070 0xb870654321a9 2466636 1728
def graph18_34 := item 0xb8b7a7a6a594938281b09070 0x6521ba874390 1391724 48
def graph18_35 := item 0xb8a6a5949382b19181b0a070 0x6543ba987210 1329620 4
def graph18_36 := item 0xbab9b8b6a5a49382b1918170 0x54983270ba61 2830236 8
def graph18_37 := item 0xb8a695949382b1a181b0a070 0x543ba7610928 1406316 12
def graph18_38 := item 0xb8a69594b3a3938281b0a070 0x5421ba987630 1124556 8
def graph18_39 := item 0xb8b7a7a69594938281b0a070 0x5432170ba986 1710348 24
def graph18_40 := item 0xb8a6959493b2a282b1a18170 0x543b82170a96 2018788 48
def graph18_41 := item 0xb9b6b5b4a392b1a181a09070 0x654a9873210b 1475708 12
def graph18_42 := item 0xa9b6b5b4b392b1a181a09070 0x65439720ba81 1555092 48
def graph18_43 := item 0xb9b6b5b4a3b2a29281a09070 0x65481a97320b 2153916 24
def graph18_44 := item 0xa9b6b5b4b3b2a29281a09070 0x6543a981b720 2204508 96
def graph18_45 := item 0xb9b6b5a4a392b1a181b09070 0x65439720ba81 1932172 8
def graph18_46 := item 0xb9b6b5a4a3b2a29281b09070 0x654381ba9720 2713396 8
def graph18_47 := item 0xb9b797b6b5a4a3a281b09070 0x4329706581ba 3719380 144
def graph18_48 := item 0xb9b6b5a49392b1a181b0a070 0x65328710ba49 1635556 8
def graph18_49 := item 0xa9b6b5b49392b1a181b0a070 0x654328710ba9 1536628 24
def graph18_50 := item 0xb9b6b5a493b2a29281b0a070 0x6581ba974320 2267940 4
def graph18_51 := item 0xa9b6b5b493b2a29281b0a070 0x65481ba97320 2060732 12
def graph18_52 := item 0xb9b7a7b6b5a4939281b0a070 0x65328170ba49 2616500 16
def graph18_53 := item 0xa9b7a7b6b5b4939281b0a070 0x654328170ba9 2517572 48
def graph18_54 := item 0xb9b6b5a4b3a393b2a2928170 0x81706532ba94 3105876 32
def graph18_55 := item 0xa9b6b5b4b3a393b2a2928170 0x8170654a932b 2790388 192
def graph18_56 := item 0xbab6b5a4a392b1a181b0a070 0x6543ba928710 3677196 32
def graph18_57 := item 0xbab7a7b6b5a4a39281b0a070 0x92816543ba70 5264700 128
def graph18_58 := item 0xbab7a7b6b5b4b39281b0a070 0x65439281a70b 5776044 1152
def graph18_59 := item 0xb9b8b7b6a5a4a39281b09080 0x543769821ba0 2458676 24
def graph18_60 := item 0xb9b8b7b6a5a4939281b0a080 0x765432ba9810 1994276 8
def graph18_61 := item 0xb9a8b7b6b5a4939281b0a080 0x76532a841b90 1718436 24
def graph18_62 := item 0xb9a8b7b6b5a493b2a2928180 0x76510ba98432 1830932 12
def graph18_63 := item 0xb7b6b5b4a392b1a191a09080 0x7654a932b810 1407372 48
def graph18_64 := item 0xb8a8b7b6b5a4a39291b09080 0x7654321a980b 1923628 48
def graph18_65 := item 0xb898b7b6b5b4a3a291a09080 0x765432ba9810 1672228 48
def graph18_66 := item 0xa898b7b6b5b4b3a291a09080 0x76543a92180b 1742380 480
def graph18_67 := item 0xbab9b7b6b5a4a3a291a09080 0x765432ba9810 2084892 72
def graph18_68 := item 0xbab9b7b6a5a4a3a291b09080 0x5432769810ba 2382692 96
def graph18_69 := item 0xbab9b7b6b5b4a3a291b09080 0x7654329810ba 3195540 96
def graph18_70 := item 0xb7b6b5a49392b1a191b0a080 0x76532ba98410 1563684 12
def graph18_71 := item 0xb8a8b7b6b5a4939291b0a080 0x76532180ba94 2293444 72
def graph18_72 := item 0xb7b6b5a493b2a292b1a19180 0x765a9432180b 1875828 48
def graph18_73 := item 0xbaa9b7b6b5a4a39291b0a080 0x7654321ba980 2647964 24
def graph18_74 := item 0xbaa9b7b6b5a4a392b1a19180 0x7654380ba921 3467500 24
def graph18_75 := item 0xbab9b7b6b5b4a392b1a19180 0x7654a93280b1 4153180 96
def graph18_76 := item 0xb7b6b5a4a3a2b1a191b0a080 0x765432ba9810 2024844 144
def graph18_77 := item 0xb7b6b5b4b3a2b1a191b0a080 0x765439810ba2 2545084 240
def graph18_78 := item 0xb8a8b7b6b5a4a3a291b0a080 0x765432ba9180 3196668 288
def graph18_79 := item 0xb8a8b7b6b5b4b3a291b0a080 0x765439180ba2 3752268 480
def graph18_80 := item 0xbab8b7b6a5a4a39291b0a090 0x876543ba2190 2572692 144
def graph18_81 := item 0xbab9a9b8b7b6a5a4a3929190 0x876543210ba9 3352788 1296
def graph18_82 := item 0xa9b8b7b6b5a4a3a291b0a090 0x8765432ba910 2213380 144
def graph18_83 := item 0xb9b8b7b6b5b4a3a291b0a090 0x8765432ba910 3026228 240
def graph18_84 := item 0xa9b8b7b6b5b4b3a291b0a090 0x876543a921b0 2521236 1440
def graph18_85 := item 0xbab8b7b6b5b4a3a2a1b0a090 0x87654321ba90 3829716 720
def graph18_86 := item 0xbab8b7b6b5b4b3b2a1b0a090 0x8765432a910b 5070756 10080
def graph18_87 := item 0x65434232413121b0a0908070 0xba9874321650 2701852 5760

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_0 : valid 12 graph18_0 = true := by decide +kernel
  private theorem checkgraph18_1 : valid 12 graph18_1 = true := by decide +kernel
  private theorem checkgraph18_2 : valid 12 graph18_2 = true := by decide +kernel
  private theorem checkgraph18_3 : valid 12 graph18_3 = true := by decide +kernel
  private theorem checkgraph18_4 : valid 12 graph18_4 = true := by decide +kernel
  private theorem checkgraph18_5 : valid 12 graph18_5 = true := by decide +kernel
  private theorem checkgraph18_6 : valid 12 graph18_6 = true := by decide +kernel
  private theorem checkgraph18_7 : valid 12 graph18_7 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_8 : valid 12 graph18_8 = true := by decide +kernel
  private theorem checkgraph18_9 : valid 12 graph18_9 = true := by decide +kernel
  private theorem checkgraph18_10 : valid 12 graph18_10 = true := by decide +kernel
  private theorem checkgraph18_11 : valid 12 graph18_11 = true := by decide +kernel
  private theorem checkgraph18_12 : valid 12 graph18_12 = true := by decide +kernel
  private theorem checkgraph18_13 : valid 12 graph18_13 = true := by decide +kernel
  private theorem checkgraph18_14 : valid 12 graph18_14 = true := by decide +kernel
  private theorem checkgraph18_15 : valid 12 graph18_15 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_16 : valid 12 graph18_16 = true := by decide +kernel
  private theorem checkgraph18_17 : valid 12 graph18_17 = true := by decide +kernel
  private theorem checkgraph18_18 : valid 12 graph18_18 = true := by decide +kernel
  private theorem checkgraph18_19 : valid 12 graph18_19 = true := by decide +kernel
  private theorem checkgraph18_20 : valid 12 graph18_20 = true := by decide +kernel
  private theorem checkgraph18_21 : valid 12 graph18_21 = true := by decide +kernel
  private theorem checkgraph18_22 : valid 12 graph18_22 = true := by decide +kernel
  private theorem checkgraph18_23 : valid 12 graph18_23 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_24 : valid 12 graph18_24 = true := by decide +kernel
  private theorem checkgraph18_25 : valid 12 graph18_25 = true := by decide +kernel
  private theorem checkgraph18_26 : valid 12 graph18_26 = true := by decide +kernel
  private theorem checkgraph18_27 : valid 12 graph18_27 = true := by decide +kernel
  private theorem checkgraph18_28 : valid 12 graph18_28 = true := by decide +kernel
  private theorem checkgraph18_29 : valid 12 graph18_29 = true := by decide +kernel
  private theorem checkgraph18_30 : valid 12 graph18_30 = true := by decide +kernel
  private theorem checkgraph18_31 : valid 12 graph18_31 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_32 : valid 12 graph18_32 = true := by decide +kernel
  private theorem checkgraph18_33 : valid 12 graph18_33 = true := by decide +kernel
  private theorem checkgraph18_34 : valid 12 graph18_34 = true := by decide +kernel
  private theorem checkgraph18_35 : valid 12 graph18_35 = true := by decide +kernel
  private theorem checkgraph18_36 : valid 12 graph18_36 = true := by decide +kernel
  private theorem checkgraph18_37 : valid 12 graph18_37 = true := by decide +kernel
  private theorem checkgraph18_38 : valid 12 graph18_38 = true := by decide +kernel
  private theorem checkgraph18_39 : valid 12 graph18_39 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_40 : valid 12 graph18_40 = true := by decide +kernel
  private theorem checkgraph18_41 : valid 12 graph18_41 = true := by decide +kernel
  private theorem checkgraph18_42 : valid 12 graph18_42 = true := by decide +kernel
  private theorem checkgraph18_43 : valid 12 graph18_43 = true := by decide +kernel
  private theorem checkgraph18_44 : valid 12 graph18_44 = true := by decide +kernel
  private theorem checkgraph18_45 : valid 12 graph18_45 = true := by decide +kernel
  private theorem checkgraph18_46 : valid 12 graph18_46 = true := by decide +kernel
  private theorem checkgraph18_47 : valid 12 graph18_47 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_48 : valid 12 graph18_48 = true := by decide +kernel
  private theorem checkgraph18_49 : valid 12 graph18_49 = true := by decide +kernel
  private theorem checkgraph18_50 : valid 12 graph18_50 = true := by decide +kernel
  private theorem checkgraph18_51 : valid 12 graph18_51 = true := by decide +kernel
  private theorem checkgraph18_52 : valid 12 graph18_52 = true := by decide +kernel
  private theorem checkgraph18_53 : valid 12 graph18_53 = true := by decide +kernel
  private theorem checkgraph18_54 : valid 12 graph18_54 = true := by decide +kernel
  private theorem checkgraph18_55 : valid 12 graph18_55 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_56 : valid 12 graph18_56 = true := by decide +kernel
  private theorem checkgraph18_57 : valid 12 graph18_57 = true := by decide +kernel
  private theorem checkgraph18_58 : valid 12 graph18_58 = true := by decide +kernel
  private theorem checkgraph18_59 : valid 12 graph18_59 = true := by decide +kernel
  private theorem checkgraph18_60 : valid 12 graph18_60 = true := by decide +kernel
  private theorem checkgraph18_61 : valid 12 graph18_61 = true := by decide +kernel
  private theorem checkgraph18_62 : valid 12 graph18_62 = true := by decide +kernel
  private theorem checkgraph18_63 : valid 12 graph18_63 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_64 : valid 12 graph18_64 = true := by decide +kernel
  private theorem checkgraph18_65 : valid 12 graph18_65 = true := by decide +kernel
  private theorem checkgraph18_66 : valid 12 graph18_66 = true := by decide +kernel
  private theorem checkgraph18_67 : valid 12 graph18_67 = true := by decide +kernel
  private theorem checkgraph18_68 : valid 12 graph18_68 = true := by decide +kernel
  private theorem checkgraph18_69 : valid 12 graph18_69 = true := by decide +kernel
  private theorem checkgraph18_70 : valid 12 graph18_70 = true := by decide +kernel
  private theorem checkgraph18_71 : valid 12 graph18_71 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_72 : valid 12 graph18_72 = true := by decide +kernel
  private theorem checkgraph18_73 : valid 12 graph18_73 = true := by decide +kernel
  private theorem checkgraph18_74 : valid 12 graph18_74 = true := by decide +kernel
  private theorem checkgraph18_75 : valid 12 graph18_75 = true := by decide +kernel
  private theorem checkgraph18_76 : valid 12 graph18_76 = true := by decide +kernel
  private theorem checkgraph18_77 : valid 12 graph18_77 = true := by decide +kernel
  private theorem checkgraph18_78 : valid 12 graph18_78 = true := by decide +kernel
  private theorem checkgraph18_79 : valid 12 graph18_79 = true := by decide +kernel
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem checkgraph18_80 : valid 12 graph18_80 = true := by decide +kernel
  private theorem checkgraph18_81 : valid 12 graph18_81 = true := by decide +kernel
  private theorem checkgraph18_82 : valid 12 graph18_82 = true := by decide +kernel
  private theorem checkgraph18_83 : valid 12 graph18_83 = true := by decide +kernel
  private theorem checkgraph18_84 : valid 12 graph18_84 = true := by decide +kernel
  private theorem checkgraph18_85 : valid 12 graph18_85 = true := by decide +kernel
  private theorem checkgraph18_86 : valid 12 graph18_86 = true := by decide +kernel
  private theorem checkgraph18_87 : valid 12 graph18_87 = true := by decide +kernel
end

def leaves18 : List Certificate := [
graph18_0,
graph18_1,
graph18_2,
graph18_3,
graph18_4,
graph18_5,
graph18_6,
graph18_7,
graph18_8,
graph18_9,
graph18_10,
graph18_11,
graph18_12,
graph18_13,
graph18_14,
graph18_15,
graph18_16,
graph18_17,
graph18_18,
graph18_19,
graph18_20,
graph18_21,
graph18_22,
graph18_23,
graph18_24,
graph18_25,
graph18_26,
graph18_27,
graph18_28,
graph18_29,
graph18_30,
graph18_31,
graph18_32,
graph18_33,
graph18_34,
graph18_35,
graph18_36,
graph18_37,
graph18_38,
graph18_39,
graph18_40,
graph18_41,
graph18_42,
graph18_43,
graph18_44,
graph18_45,
graph18_46,
graph18_47,
graph18_48,
graph18_49,
graph18_50,
graph18_51,
graph18_52,
graph18_53,
graph18_54,
graph18_55,
graph18_56,
graph18_57,
graph18_58,
graph18_59,
graph18_60,
graph18_61,
graph18_62,
graph18_63,
graph18_64,
graph18_65,
graph18_66,
graph18_67,
graph18_68,
graph18_69,
graph18_70,
graph18_71,
graph18_72,
graph18_73,
graph18_74,
graph18_75,
graph18_76,
graph18_77,
graph18_78,
graph18_79,
graph18_80,
graph18_81,
graph18_82,
graph18_83,
graph18_84,
graph18_85,
graph18_86,
graph18_87]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem allTest18 : leaves18.all (valid 12) = true := by
  unfold leaves18
  exact (okCons checkgraph18_0 (okCons checkgraph18_1 (okCons checkgraph18_2 (okCons checkgraph18_3 (okCons checkgraph18_4 (okCons checkgraph18_5 (okCons checkgraph18_6 (okCons checkgraph18_7 (okCons checkgraph18_8 (okCons checkgraph18_9 (okCons checkgraph18_10 (okCons checkgraph18_11 (okCons checkgraph18_12 (okCons checkgraph18_13 (okCons checkgraph18_14 (okCons checkgraph18_15 (okCons checkgraph18_16 (okCons checkgraph18_17 (okCons checkgraph18_18 (okCons checkgraph18_19 (okCons checkgraph18_20 (okCons checkgraph18_21 (okCons checkgraph18_22 (okCons checkgraph18_23 (okCons checkgraph18_24 (okCons checkgraph18_25 (okCons checkgraph18_26 (okCons checkgraph18_27 (okCons checkgraph18_28 (okCons checkgraph18_29 (okCons checkgraph18_30 (okCons checkgraph18_31 (okCons checkgraph18_32 (okCons checkgraph18_33 (okCons checkgraph18_34 (okCons checkgraph18_35 (okCons checkgraph18_36 (okCons checkgraph18_37 (okCons checkgraph18_38 (okCons checkgraph18_39 (okCons checkgraph18_40 (okCons checkgraph18_41 (okCons checkgraph18_42 (okCons checkgraph18_43 (okCons checkgraph18_44 (okCons checkgraph18_45 (okCons checkgraph18_46 (okCons checkgraph18_47 (okCons checkgraph18_48 (okCons checkgraph18_49 (okCons checkgraph18_50 (okCons checkgraph18_51 (okCons checkgraph18_52 (okCons checkgraph18_53 (okCons checkgraph18_54 (okCons checkgraph18_55 (okCons checkgraph18_56 (okCons checkgraph18_57 (okCons checkgraph18_58 (okCons checkgraph18_59 (okCons checkgraph18_60 (okCons checkgraph18_61 (okCons checkgraph18_62 (okCons checkgraph18_63 (okCons checkgraph18_64 (okCons checkgraph18_65 (okCons checkgraph18_66 (okCons checkgraph18_67 (okCons checkgraph18_68 (okCons checkgraph18_69 (okCons checkgraph18_70 (okCons checkgraph18_71 (okCons checkgraph18_72 (okCons checkgraph18_73 (okCons checkgraph18_74 (okCons checkgraph18_75 (okCons checkgraph18_76 (okCons checkgraph18_77 (okCons checkgraph18_78 (okCons checkgraph18_79 (okCons checkgraph18_80 (okCons checkgraph18_81 (okCons checkgraph18_82 (okCons checkgraph18_83 (okCons checkgraph18_84 (okCons checkgraph18_85 (okCons checkgraph18_86 (okCons checkgraph18_87 rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem checked18 : check 12 2389603920 leaves18 = true := by
  unfold check
  rw [allTest18]
  decide +kernel

end Orchard.Orbit
-- SPDX-License-Identifier: MIT
namespace Orchard.Orbit
open Classify.Twelve
open Classify.Parity

theorem all_odd (e : Nat) (g : G) (s : g.Sublist pairs) (h : Good e g) :
    g ∈ oddGraphs e :=
  (odd_mem _ _).mpr ⟨s,h.1,h.2.2.2⟩

theorem cover18 {xs : List Triple} (pk : Packing xs) (hn : xs.length = 18) :
    ∃ t ∈ leaves18, ∃ p : V → V, Iso t.1 (leave xs) p := by
  have m := packing_mem pk
  rw [hn] at m
  have h : check 12 (oddGraphs 12).length leaves18 = true := by
    rw [count12]
    exact checked18
  exact coverage h (all_odd 12) _ m
end Orchard.Orbit

namespace Orchard.Orbit
open Classify.Twelve

def fits (code b : Nat) (g : G) :=
  vs.all fun i => vs.all fun j => decide (i < j →
    code.testBit (66*b+j.val*(j.val-1)/2+i.val) = connected g i j)

def represented (d n : Nat) (t : Certificate) := ∃ b < n, fits d b t.1 = true

theorem check_rep {t : Certificate} {n d b : Nat} (lt : b < n)
    (test : fits d b t.1 = true) : represented d n t := ⟨b,lt,test⟩

theorem next_rep {d n : Nat} {t : Certificate} {L : List Certificate}
    (h : represented d n t) (s : ∀ y ∈ L, represented d n y) :
    ∀ y ∈ t::L, represented d n y := List.forall_mem_cons.mpr ⟨h,s⟩

theorem complement_pair {T : List Triple} (pk : Packing T)
    (i j : V) (ne : i ≠ j) :
    connected (leave T) i j = true ↔ (i,j) ∉ used T ∧ (j,i) ∉ used T := by
  have f : (i,j) ∈ used T → i<j := fun h => (mem_pairs _ _).mp (used_subset pk.1 h)
  have r : (j,i) ∈ used T → j<i := fun h => (mem_pairs _ _).mp (used_subset pk.1 h)
  simp only [connected,Bool.or_eq_true,leave,List.contains_iff_mem,List.mem_filter,
    mem_pairs,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
  grind

theorem transfer_bits {d b : Nat} {g : G} {T : List Triple} {u : V → V}
    (pk : Packing T) (iso : Iso g (leave T) u) (h : fits d b g = true)
    (i j : V) (lt : i < j) :
    d.testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
    (u i,u j) ∉ used T ∧ (u j,u i) ∉ used T := by
  have m := List.all_eq_true.mp (List.all_eq_true.mp h i (vs_mem _)) j (vs_mem _)
  have eq := of_decide_eq_true m lt
  rw [eq,iso.adj]
  exact complement_pair pk _ _ (fun e => Fin.ne_of_lt lt (iso.inj e))

def matrix : Nat := 0x200804040c00ed2fe80601000000000be207804000000000fcc0a030000000007e20680c000000000f0c3a03000000000f811c01c000000002e0872070000000003f282808040000000f0a3a020100000001f6038080400000007183e02010000000de40501804000000271434060100000009c30c8180400000007302c0e0100000003c288838040000000718260e010000000de20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c0300000005c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800001360380c0202000001e340830080800001709220c0202000000eb028300808000013282a0c0202000000e701830080800001318260c0202000005c20e20408080000132838050202000004c60d0140808000003e40a050202000004e8068140808000003d406050202000004e4058140808000008308c38060200000302608e01808000008489238060200000206218e0180800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c03020000020a320700c0800000c0cc0180506000000e6218201010200001b80e08040408000c700c0601010200001c070380404080000320c8e0101020000058163804040800000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000016150641010200000384c1904040800004c0a82c10102000118260300c04080004288a0c030102000120a82300c0408000422888c030102000101a06300c040800040a90850301020000a0c600c4104080002131406014102000081c441805040800060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row0 : represented matrix 88 graph18_0 := check_rep (b:=0) (by decide +kernel) (by decide +kernel)
  theorem row1 : represented matrix 88 graph18_1 := check_rep (b:=1) (by decide +kernel) (by decide +kernel)
  theorem row2 : represented matrix 88 graph18_2 := check_rep (b:=2) (by decide +kernel) (by decide +kernel)
  theorem row3 : represented matrix 88 graph18_3 := check_rep (b:=3) (by decide +kernel) (by decide +kernel)
  theorem row4 : represented matrix 88 graph18_4 := check_rep (b:=4) (by decide +kernel) (by decide +kernel)
  theorem row5 : represented matrix 88 graph18_5 := check_rep (b:=5) (by decide +kernel) (by decide +kernel)
  theorem row6 : represented matrix 88 graph18_6 := check_rep (b:=6) (by decide +kernel) (by decide +kernel)
  theorem row7 : represented matrix 88 graph18_7 := check_rep (b:=7) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row8 : represented matrix 88 graph18_8 := check_rep (b:=8) (by decide +kernel) (by decide +kernel)
  theorem row9 : represented matrix 88 graph18_9 := check_rep (b:=9) (by decide +kernel) (by decide +kernel)
  theorem row10 : represented matrix 88 graph18_10 := check_rep (b:=10) (by decide +kernel) (by decide +kernel)
  theorem row11 : represented matrix 88 graph18_11 := check_rep (b:=11) (by decide +kernel) (by decide +kernel)
  theorem row12 : represented matrix 88 graph18_12 := check_rep (b:=12) (by decide +kernel) (by decide +kernel)
  theorem row13 : represented matrix 88 graph18_13 := check_rep (b:=13) (by decide +kernel) (by decide +kernel)
  theorem row14 : represented matrix 88 graph18_14 := check_rep (b:=14) (by decide +kernel) (by decide +kernel)
  theorem row15 : represented matrix 88 graph18_15 := check_rep (b:=15) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row16 : represented matrix 88 graph18_16 := check_rep (b:=16) (by decide +kernel) (by decide +kernel)
  theorem row17 : represented matrix 88 graph18_17 := check_rep (b:=17) (by decide +kernel) (by decide +kernel)
  theorem row18 : represented matrix 88 graph18_18 := check_rep (b:=18) (by decide +kernel) (by decide +kernel)
  theorem row19 : represented matrix 88 graph18_19 := check_rep (b:=19) (by decide +kernel) (by decide +kernel)
  theorem row20 : represented matrix 88 graph18_20 := check_rep (b:=20) (by decide +kernel) (by decide +kernel)
  theorem row21 : represented matrix 88 graph18_21 := check_rep (b:=21) (by decide +kernel) (by decide +kernel)
  theorem row22 : represented matrix 88 graph18_22 := check_rep (b:=22) (by decide +kernel) (by decide +kernel)
  theorem row23 : represented matrix 88 graph18_23 := check_rep (b:=23) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row24 : represented matrix 88 graph18_24 := check_rep (b:=24) (by decide +kernel) (by decide +kernel)
  theorem row25 : represented matrix 88 graph18_25 := check_rep (b:=25) (by decide +kernel) (by decide +kernel)
  theorem row26 : represented matrix 88 graph18_26 := check_rep (b:=26) (by decide +kernel) (by decide +kernel)
  theorem row27 : represented matrix 88 graph18_27 := check_rep (b:=27) (by decide +kernel) (by decide +kernel)
  theorem row28 : represented matrix 88 graph18_28 := check_rep (b:=28) (by decide +kernel) (by decide +kernel)
  theorem row29 : represented matrix 88 graph18_29 := check_rep (b:=29) (by decide +kernel) (by decide +kernel)
  theorem row30 : represented matrix 88 graph18_30 := check_rep (b:=30) (by decide +kernel) (by decide +kernel)
  theorem row31 : represented matrix 88 graph18_31 := check_rep (b:=31) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row32 : represented matrix 88 graph18_32 := check_rep (b:=32) (by decide +kernel) (by decide +kernel)
  theorem row33 : represented matrix 88 graph18_33 := check_rep (b:=33) (by decide +kernel) (by decide +kernel)
  theorem row34 : represented matrix 88 graph18_34 := check_rep (b:=34) (by decide +kernel) (by decide +kernel)
  theorem row35 : represented matrix 88 graph18_35 := check_rep (b:=35) (by decide +kernel) (by decide +kernel)
  theorem row36 : represented matrix 88 graph18_36 := check_rep (b:=36) (by decide +kernel) (by decide +kernel)
  theorem row37 : represented matrix 88 graph18_37 := check_rep (b:=37) (by decide +kernel) (by decide +kernel)
  theorem row38 : represented matrix 88 graph18_38 := check_rep (b:=38) (by decide +kernel) (by decide +kernel)
  theorem row39 : represented matrix 88 graph18_39 := check_rep (b:=39) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row40 : represented matrix 88 graph18_40 := check_rep (b:=40) (by decide +kernel) (by decide +kernel)
  theorem row41 : represented matrix 88 graph18_41 := check_rep (b:=41) (by decide +kernel) (by decide +kernel)
  theorem row42 : represented matrix 88 graph18_42 := check_rep (b:=42) (by decide +kernel) (by decide +kernel)
  theorem row43 : represented matrix 88 graph18_43 := check_rep (b:=43) (by decide +kernel) (by decide +kernel)
  theorem row44 : represented matrix 88 graph18_44 := check_rep (b:=44) (by decide +kernel) (by decide +kernel)
  theorem row45 : represented matrix 88 graph18_45 := check_rep (b:=45) (by decide +kernel) (by decide +kernel)
  theorem row46 : represented matrix 88 graph18_46 := check_rep (b:=46) (by decide +kernel) (by decide +kernel)
  theorem row47 : represented matrix 88 graph18_47 := check_rep (b:=47) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row48 : represented matrix 88 graph18_48 := check_rep (b:=48) (by decide +kernel) (by decide +kernel)
  theorem row49 : represented matrix 88 graph18_49 := check_rep (b:=49) (by decide +kernel) (by decide +kernel)
  theorem row50 : represented matrix 88 graph18_50 := check_rep (b:=50) (by decide +kernel) (by decide +kernel)
  theorem row51 : represented matrix 88 graph18_51 := check_rep (b:=51) (by decide +kernel) (by decide +kernel)
  theorem row52 : represented matrix 88 graph18_52 := check_rep (b:=52) (by decide +kernel) (by decide +kernel)
  theorem row53 : represented matrix 88 graph18_53 := check_rep (b:=53) (by decide +kernel) (by decide +kernel)
  theorem row54 : represented matrix 88 graph18_54 := check_rep (b:=54) (by decide +kernel) (by decide +kernel)
  theorem row55 : represented matrix 88 graph18_55 := check_rep (b:=55) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row56 : represented matrix 88 graph18_56 := check_rep (b:=56) (by decide +kernel) (by decide +kernel)
  theorem row57 : represented matrix 88 graph18_57 := check_rep (b:=57) (by decide +kernel) (by decide +kernel)
  theorem row58 : represented matrix 88 graph18_58 := check_rep (b:=58) (by decide +kernel) (by decide +kernel)
  theorem row59 : represented matrix 88 graph18_59 := check_rep (b:=59) (by decide +kernel) (by decide +kernel)
  theorem row60 : represented matrix 88 graph18_60 := check_rep (b:=60) (by decide +kernel) (by decide +kernel)
  theorem row61 : represented matrix 88 graph18_61 := check_rep (b:=61) (by decide +kernel) (by decide +kernel)
  theorem row62 : represented matrix 88 graph18_62 := check_rep (b:=62) (by decide +kernel) (by decide +kernel)
  theorem row63 : represented matrix 88 graph18_63 := check_rep (b:=63) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row64 : represented matrix 88 graph18_64 := check_rep (b:=64) (by decide +kernel) (by decide +kernel)
  theorem row65 : represented matrix 88 graph18_65 := check_rep (b:=65) (by decide +kernel) (by decide +kernel)
  theorem row66 : represented matrix 88 graph18_66 := check_rep (b:=66) (by decide +kernel) (by decide +kernel)
  theorem row67 : represented matrix 88 graph18_67 := check_rep (b:=67) (by decide +kernel) (by decide +kernel)
  theorem row68 : represented matrix 88 graph18_68 := check_rep (b:=68) (by decide +kernel) (by decide +kernel)
  theorem row69 : represented matrix 88 graph18_69 := check_rep (b:=69) (by decide +kernel) (by decide +kernel)
  theorem row70 : represented matrix 88 graph18_70 := check_rep (b:=70) (by decide +kernel) (by decide +kernel)
  theorem row71 : represented matrix 88 graph18_71 := check_rep (b:=71) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row72 : represented matrix 88 graph18_72 := check_rep (b:=72) (by decide +kernel) (by decide +kernel)
  theorem row73 : represented matrix 88 graph18_73 := check_rep (b:=73) (by decide +kernel) (by decide +kernel)
  theorem row74 : represented matrix 88 graph18_74 := check_rep (b:=74) (by decide +kernel) (by decide +kernel)
  theorem row75 : represented matrix 88 graph18_75 := check_rep (b:=75) (by decide +kernel) (by decide +kernel)
  theorem row76 : represented matrix 88 graph18_76 := check_rep (b:=76) (by decide +kernel) (by decide +kernel)
  theorem row77 : represented matrix 88 graph18_77 := check_rep (b:=77) (by decide +kernel) (by decide +kernel)
  theorem row78 : represented matrix 88 graph18_78 := check_rep (b:=78) (by decide +kernel) (by decide +kernel)
  theorem row79 : represented matrix 88 graph18_79 := check_rep (b:=79) (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
mutual
  theorem row80 : represented matrix 88 graph18_80 := check_rep (b:=80) (by decide +kernel) (by decide +kernel)
  theorem row81 : represented matrix 88 graph18_81 := check_rep (b:=81) (by decide +kernel) (by decide +kernel)
  theorem row82 : represented matrix 88 graph18_82 := check_rep (b:=82) (by decide +kernel) (by decide +kernel)
  theorem row83 : represented matrix 88 graph18_83 := check_rep (b:=83) (by decide +kernel) (by decide +kernel)
  theorem row84 : represented matrix 88 graph18_84 := check_rep (b:=84) (by decide +kernel) (by decide +kernel)
  theorem row85 : represented matrix 88 graph18_85 := check_rep (b:=85) (by decide +kernel) (by decide +kernel)
  theorem row86 : represented matrix 88 graph18_86 := check_rep (b:=86) (by decide +kernel) (by decide +kernel)
  theorem row87 : represented matrix 88 graph18_87 := check_rep (b:=87) (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 10000 in
theorem all_graphs : ∀ t ∈ leaves18, represented matrix 88 t :=
  next_rep row0 (
  next_rep row1 (
  next_rep row2 (
  next_rep row3 (
  next_rep row4 (
  next_rep row5 (
  next_rep row6 (
  next_rep row7 (
  next_rep row8 (
  next_rep row9 (
  next_rep row10 (
  next_rep row11 (
  next_rep row12 (
  next_rep row13 (
  next_rep row14 (
  next_rep row15 (
  next_rep row16 (
  next_rep row17 (
  next_rep row18 (
  next_rep row19 (
  next_rep row20 (
  next_rep row21 (
  next_rep row22 (
  next_rep row23 (
  next_rep row24 (
  next_rep row25 (
  next_rep row26 (
  next_rep row27 (
  next_rep row28 (
  next_rep row29 (
  next_rep row30 (
  next_rep row31 (
  next_rep row32 (
  next_rep row33 (
  next_rep row34 (
  next_rep row35 (
  next_rep row36 (
  next_rep row37 (
  next_rep row38 (
  next_rep row39 (
  next_rep row40 (
  next_rep row41 (
  next_rep row42 (
  next_rep row43 (
  next_rep row44 (
  next_rep row45 (
  next_rep row46 (
  next_rep row47 (
  next_rep row48 (
  next_rep row49 (
  next_rep row50 (
  next_rep row51 (
  next_rep row52 (
  next_rep row53 (
  next_rep row54 (
  next_rep row55 (
  next_rep row56 (
  next_rep row57 (
  next_rep row58 (
  next_rep row59 (
  next_rep row60 (
  next_rep row61 (
  next_rep row62 (
  next_rep row63 (
  next_rep row64 (
  next_rep row65 (
  next_rep row66 (
  next_rep row67 (
  next_rep row68 (
  next_rep row69 (
  next_rep row70 (
  next_rep row71 (
  next_rep row72 (
  next_rep row73 (
  next_rep row74 (
  next_rep row75 (
  next_rep row76 (
  next_rep row77 (
  next_rep row78 (
  next_rep row79 (
  next_rep row80 (
  next_rep row81 (
  next_rep row82 (
  next_rep row83 (
  next_rep row84 (
  next_rep row85 (
  next_rep row86 (
  next_rep row87 (
  by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Orchard.Orbit

open Orchard.Orbit Classify.Twelve

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H3_R1.H1 := by
  intro T len sorted U disj
  have subset : T ⊆ blocks := by
    rintro ⟨i,j,k⟩ h
    exact (mem_blocks _ _ _).mpr (sorted i j k h)
  have pk : Packing T := ⟨subset, disj⟩
  obtain ⟨t,ht,u,iso⟩ := cover18 pk len
  obtain ⟨b,lt,ok⟩ := all_graphs t ht
  exact ⟨u,iso.inj,b,lt,transfer_bits pk iso ok⟩
