-- SPDX-License-Identifier: MIT
import classify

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
theorem rhs6 : rhs 6 = 42577920 := by decide +kernel

set_option maxRecDepth 5000 in
theorem rhs9 : rhs 9 = 65940357120 := by decide +kernel

set_option maxRecDepth 5000 in
theorem rhs12 : rhs 12 = 9787817656320 := by decide +kernel

theorem counts : Claim := by
  have h6 := parity_formula 6
  have h9 := parity_formula 9
  have h12 := parity_formula 12
  rw [rhs6] at h6
  rw [rhs9] at h9
  rw [rhs12] at h12
  unfold Claim
  omega

#print axioms parity_formula
#print axioms counts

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
  have hc := (leave_claim xs h).1
  exact ⟨List.filter_sublist, by omega, leave_odd h⟩

#print axioms odd_nodup
#print axioms odd_mem
#print axioms packing_mem

end Classify.Parity
