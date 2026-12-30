import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H4_R1_H1_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/- SPDX-License-Identifier: MIT -/
/- Ranks [10] × [10,11], with the left rank at most the right rank. -/

-- From search.lean
section
/- Projective plane tests in four homogeneous coordinates, over a field.
   The two marked centers are the last and penultimate coordinate vectors. -/
namespace Circles.Space
open Lean.Grind
abbrev Vec (K : Type) := K × K × K × K
abbrev Triple (K : Type) := K × K × K

variable {K : Type} [Lean.Grind.Field K]
def a : Vec K := (0,0,0,1)
def b : Vec K := (0,0,1,0)
def dropA (p : Vec K) : Triple K := (p.1, p.2.1, p.2.2.1)
def dropB (p : Vec K) : Triple K := (p.1, p.2.1, p.2.2.2)
def dropY (p : Vec K) : Triple K := (p.1, p.2.2.1, p.2.2.2)
def dropX (p : Vec K) : Triple K := (p.2.1, p.2.2.1, p.2.2.2)
def direction (p : Vec K) : K × K := (p.1, p.2.1)
def d2 (p q : K × K) : K := p.1*q.2-p.2*q.1
def d3 (p q r : Triple K) : K :=
  p.1*d2 q.2 r.2 - q.1*d2 p.2 r.2 + r.1*d2 p.2 q.2
def dot4 (n p : Vec K) : K :=
  n.1*p.1 + n.2.1*p.2.1 + n.2.2.1*p.2.2.1 + n.2.2.2*p.2.2.2
def normal (x y z : Vec K) : Vec K :=
  (-d3 (dropX x) (dropX y) (dropX z),
    d3 (dropY x) (dropY y) (dropY z),
   -d3 (dropB x) (dropB y) (dropB z),
    d3 (dropA x) (dropA y) (dropA z))
def d4 (x y z w : Vec K) : K := dot4 (normal x y z) w

def NoThree (x y z : Vec K) : Prop := normal x y z ≠ (0,0,0,0)

theorem d4_a (x y z : Vec K) :
    d4 x y z a = d3 (dropA x) (dropA y) (dropA z) := by
  simp only [a,d4,dot4,normal]; grind

theorem d4_b (x y z : Vec K) :
    d4 x y z b = -d3 (dropB x) (dropB y) (dropB z) := by
  simp only [b,d4,dot4,normal]; grind

theorem d4_ba (x y : Vec K) :
    d4 x y b a = d2 (direction x) (direction y) := by
  rw [d4_a]
  simp only [b,d3,d2,dropA,direction]; grind

theorem normal_orthogonal (x y z : Vec K) :
    dot4 (normal x y z) x = 0 ∧ dot4 (normal x y z) y = 0 ∧
    dot4 (normal x y z) z = 0 := by
  simp only [normal,dot4,d3,d2,dropX,dropY,dropA,dropB]
  grind

theorem noThree_iff (x y z : Vec K) :
    NoThree x y z ↔ ∃ w, d4 x y z w ≠ 0 := by
  unfold NoThree d4
  generalize normal x y z = n
  constructor
  · intro h
    by_cases h1 : n.1 = 0
    · by_cases h2 : n.2.1 = 0
      · by_cases h3 : n.2.2.1 = 0
        · exact ⟨a, by simp only [dot4,a]; grind⟩
        · exact ⟨b, by simp only [dot4,b]; grind⟩
      · exact ⟨(0,1,0,0), by simp only [dot4]; grind⟩
    · exact ⟨(1,0,0,0), by simp only [dot4]; grind⟩
  · rintro ⟨w, hw⟩ hn
    subst n
    simp only [dot4] at hw
    grind

def smul4 (c : K) (p : Vec K) : Vec K := (c*p.1,c*p.2.1,c*p.2.2.1,c*p.2.2.2)
def sub4 (x y : Vec K) : Vec K :=
  (x.1-y.1,x.2.1-y.2.1,x.2.2.1-y.2.2.1,x.2.2.2-y.2.2.2)

theorem cofactor_identity (n x y z w : Vec K) :
    smul4 (d4 x y z w) n =
    sub4 (sub4 (smul4 (dot4 n w) (normal x y z)) (smul4 (dot4 n z) (normal x y w)))
      (sub4 (smul4 (dot4 n x) (normal y z w)) (smul4 (dot4 n y) (normal x z w))) := by
  simp only [smul4,sub4,d4,normal,dot4,d3,d2,dropX,dropY,dropA,dropB,Prod.mk.injEq]
  grind


theorem smul4_zero_iff (t : K) (n : Vec K) (hn : n ≠ (0,0,0,0)) :
    smul4 t n = (0,0,0,0) ↔ t = 0 := by
  simp only [smul4,Prod.mk.injEq]
  grind

/- The vanishing determinant describes incidence in any plane through the
    independent triple, irrespective of the plane's chosen scale. -/
theorem plane_iff {n x y z : Vec K} (ht : NoThree x y z)
    (hn : n ≠ (0,0,0,0)) (hx : dot4 n x = 0) (hy : dot4 n y = 0) (hz : dot4 n z = 0)
    (w : Vec K) : dot4 n w = 0 ↔ d4 x y z w = 0 := by
  have h := cofactor_identity n x y z w
  have hh : smul4 (d4 x y z w) n = smul4 (dot4 n w) (normal x y z) := by
    rw [h, hx, hy, hz]
    simp only [sub4,smul4,Prod.mk.injEq]
    grind
  rw [← smul4_zero_iff (dot4 n w) (normal x y z) ht, ← hh,
    smul4_zero_iff (d4 x y z w) n hn]

theorem coplanar_iff {x y z w : Vec K} (ht : NoThree x y z) :
    (∃ n : Vec K, n ≠ (0,0,0,0) ∧ dot4 n x = 0 ∧ dot4 n y = 0 ∧
      dot4 n z = 0 ∧ dot4 n w = 0) ↔ d4 x y z w = 0 := by
  constructor
  · rintro ⟨n, hn, hx, hy, hz, hw⟩
    exact (plane_iff ht hn hx hy hz w).mp hw
  · intro hw
    obtain ⟨hx,hy,hz⟩ := normal_orthogonal x y z
    exact ⟨normal x y z,ht,hx,hy,hz,hw⟩

/- Two collinear projections of a noncollinear triple can only occur in a
    common direction of the marked pencil. In particular, if two points are
    in distinct directions, such a double collinearity excludes the lift. -/
theorem double_projection {x y z : Vec K} (ht : NoThree x y z)
    (ha : d3 (dropA x) (dropA y) (dropA z) = 0)
    (hb : d3 (dropB x) (dropB y) (dropB z) = 0) :
    d2 (direction x) (direction y) = 0 ∧ d2 (direction x) (direction z) = 0 ∧
    d2 (direction y) (direction z) = 0 := by
  obtain ⟨hx,hy,hz⟩ := normal_orthogonal x y z
  have h3 : (normal x y z).2.2.1 = 0 := by
    change -d3 _ _ _ = _
    rw [hb]
    grind
  have h4 : (normal x y z).2.2.2 = 0 := ha
  unfold NoThree at ht
  generalize normal x y z = n at ht hx hy hz h3 h4
  have eq (p q : Vec K) (hp : dot4 n p = 0) (hq : dot4 n q = 0) :
      d2 (direction p) (direction q) = 0 := by
    simp only [dot4] at hp hq
    simp only [d2,direction]
    have hf : n.1 ≠ 0 ∨ n.2.1 ≠ 0 := by grind
    rcases hf with hf | hf <;> grind
  exact ⟨eq x y hx hy, eq x z hx hz, eq y z hy hz⟩

variable {ι : Type}
def ExactPlane (P : ι → Vec K) (i j k l : ι) : Prop :=
  ∃ n : Vec K, n ≠ (0,0,0,0) ∧
    ∀ u, dot4 n (P u) = 0 ↔ u = i ∨ u = j ∨ u = k ∨ u = l

/- No point outside the specified labels may lie on the plane. The
    equivalence is valid even without a distinctness hypothesis on label l. -/
theorem exact_iff {P : ι → Vec K} {i j k l : ι}
    (ht : NoThree (P i) (P j) (P k)) :
    ExactPlane P i j k l ↔ d4 (P i) (P j) (P k) (P l) = 0 ∧
      ∀ u, u ≠ i → u ≠ j → u ≠ k → u ≠ l → d4 (P i) (P j) (P k) (P u) ≠ 0 := by
  constructor
  · rintro ⟨n, hn, supp⟩
    have hx := (supp i).mpr (Or.inl rfl)
    have hy := (supp j).mpr (Or.inr (Or.inl rfl))
    have hz := (supp k).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hv := plane_iff ht hn hx hy hz
    refine ⟨(hv _).mp ((supp _).mpr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
    intro u hi hj hk hl he
    have := (supp u).mp ((hv _).mpr he)
    grind
  · rintro ⟨hl, out⟩
    refine ⟨normal (P i) (P j) (P k), ht, ?_⟩
    intro u
    obtain ⟨hi,hj,hk⟩ := normal_orthogonal (P i) (P j) (P k)
    unfold d4 at hl out
    grind

/- A second determinant-zero completion of the same triple forces the whole
    original four-set to be discarded. -/
theorem discard_repeated {P : ι → Vec K} {i j k l u : ι}
    (ht : NoThree (P i) (P j) (P k))
    (hi : u ≠ i) (hj : u ≠ j) (hk : u ≠ k) (hl : u ≠ l)
    (h : d4 (P i) (P j) (P k) (P u) = 0) : ¬ ExactPlane P i j k l := by
  intro ex
  exact (exact_iff ht |>.mp ex).2 u hi hj hk hl h



/- A four-label row. Its support is independent of the order of its entries. -/
abbrev Block (I : Type) := I × I × I × I
def member (u : ι) (q : Block ι) : Prop :=
  u = q.1 ∨ u = q.2.1 ∨ u = q.2.2.1 ∨ u = q.2.2.2
def distinct3 (i j k : ι) := i ≠ j ∧ i ≠ k ∧ j ≠ k
def distinct4 (q : Block ι) : Prop :=
  distinct3 q.1 q.2.1 q.2.2.1 ∧
  q.2.2.2 ≠ q.1 ∧ q.2.2.2 ≠ q.2.1 ∧ q.2.2.2 ≠ q.2.2.1
def neighboring (q r : Block ι) : Prop :=
  ∃ i j k, distinct3 i j k ∧ member i q ∧ member j q ∧ member k q ∧
    member i r ∧ member j r ∧ member k r
def zeroRow (P : ι → Vec K) (q : Block ι) :=
  d4 (P q.1) (P q.2.1) (P q.2.2.1) (P q.2.2.2) = 0
def exactRow (P : ι → Vec K) (q : Block ι) :=
  ExactPlane P q.1 q.2.1 q.2.2.1 q.2.2.2
def noLines (P : ι → Vec K) : Prop :=
  ∀ i j k, distinct3 i j k → NoThree (P i) (P j) (P k)

variable {β : Type}
/- No order on the labels is needed. An enumeration contains every four-set
    and contains no two different rows with one support included in the other. -/
structure Census (B : β → Block ι) : Prop where
  valid : ∀ r, distinct4 (B r)
  complete : ∀ q, distinct4 q → ∃ r, ∀ u, member u (B r) ↔ member u q
  unique : ∀ r s, (∀ u, member u (B r) → member u (B s)) → r = s

theorem plane_on_row {P : ι → Vec K} (H : noLines P)
    {q : Block ι} (hq : distinct4 q) :
    zeroRow P q ↔ ∃ n : Vec K, n ≠ (0,0,0,0) ∧
      ∀ u, member u q → dot4 n (P u) = 0 := by
  rw [zeroRow, ← coplanar_iff (H _ _ _ hq.1)]
  unfold member
  constructor
  · rintro ⟨n, hn, ha, hb, hc, hd⟩
    exact ⟨n, hn, by grind⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n,hn,h _ (Or.inl rfl),h _ (Or.inr (Or.inl rfl)),
      h _ (Or.inr (Or.inr (Or.inl rfl))),h _ (Or.inr (Or.inr (Or.inr rfl)))⟩

/- Every determinant-zero neighbor of a row representing an exact plane must
    represent that same row. Conversely, a fifth point would produce a neighbor
    by taking it with the first three labels of the specified row. -/
theorem isolated_iff {B : β → Block ι} (C : Census B) {P : ι → Vec K} (H : noLines P)
    (r : β) : exactRow P (B r) ↔ zeroRow P (B r) ∧
      ∀ s, s ≠ r → neighboring (B r) (B s) → ¬zeroRow P (B s) := by
  constructor
  · rintro ⟨n, hn, supp⟩
    change ∀ u, dot4 n (P u) = 0 ↔ member u (B r) at supp
    refine ⟨(plane_on_row H (C.valid r)).mpr ⟨n, hn, fun u => (supp u).mpr⟩, ?_⟩
    rintro s hsr ⟨i,j,k,hijk,hi,hj,hk,si,sj,sk⟩ hs
    obtain ⟨m, hm, sm⟩ := (plane_on_row H (C.valid s)).mp hs
    have ht := H i j k hijk
    have p := plane_iff ht hn ((supp _).mpr hi) ((supp _).mpr hj) ((supp _).mpr hk)
    have q := plane_iff ht hm (sm _ si) (sm _ sj) (sm _ sk)
    exact hsr (C.unique s r fun u hu => (supp u).mp ((p _).mpr ((q _).mp (sm u hu))))
  · rintro ⟨hr, hn⟩
    let i := (B r).1
    let j := (B r).2.1
    let k := (B r).2.2.1
    let l := (B r).2.2.2
    have ht : distinct3 i j k := (C.valid r).1
    refine (exact_iff (i:=i) (j:=j) (k:=k) (l:=l) (H _ _ _ ht)).mpr ⟨hr,?_⟩
    intro u hi hj hk hl hu
    obtain ⟨s, hs⟩ := C.complete (i,j,k,u) ⟨ht,hi,hj,hk⟩
    have ne : s ≠ r := by
      intro e
      have m := (hs u).mpr (Or.inr (Or.inr (Or.inr rfl)))
      rw [e] at m
      exact m.elim hi (fun h => h.elim hj (fun t => t.elim hk hl))
    have sh : neighboring (B r) (B s) :=
      ⟨i,j,k,ht,Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr (Or.inl rfl)),
        (hs i).mpr (Or.inl rfl),(hs j).mpr (Or.inr (Or.inl rfl)),
        (hs k).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    apply hn s ne sh
    apply (plane_on_row H (C.valid s)).mpr
    refine ⟨normal (P i) (P j) (P k), H _ _ _ ht, ?_⟩
    intro v hv
    obtain ⟨hx,hy,hz⟩ := normal_orthogonal (P i) (P j) (P k)
    have m : v = i ∨ v = j ∨ v = k ∨ v = u := (hs v).mp hv
    rcases m with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
    · exact hu


end Circles.Space
end

-- From CirclesModel.lean
section
namespace Circles
abbrev Point (K : Type) := K × K
def Distinct {n : Nat} {A : Type} (x : Fin n → A) : Prop :=
  ∀ i j, x i = x j → i = j

def sum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sum (fun i => f i.succ)

noncomputable def bit (p : Prop) : Nat :=
  @ite Nat p (Classical.propDecidable p) 1 0

noncomputable def count {n : Nat} (p : Fin n → Prop) : Nat :=
  sum (fun i => bit (p i))
end Circles
end

-- From CirclesCount.lean
section
namespace Circles

variable {n m : Nat}

theorem bit_yes {p : Prop} (h : p) : bit p = 1 := by
  unfold bit
  exact if_pos h

theorem bit_no {p : Prop} (h : ¬p) : bit p = 0 := by
  unfold bit
  exact if_neg h

theorem bit_le_one (p : Prop) : bit p ≤ 1 := by
  by_cases h : p
  · rw [bit_yes h] <;> decide
  · rw [bit_no h] <;> decide

theorem sum_succ (f : Fin (n + 1) → Nat) : sum f = f 0 + sum (fun i => f i.succ) := rfl

theorem sum_const (n k : Nat) : sum (n := n) (fun _ => k) = k * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih, Nat.mul_succ, Nat.add_comm]

theorem sum_add (f g : Fin n → Nat) :
    sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum_succ f, sum_succ g,
        ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sum_mono {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sum f ≤ sum g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sum, sum_succ g]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem sum_eq {f g : Fin n → Nat} (h : ∀ i, f i = g i) : sum f = sum g :=
  congrArg sum (funext h)

theorem sum_mul (k : Nat) (f : Fin n → Nat) : sum (fun i => k * f i) = k * sum f := by
  induction n with
  | zero => exact (Nat.mul_zero _).symm
  | succ n ih =>
    rw [sum, sum_succ f, Nat.mul_add, ih (fun i => f i.succ)]

theorem sum_swap (f : Fin n → Fin m → Nat) :
    sum (fun i => sum (fun j => f i j)) = sum (fun j => sum (fun i => f i j)) := by
  induction n with
  | zero => exact (sum_const m 0).trans (Nat.zero_mul _) |>.symm
  | succ n ih =>
    rw [sum, ih (fun i => f i.succ)]
    exact (sum_add (fun j => f 0 j) (fun j => sum (fun i => f i.succ j))).symm

theorem count_eq {p q : Fin n → Prop} (h : ∀ i, p i ↔ q i) : count p = count q :=
  congrArg count (funext fun i => propext (h i))

theorem count_mono {p q : Fin n → Prop} (h : ∀ i, p i → q i) :
    count p ≤ count q := by
  apply sum_mono
  intro i
  change bit (p i) ≤ bit (q i)
  by_cases hi : p i
  · rw [bit_yes hi, bit_yes (h i hi)] <;> decide
  · rw [bit_no hi]; exact Nat.zero_le _

theorem count_all (p : Fin n → Prop) (h : ∀ i, p i) : count p = n := by
  unfold count
  rw [sum_eq (g := fun _ => 1) (fun i => bit_yes (h i)), sum_const, Nat.one_mul]

theorem count_empty (p : Fin n → Prop) (h : ∀ i, ¬ p i) : count p = 0 := by
  unfold count
  rw [sum_eq (g := fun _ => 0) (fun i => bit_no (h i)), sum_const, Nat.zero_mul]

theorem count_one (a : Fin n) : count (fun i => i = a) = 1 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.cases ?_ ?_ a
    · unfold count
      rw [sum, bit_yes (Eq.refl (0 : Fin (n+1)))]
      change 1 + count (fun i : Fin n => i.succ = 0) = 1
      rw [count_empty _ Fin.succ_ne_zero]
    · intro b
      unfold count
      rw [sum, bit_no (Ne.symm (Fin.succ_ne_zero b)), Nat.zero_add]
      exact (count_eq (p := fun i : Fin n => i.succ = b.succ)
        (q := fun i => i = b) (fun _ => Fin.succ_inj)).trans (ih b)

theorem count_at_most_one {p : Fin n → Prop}
    (h : ∀ i j, p i → p j → i = j) : count p ≤ 1 := by
  by_cases he : ∃ i, p i
  · obtain ⟨i, hi⟩ := he
    exact Nat.le_trans (count_mono (q := fun j => j = i) fun j hj => h j i hj hi)
      (Nat.le_of_eq (count_one i))
  · rw [count_empty p (fun i hi => he ⟨i, hi⟩)]
    decide

theorem count_erase (p : Fin n → Prop) (a : Fin n) (ha : p a) :
    count (fun i => i ≠ a ∧ p i) + 1 = count p := by
  rw [← count_one a]
  unfold count
  rw [← sum_add]
  apply sum_eq
  intro i
  by_cases e : i = a
  · subst i
    rw [bit_no (p := a ≠ a ∧ p a) (fun h => h.1 rfl),
        bit_yes (Eq.refl a), bit_yes ha]
  · rw [bit_no e, Nat.add_zero]
    exact congrArg bit (propext ⟨And.right, fun h => ⟨e,h⟩⟩)

theorem count_except (a : Fin n) : count (fun i => i ≠ a) + 1 = n := by
  have h := count_erase (fun _ => True) a trivial
  rw [count_all _ (fun _ => trivial)] at h
  rw [count_eq (q := fun i => i ≠ a ∧ True) (fun _ => ⟨fun e => ⟨e,trivial⟩, And.left⟩)]
  exact h

theorem sum_on {p : Fin n → Prop} {f : Fin n → Nat} (k : Nat)
    (h : ∀ i, p i → f i = k) (z : ∀ i, ¬ p i → f i = 0) :
    sum f = k * count p := by
  unfold count
  rw [← sum_mul]
  apply sum_eq
  intro i
  by_cases hi : p i
  · rw [h i hi, bit_yes hi, Nat.mul_one]
  · rw [z i hi, bit_no hi, Nat.mul_zero]

theorem sum_le_on {p : Fin n → Prop} {f : Fin n → Nat} (k : Nat)
    (h : ∀ i, p i → f i ≤ k) (z : ∀ i, ¬ p i → f i = 0) :
    sum f ≤ k * count p := by
  unfold count
  rw [← sum_mul]
  apply sum_mono
  intro i
  by_cases hi : p i
  · rw [bit_yes hi, Nat.mul_one]; exact h i hi
  · rw [z i hi, bit_no hi, Nat.mul_zero] <;> decide

theorem sum_count_swap (r : Fin n → Fin m → Prop) :
    sum (fun i => count (fun j => r i j)) = sum (fun j => count (fun i => r i j)) :=
  sum_swap (fun i j => bit (r i j))
end Circles
end

-- From compatEvents.lean
section
namespace Circles.Events
variable {n : Nat}
def single (near : Fin n → Fin n → Prop) (P : Fin n → Prop) (i : Fin n) :=
  P i ∧ ∀ j, j ≠ i → near i j → ¬P j

noncomputable def score (near : Fin n → Fin n → Prop) (P : Fin n → Prop) :=
  count (single near P)
end Circles.Events
end

-- From searchRows.lean
section
namespace Circles.Space
open Lean.Grind

variable {n : Nat}
def rows (n : Nat) : List (Block (Fin n)) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i < j).flatMap fun j =>
      ((List.finRange n).filter fun k => j < k).flatMap fun k =>
        ((List.finRange n).filter fun l => k < l).map fun l => (i,j,k,l)

def ordered (q : Block (Fin n)) : Prop :=
  q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2

theorem rows_mem (q : Block (Fin n)) : q ∈ rows n ↔ ordered q := by
  rcases q with ⟨i,j,k,l⟩
  simp [rows,ordered,List.mem_flatMap,List.mem_filter,List.mem_map] <;>
    exact ⟨by grind, fun ⟨u,v,w⟩ => ⟨i,j,u,k,v,l,w,rfl,rfl,rfl,rfl⟩⟩

theorem rows_nodup (n : Nat) : (rows n).Nodup := by
  have hg := List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)
  rw [List.nodup_iff_pairwise_ne,rows,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_flatMap]
      constructor
      · intro k _
        rw [List.pairwise_map, List.pairwise_filter]
        exact hg.imp (by intros; grind)
      · rw [List.pairwise_filter]
        refine hg.imp ?_
        intro k l h _ _ a ha b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        grind
    · rw [List.pairwise_filter]
      refine hg.imp ?_
      intro j k h _ _ a ha b hb
      obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      grind
  · refine hg.imp ?_
    intro i j h a ha b hb
    obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    grind

theorem ordered_distinct {q : Block (Fin n)} (h : ordered q) : distinct4 q := by
  unfold ordered at h
  unfold distinct4 distinct3
  omega

theorem same_sorted {p q : Block (Fin n)} (hp : ordered p) (hq : ordered q)
    (h : ∀ u, member u p → member u q) : p = q := by
  have h1 := h p.1 (Or.inl rfl)
  have h2 := h p.2.1 (Or.inr (Or.inl rfl))
  have h3 := h p.2.2.1 (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := h p.2.2.2 (Or.inr (Or.inr (Or.inr rfl)))
  unfold ordered at hp hq
  unfold member at h1 h2 h3 h4
  grind

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem rows_length : (rows 13).length = 715 := by decide

def row (r : Fin 715) : Block (Fin 13) :=
  (rows 13).get (Fin.cast rows_length.symm r)

/- Two sorted two-element lists merge into a canonical row. -/
theorem merge {i j k l : Fin n} (hi : i < j) (hk : k < l) (h : distinct4 (i,j,k,l)) :
    ∃ s : Block (Fin n), ordered s ∧ ∀ u, member u s ↔ member u (i,j,k,l) := by
  simp only [distinct4,distinct3] at h
  by_cases h0 : i < k
  · by_cases h1 : j < k
    · exact ⟨(i,j,k,l), ⟨hi,h1,hk⟩,fun _ => Iff.rfl⟩
    · by_cases h2 : j < l
      · exact ⟨(i,k,j,l), by simp only [ordered]; omega, by simp only [member]; grind⟩
      · exact ⟨(i,k,l,j), by simp only [ordered]; omega, by simp only [member]; grind⟩
  · by_cases h1 : l < i
    · exact ⟨(k,l,i,j), ⟨hk,h1,hi⟩, by simp only [member]; grind⟩
    · by_cases h2 : j < l
      · exact ⟨(k,i,j,l), by simp only [ordered]; omega, by simp only [member]; grind⟩
      · exact ⟨(k,i,l,j), by simp only [ordered]; omega, by simp only [member]; grind⟩

theorem some_sorted (q : Block (Fin n)) (h : distinct4 q) :
    ∃ s : Block (Fin n), ordered s ∧ ∀ u, member u s ↔ member u q := by
  rcases q with ⟨i,j,k,l⟩
  simp only [distinct4,distinct3] at h
  by_cases h1 : i < j
  · by_cases h2 : k < l
    · exact merge h1 h2 h
    · obtain ⟨s,hs,mem⟩ := merge h1 (show l < k by omega)
        (by simp only [distinct4,distinct3]; omega)
      exact ⟨s,hs, fun u => (mem u).trans (by simp only [member]; grind)⟩
  · by_cases h2 : k < l
    · obtain ⟨s,hs,mem⟩ := merge (show j < i by omega) h2
        (by simp only [distinct4,distinct3]; omega)
      exact ⟨s,hs, fun u => (mem u).trans (by simp only [member]; grind)⟩
    · obtain ⟨s,hs,mem⟩ := merge (show j < i by omega) (show l < k by omega)
        (by simp only [distinct4,distinct3]; omega)
      exact ⟨s,hs, fun u => (mem u).trans (by simp only [member]; grind)⟩

theorem row_ordered (r : Fin 715) : ordered (row r) :=
  (rows_mem _).mp (List.get_mem _ _)

theorem nodup_get {α : Type} {l : List α} (h : l.Nodup)
    {i j : Fin l.length} (he : l.get i = l.get j) : i = j := by
  have hp := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp h)
  have hp' : i.val < j.val → False := fun lt => hp _ _ i.isLt j.isLt lt he
  have hp'' : j.val < i.val → False := fun lt => hp _ _ j.isLt i.isLt lt he.symm
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt hp'') (Nat.le_of_not_gt hp'))

theorem cast_inj {u v : Nat} (eq : u = v) {i j : Fin u}
    (he : Fin.cast eq i = Fin.cast eq j) : i = j := by cases eq; exact he

theorem row_census : Census row := by
  constructor
  · exact fun r => ordered_distinct (row_ordered r)
  · intro q h
    obtain ⟨s,hs,mem⟩ := some_sorted q h
    obtain ⟨r,hr⟩ := List.get_of_mem ((rows_mem _).mpr hs)
    refine ⟨Fin.cast rows_length r,?_⟩
    have got : row (Fin.cast rows_length r) = s := by
      unfold row
      rw [Fin.cast_cast]
      exact hr
    rw [got]
    exact mem
  · intro r s h
    have he := same_sorted (row_ordered r) (row_ordered s) h
    unfold row at he
    have e := nodup_get (rows_nodup 13) he
    exact cast_inj rows_length.symm e

def near (r s : Fin 715) : Prop := neighboring (row r) (row s)
theorem exact715 {K : Type} [Lean.Grind.Field K] (P : Fin 13 → Vec K) (H : noLines P) :
    (fun r => exactRow P (row r)) = Events.single near (fun r => zeroRow P (row r)) :=
  funext fun r => propext (isolated_iff row_census H r)

theorem count715 {K : Type} [Lean.Grind.Field K] (P : Fin 13 → Vec K) (H : noLines P) :
    count (fun r => exactRow P (row r)) = Events.score near (fun r => zeroRow P (row r)) := by
  rw [exact715 P H]
  rfl

end Circles.Space
end

-- From searchLift.lean
section
namespace Circles.Space
variable {N : Nat}
private theorem extract {p : Fin N → Prop} {r : Nat} (hp : count p = r+1) :
    ∃ i, p i ∧ count (fun u => u ≠ i ∧ p u) = r := by
  by_cases h : ∃ i, p i
  · obtain ⟨i,hi⟩ := h
    have hi' := count_erase p i hi
    exact ⟨i,hi,by omega⟩
  · have := count_empty p fun i hi => h ⟨i,hi⟩
    omega

theorem support_four {p : Fin N → Prop} (hp : count p = 4) :
    ∃ q : Block (Fin N), distinct4 q ∧ ∀ u, p u ↔ member u q := by
  obtain ⟨i,hi,ti⟩ := extract hp
  obtain ⟨j,hj,tj⟩ := extract ti
  obtain ⟨k,hk,tk⟩ := extract tj
  obtain ⟨l,hl,tl⟩ := extract tk
  refine ⟨(i,j,k,l),by simp only [distinct4,distinct3]; grind, ?_⟩
  intro u
  simp only [member]
  constructor
  · intro hu
    by_cases h : u ≠ l ∧ u ≠ k ∧ u ≠ j ∧ u ≠ i ∧ p u
    · have := count_erase (fun v => v ≠ l ∧ v ≠ k ∧ v ≠ j ∧ v ≠ i ∧ p v) u h
      omega
    · grind
  · grind
end Circles.Space
end

-- From classify.lean
section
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
  all_goals
    constructor
    · rintro ⟨a,b,hab,c,hbc,rfl,rfl,rfl⟩
      exact ⟨hab,hbc⟩
    · rintro ⟨h1,h2⟩
      exact ⟨i,j,h1,k,h2,rfl,rfl,rfl⟩
end Classify.Twelve

theorem List.Nodup.circle_getElem_inj {α : Type} {i j : Nat} {xs : List α}
    (h : xs.Nodup) {hi : i < xs.length} {hj : j < xs.length} :
    xs[i] = xs[j] ↔ i = j := by
  constructor
  · intro he
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim ((List.pairwise_iff_getElem.mp h i j hi hj hlt) he)
    · exact heq
    · exact False.elim ((List.pairwise_iff_getElem.mp h j i hj hi hgt) he.symm)
  · intro heq
    subst j
    rfl
end

-- From orchard.lean
section
namespace Orchard
abbrev V := Fin 12
abbrev Triple := V × V × V
abbrev Row := V × V × V × V × V
end Orchard
end

-- From orchardClassified.lean
section
namespace Orchard
def Appears (xs : List Triple) (a b c : V) : Prop :=
  (a,b,c) ∈ xs ∨ (b,a,c) ∈ xs ∨ (a,c,b) ∈ xs ∨
  (c,a,b) ∈ xs ∨ (b,c,a) ∈ xs ∨ (c,b,a) ∈ xs
end Orchard
end

-- From CirclesOrientation.lean
section
namespace Circles.Orientation
open Classify.Twelve
variable {n m : Nat}
noncomputable def test (p : Prop) : Bool := @decide p (Classical.propDecidable p)
theorem test_iff (p : Prop) : test p = true ↔ p := by
  unfold test; exact @decide_eq_true_iff p (Classical.propDecidable p)

noncomputable def indices (p : Fin n → Prop) : List (Fin n) :=
  (List.finRange n).filter (fun i => test (p i))

theorem mem_indices {p : Fin n → Prop} {i : Fin n} : i ∈ indices p ↔ p i := by
  simp [indices,List.mem_finRange,test_iff]

theorem nodup_indices (p : Fin n → Prop) : (indices p).Nodup :=
  (List.nodup_finRange n).filter _

theorem indices_count (p : Fin n → Prop) : (indices p).length = count p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : count p = bit (p 0) + count (fun i => p i.succ) := rfl
    rw [h, ← ih]
    unfold indices
    rw [List.finRange_succ, List.filter_cons, List.filter_map]
    by_cases e : p 0
    · rw [if_pos ((test_iff _).mpr e), List.length_cons, List.length_map, bit_yes e, Nat.add_comm]
      rfl
    · rw [if_neg (fun ht => e ((test_iff _).mp ht)), List.length_map, bit_no e, Nat.zero_add]
      rfl

/- Labels are a bijection to exactly the selected twelve points. -/
structure Label (p : Fin n → Prop) where
  index : V → Fin n
  inj : Distinct index
  mem : ∀ i, p (index i)
  onto : ∀ a, p a → ∃ i, index i = a

theorem label_exists {p : Fin n → Prop} (hp : count p = 12) : Nonempty (Label p) := by
  have h := (indices_count p).trans hp
  let f (i : V) := (indices p).get (i.cast h.symm)
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i j he
    unfold f at he
    rw [List.get_eq_getElem, List.get_eq_getElem, List.Nodup.circle_getElem_inj (nodup_indices p)] at he
    exact Fin.ext he
  · intro i
    exact mem_indices.mp (List.get_mem _ _)
  · intro a ha
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (mem_indices.mpr ha)
    exact ⟨i.cast h, hi⟩

theorem Label.count_reindex {p : Fin n → Prop} (e : Label p) (r : Fin n → Prop) :
    count (fun i => r (e.index i)) = count (fun a => p a ∧ r a) := by
  let L := indices (fun i => r (e.index i))
  have hn : (L.map e.index).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} hne he => hne (e.inj i j he))
      (nodup_indices _))
  have h : (L.map e.index).Perm (indices (fun a => p a ∧ r a)) := by
    apply (List.perm_ext_iff_of_nodup hn (nodup_indices _)).mpr
    intro a
    rw [List.mem_map, mem_indices]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨e.mem i,(mem_indices (p := fun i => r (e.index i))).mp hi⟩
    · rintro ⟨hp,hr⟩
      obtain ⟨i,rfl⟩ := e.onto _ hp
      exact ⟨i,mem_indices.mpr hr,rfl⟩
  have hh := h.length_eq
  rw [List.length_map] at hh
  exact (indices_count _).symm.trans (hh.trans (indices_count _))

def marked (t : Triple) (i : V) := i = t.1 ∨ i = t.2.1 ∨ i = t.2.2

theorem triple_exists (r : V → Prop) (h : count r = 3) :
    ∃ t : Triple, t ∈ blocks ∧ ∀ i, r i ↔ marked t i := by
  have hl := (indices_count r).trans h
  have hp : (indices r).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have ht : ∃ a b c, indices r = [a,b,c] := by
    generalize indices r = L at hl ⊢
    cases L with
    | nil => simp at hl
    | cons a as =>
      cases as with
      | nil => simp at hl
      | cons b bs =>
        cases bs with
        | nil => simp at hl
        | cons c cs =>
          cases cs with
          | nil => exact ⟨a,b,c,rfl⟩
          | cons => simp at hl
  obtain ⟨a,b,c,he⟩ := ht
  rw [he] at hp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
  refine ⟨(a,b,c), (mem_blocks _ _ _).mpr ⟨hp.1 b (Or.inl rfl), hp.2.1 c rfl⟩,?_⟩
  intro i
  rw [← mem_indices (p := r) (i := i), he]
  simp [marked]

end Circles.Orientation

namespace Circles.Orientation
open Classify.Twelve
variable {n m : Nat}

theorem block_info {t : Triple} (ht : t ∈ blocks) :
    (sides t).Nodup ∧ ∀ e ∈ sides t, e.1 ≠ e.2 ∧ marked t e.1 ∧ marked t e.2 := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ha,hb⟩ := (mem_blocks _ _ _).mp ht
  have hab := Fin.ne_of_lt ha
  have hbc := Fin.ne_of_lt hb
  have hac := Fin.ne_of_lt (Fin.lt_trans ha hb)
  constructor
  · simp [sides,hab,hbc]
  · intro e he
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [marked,hab,hbc,hac]
end Circles.Orientation
end

-- From searchFull.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space
open Lean.Grind


/- A row has exactly four labels, even before testing its determinant. -/
theorem row_four (r : Fin 715) : count (fun i => member i (row r)) = 4 := by
  have h := row_census.valid r
  generalize row r = q at *
  rcases q with ⟨i,j,k,l⟩
  simp only [distinct4, distinct3] at h
  have basic (t : Fin 13) : bit (member t (i,j,k,l)) =
      bit (t=i) + bit (t=j) + bit (t=k) + bit (t=l) := by
    by_cases hi : t = i
    · subst t
      rw [bit_yes (p:=member i (i,j,k,l)) (Or.inl rfl),bit_yes rfl,
        bit_no h.1.1,bit_no h.1.2.1,bit_no (Ne.symm h.2.1)]
    by_cases hj : t = j
    · subst t
      rw [bit_yes (p:=member j (i,j,k,l)) (Or.inr (Or.inl rfl)),bit_no hi,bit_yes rfl,
        bit_no h.1.2.2,bit_no (Ne.symm h.2.2.1)]
    by_cases hk : t = k
    · subst t
      rw [bit_yes (p:=member k (i,j,k,l)) (Or.inr (Or.inr (Or.inl rfl))),
        bit_no hi,bit_no hj,bit_yes rfl,bit_no (Ne.symm h.2.2.2)]
    by_cases hl : t = l
    · subst t
      rw [bit_yes (p:=member l (i,j,k,l)) (Or.inr (Or.inr (Or.inr rfl))),
        bit_no hi,bit_no hj,bit_no hk,bit_yes rfl]
    rw [bit_no (p:=member t (i,j,k,l)) (by simp only [member]; grind),
      bit_no hi,bit_no hj,bit_no hk,bit_no hl]
  unfold count
  rw [sum_eq basic, sum_add (fun t => bit (t=i)+bit (t=j)+bit (t=k)) (fun t => bit (t=l)),
    sum_add (fun t => bit (t=i)+bit (t=j)) (fun t => bit (t=k)),
    sum_add (fun t => bit (t=i)) (fun t => bit (t=j))]
  change count (fun t => t=i) + count (fun t => t=j) + count (fun t => t=k) +
    count (fun t => t=l) = 4
  rw [count_one,count_one,count_one,count_one]

variable {K : Type} [Lean.Grind.Field K]

noncomputable def planes (P : Fin 13 → Vec K) : Nat :=
  Events.score near (fun r => zeroRow P (row r))

noncomputable def valence (P : Fin 13 → Vec K) (a : Fin 13) : Nat :=
  count (fun r => member a (row r) ∧ Events.single near (fun s => zeroRow P (row s)) r)
def High (P : Fin 13 → Vec K) (i : Fin 13) :=
  valence P i = 18 ∨ valence P i = 19
end Circles.Space
end

-- From searchPerm.lean
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space
open Lean.Grind

/- Count objects once using any bijective relation, with a predicate on each
    side. There is no assumption of a fixed canonical ordering. -/
theorem match_count {n m : Nat} (L : Fin n → Prop) (R : Fin m → Prop)
    (M : Fin n → Fin m → Prop)
    (left : ∀ i, L i → ∃ j, M i j)
    (right : ∀ j, R j → ∃ i, M i j)
    (uniqL : ∀ i i' j, M i j → M i' j → i = i')
    (uniqR : ∀ i j j', M i j → M i j' → j = j')
    (pred : ∀ i j, M i j → (L i ↔ R j)) : count L = count R := by
  let B (i : Fin n) (j : Fin m) := L i ∧ M i j
  have l (i : Fin n) : bit (L i) = count (B i) := by
    by_cases h : L i
    · obtain ⟨j,hj⟩ := left i h
      rw [bit_yes h, ← count_one j]
      exact count_eq fun t =>
        ⟨fun e => e.symm ▸ (show B i j from ⟨h,hj⟩), fun ht => uniqR i _ _ ht.2 hj⟩
    · rw [bit_no h, count_empty (B i) (fun _ he => h he.1)]
  have r (j : Fin m) : count (fun i => B i j) = bit (R j) := by
    by_cases h : R j
    · obtain ⟨i,hi⟩ := right j h
      rw [bit_yes h, ← count_one i]
      exact count_eq fun u =>
        ⟨fun hu => uniqL _ _ j hu.2 hi, fun e => e.symm ▸
          (show B i j from ⟨(pred i j hi).mpr h,hi⟩)⟩
    · rw [bit_no h, count_empty (fun i => B i j)
        (fun i he => h ((pred i j he.2).mp he.1))]
  exact (sum_eq l).trans ((sum_count_swap B).trans (sum_eq r))

abbrev Idx := Fin 13
abbrev Cell := Fin 715
structure LabelMap (f : Idx → Idx) : Prop where
  inj : Distinct f
  onto : ∀ j, ∃ i, f i = j

def mapsRow (f : Idx → Idx) (r s : Cell) := ∀ i, member i (row r) ↔ member (f i) (row s)
def mapBlock (f : Idx → Idx) (q : Block Idx) := (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)
variable {f : Idx → Idx}

theorem LabelMap.eq (h : LabelMap f) (i j) : f i = f j ↔ i = j :=
  ⟨h.inj i j,congrArg f⟩

theorem LabelMap.map_valid (h : LabelMap f) {q : Block Idx}
    (hq : distinct4 q) : distinct4 (mapBlock f q) := by
  simp only [mapBlock,distinct4,distinct3,Ne,h.eq]
  exact hq

theorem LabelMap.mem (h : LabelMap f) (i : Idx) (q : Block Idx) :
    member (f i) (mapBlock f q) ↔ member i q := by
  simp only [member,mapBlock,h.eq]

theorem LabelMap.row_to (h : LabelMap f) (r : Cell) : ∃ s, mapsRow f r s := by
  obtain ⟨s,hs⟩ := row_census.complete _ (h.map_valid (row_census.valid r))
  exact ⟨s,fun i => ((hs (f i)).trans (h.mem i _)).symm⟩

theorem LabelMap.row_from (h : LabelMap f) (s : Cell) : ∃ r, mapsRow f r s := by
  obtain ⟨i,hi⟩ := h.onto (row s).1
  obtain ⟨j,hj⟩ := h.onto (row s).2.1
  obtain ⟨k,hk⟩ := h.onto (row s).2.2.1
  obtain ⟨l,hl⟩ := h.onto (row s).2.2.2
  have ht : row s = mapBlock f (i,j,k,l) := by simp only [mapBlock,hi,hj,hk,hl]
  have hv := row_census.valid s
  rw [ht] at hv
  simp only [mapBlock,distinct4,distinct3,Ne,h.eq] at hv
  obtain ⟨r,hr⟩ := row_census.complete (i,j,k,l) hv
  exact ⟨r,fun t => by rw [ht, h.mem];exact hr t⟩

theorem LabelMap.unique_to (h : LabelMap f) (r s t : Cell)
    (hs : mapsRow f r s) (ht : mapsRow f r t) : s=t := by
  apply row_census.unique
  intro i hi
  obtain ⟨a,rfl⟩ := h.onto i
  exact (ht a).mp ((hs a).mpr hi)

theorem mapsRow.unique_from (r s t : Cell) (hr : mapsRow f r t)
    (hs : mapsRow f s t) : r=s :=
  row_census.unique _ _ (fun i hi => (hs i).mpr ((hr i).mp hi))

variable {K : Type} [Lean.Grind.Field K] {P Q : Idx → Vec K}
def det_map (P Q : Idx → Vec K) (f : Idx → Idx) : Prop :=
  ∀ i j k l, d4 (P i) (P j) (P k) (P l) = 0 ↔
    d4 (Q (f i)) (Q (f j)) (Q (f k)) (Q (f l)) = 0

theorem LabelMap.exact (h : LabelMap f) (p : noLines P) (q : noLines Q)
    (he : det_map P Q f) {r s : Cell} (hs : mapsRow f r s) :
    exactRow P (row r) ↔ exactRow Q (row s) := by
  let i := (row r).1
  let j := (row r).2.1
  let k := (row r).2.2.1
  let l := (row r).2.2.2
  have ht : distinct3 i j k := (row_census.valid r).1
  have hu : distinct3 (f i) (f j) (f k) := (h.map_valid (row_census.valid r)).1
  have perm : exactRow Q (mapBlock f (row r)) ↔ exactRow Q (row s) := by
    have hh (u : Idx) : member u (mapBlock f (row r)) ↔ member u (row s) := by
      obtain ⟨v,rfl⟩ := h.onto u
      exact (h.mem _ _).trans (hs v)
    constructor
    · rintro ⟨n,hn,e⟩
      exact ⟨n,hn,fun u => (e u).trans (hh u)⟩
    · rintro ⟨n,hn,e⟩
      exact ⟨n,hn,fun u => (e u).trans (hh u).symm⟩
  rw [← perm]
  change ExactPlane P i j k l ↔ ExactPlane Q (f i) (f j) (f k) (f l)
  rw [exact_iff (p i j k ht), exact_iff (q _ _ _ hu), he]
  apply and_congr_right
  intro _
  constructor
  · intro e v
    obtain ⟨u,rfl⟩ := h.onto v
    simp only [Ne,h.eq,← he i j k u]
    exact e u
  · intro e u
    have a := e (f u)
    simp only [Ne,h.eq,← he i j k u] at a
    exact a

theorem relabel (h : LabelMap f) (p : noLines P) (q : noLines Q)
    (he : det_map P Q f) :
    planes P = planes Q ∧ ∀ i, valence P i = valence Q (f i) := by
  unfold planes valence Events.score
  rw [← exact715 P p,← exact715 Q q]
  constructor
  · exact match_count _ _ (mapsRow f) (fun r _ => h.row_to r) (fun s _ => h.row_from s)
      mapsRow.unique_from h.unique_to (fun _ _ => h.exact p q he)
  · intro i
    exact match_count _ _ (mapsRow f) (fun r _ => h.row_to r) (fun s _ => h.row_from s)
      mapsRow.unique_from h.unique_to (fun _ _ e => and_congr (e i) (h.exact p q he e))


theorem permute_only (h : LabelMap f) (q : noLines Q) :
    planes (fun i => Q (f i)) = planes Q ∧
      ∀ i, valence (fun j => Q (f j)) i = valence Q (f i) := by
  have p : noLines (fun i => Q (f i)) := by
    intro i j k ht
    apply q
    simp only [distinct3,Ne,h.eq]
    exact ht
  exact relabel h p q (fun _ _ _ _ => Iff.rfl)

theorem same_mask (he : det_map P Q id) :
    planes P = planes Q ∧ ∀ i, valence P i = valence Q i := by
  have h : (fun r => zeroRow P (row r)) = (fun r => zeroRow Q (row r)) :=
    funext fun _ => propext (he _ _ _ _)
  unfold planes valence
  rw [h]
  exact ⟨rfl,fun _ => rfl⟩

end Circles.Space
end

-- From searchProject.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space
open Lean.Grind Classify.Twelve
abbrev Tri := Classify.Twelve.Triple
abbrev Slot := Fin 220

set_option maxRecDepth 4096 in
theorem triple_count : blocks.length = 220 := by decide

theorem triple_nodup : blocks.Nodup := by
  have hp := List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 12)
  rw [List.nodup_iff_pairwise_ne,blocks,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map,List.pairwise_filter]
      exact hp.imp (by intros; grind)
    · rw [List.pairwise_filter]
      refine hp.imp ?_
      intro j k h _ _ x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      grind
  · refine hp.imp ?_
    intro i j h x hx y hy
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    grind

def tri (t : Slot) : Tri := blocks.get (Fin.cast triple_count.symm t)

theorem tri_valid (t : Slot) :
    (tri t).1 < (tri t).2.1 ∧ (tri t).2.1 < (tri t).2.2 :=
  (mem_blocks _ _ _).mp (List.get_mem _ _)

theorem tri_unique (t u : Slot)
    (h : ∀ i, Orientation.marked (tri t) i ↔ Orientation.marked (tri u) i) : t = u := by
  have p := tri_valid t
  have q := tri_valid u
  have x := (h _).mp (Or.inl rfl)
  have y := (h _).mp (Or.inr (Or.inl rfl))
  have z := (h _).mp (Or.inr (Or.inr rfl))
  unfold Orientation.marked at x y z
  have eq : tri t = tri u := by grind
  unfold tri at eq
  exact cast_inj triple_count.symm (nodup_get triple_nodup eq)

abbrev Others (i : Idx) := Orientation.Label (fun j => j ≠ i)
variable {i : Idx}

/- Identification of a projected three-set with a four-set through i. -/
def around (e : Others i) (r : Cell) (t : Slot) : Prop :=
  member i (row r) ∧
    ∀ j, member (e.index j) (row r) ↔ Orientation.marked (tri t) j

theorem around_onto (e : Others i) (r : Cell) (h : member i (row r)) :
    ∃ t, around e r t := by
  have hc := e.count_reindex (fun j => member j (row r))
  have he := count_erase (fun j => member j (row r)) i h
  rw [row_four] at he
  have h3 : count (fun j => member (e.index j) (row r)) = 3 := by rw [hc]; omega
  obtain ⟨s,hs,m⟩ := Orientation.triple_exists _ h3
  obtain ⟨t,ht⟩ := List.get_of_mem hs
  have htr : tri (Fin.cast triple_count t) = s := by
    unfold tri
    rw [Fin.cast_cast]; exact ht
  exact ⟨_,h,by rw [htr]; exact m⟩

theorem around_from (e : Others i) (t : Slot) : ∃ r, around e r t := by
  let u := (tri t).1
  let v := (tri t).2.1
  let w := (tri t).2.2
  have ho : u < v ∧ v < w := tri_valid t
  have eq (j k) : e.index j = e.index k ↔ j=k := ⟨e.inj _ _,congrArg e.index⟩
  have ne (k) : e.index k ≠ i := e.mem k
  have valid : distinct4 (e.index u,e.index v,e.index w,i) := by
    simp only [distinct4,distinct3,Ne,eq]
    have h1 := ne u
    have h2 := ne v
    have h3 := ne w
    grind
  obtain ⟨r,hr⟩ := row_census.complete _ valid
  refine ⟨r,(hr i).mpr (Or.inr (Or.inr (Or.inr rfl))),?_⟩
  intro j
  rw [hr]
  simp only [member,Orientation.marked,eq,ne j,or_false]
  exact Iff.rfl

theorem around_unique (e : Others i) (r s : Cell) (t : Slot)
    (hr : around e r t) (hs : around e s t) : r=s := by
  apply row_census.unique
  intro j hj
  by_cases ij : j=i
  · exact ij.symm ▸ hs.1
  · obtain ⟨k,rfl⟩ := e.onto j ij
    exact (hs.2 k).mpr ((hr.2 k).mp hj)

theorem around_single (e : Others i) (r : Cell) (s t : Slot)
    (hs : around e r s) (ht : around e r t) : s=t :=
  tri_unique s t fun j => (hs.2 j).symm.trans (ht.2 j)

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K}

def exactLine (S : V → Triple K) (t : Slot) : Prop :=
  ∀ j, d3 (S (tri t).1) (S (tri t).2.1) (S j) = 0 ↔ Orientation.marked (tri t) j

def projects (P : Idx → Vec K) (e : Others i) (S : V → Triple K) : Prop :=
  ∀ u v w, d4 (P (e.index u)) (P (e.index v)) (P i) (P (e.index w)) = 0 ↔
    d3 (S u) (S v) (S w) = 0

theorem projected_iff (h : noLines P) {e : Others i} {S : V → Triple K}
    (hp : projects P e S) {r : Cell} {t : Slot} (m : around e r t) :
    exactRow P (row r) ↔ exactLine S t := by
  let u := (tri t).1
  let v := (tri t).2.1
  have hu : member (e.index u) (row r) := (m.2 u).mpr (Or.inl rfl)
  have hv : member (e.index v) (row r) := (m.2 v).mpr (Or.inr (Or.inl rfl))
  have huv : e.index u ≠ e.index v := fun he => Fin.ne_of_lt (tri_valid t).1 (e.inj _ _ he)
  have ht := h _ _ _ ⟨huv,e.mem u,e.mem v⟩
  constructor
  · rintro ⟨n,hn,supp⟩ j
    change ∀ a, dot4 n (P a) = 0 ↔ member a (row r) at supp
    have hvp := plane_iff ht hn ((supp _).mpr hu) ((supp _).mpr hv) ((supp _).mpr m.1)
    exact (hp u v j).symm.trans ((hvp _).symm.trans ((supp _).trans (m.2 j)))
  · intro he
    refine ⟨normal (P (e.index u)) (P (e.index v)) (P i),ht,?_⟩
    intro j
    by_cases hj : j=i
    · subst j
      exact ⟨fun _ => m.1,fun _ => (normal_orthogonal _ _ _).2.2⟩
    obtain ⟨k,rfl⟩ := e.onto j hj
    exact (hp u v k).trans ((he k).trans (m.2 k).symm)

theorem projected_count (h : noLines P) {e : Others i} {S : V → Triple K}
    (hp : projects P e S) : valence P i = count (exactLine S) := by
  unfold valence
  rw [← exact715 P h]
  apply match_count _ _ (around e)
  · exact fun r hr => around_onto e r hr.1
  · exact fun t _ => around_from e t
  · exact around_unique e
  · exact around_single e
  · intro r t m
    exact (and_iff_right m.1).trans (projected_iff h hp m)


theorem d4_swap34 (x y z w : Vec K) : d4 x y z w = -d4 x y w z := by
  simp only [d4,dot4,normal,d3,d2,dropA,dropB,dropX,dropY]
  grind

theorem project_a (e : Others i) (hi : P i = a) :
    projects P e (fun u => dropA (P (e.index u))) := by
  intro u v w
  rw [hi,d4_swap34,d4_a]
  grind

theorem project_b (e : Others i) (hi : P i = b) :
    projects P e (fun u => dropB (P (e.index u))) := by
  intro u v w
  rw [hi,d4_swap34,d4_b]
  grind

theorem count_a (h : noLines P) (e : Others i) (hi : P i = a) :
    valence P i = count (exactLine (fun u => dropA (P (e.index u)))) :=
  projected_count h (project_a e hi)

theorem count_b (h : noLines P) (e : Others i) (hi : P i = b) :
    valence P i = count (exactLine (fun u => dropB (P (e.index u)))) :=
  projected_count h (project_b e hi)

/- Projected points are distinct as projective points. -/
def separated (S : V → Triple K) : Prop :=
  ∀ u v, u ≠ v → ∃ w : Triple K, d3 (S u) (S v) w ≠ 0

theorem separated_a (h : noLines P) (e : Others i) (hi : P i = a) :
    separated (fun u => dropA (P (e.index u))) := by
  intro u v hv
  have hu : e.index u ≠ e.index v := fun he => hv (e.inj _ _ he)
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp (h _ _ _ ⟨hu,e.mem u,e.mem v⟩)
  rw [hi,d4_swap34,d4_a] at hw
  exact ⟨dropA w, by grind⟩

theorem separated_b (h : noLines P) (e : Others i) (hi : P i = b) :
    separated (fun u => dropB (P (e.index u))) := by
  intro u v hv
  have hu : e.index u ≠ e.index v := fun he => hv (e.inj _ _ he)
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp (h _ _ _ ⟨hu,e.mem u,e.mem v⟩)
  rw [hi,d4_swap34,d4_b] at hw
  exact ⟨dropB w, by grind⟩

end Circles.Space
end

-- From searchPacking.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space
open Lean.Grind Classify.Twelve Orientation

variable {K : Type} [Lean.Grind.Field K] {S : V → Triple K}

/- All exact projective lines on the twelve labels, in the packing convention. -/
noncomputable def allLines (S : V → Triple K) : List Tri :=
  (indices (exactLine S)).map tri

theorem allLines_length (S : V → Triple K) :
    (allLines S).length = count (exactLine S) :=
  (List.length_map _).trans (indices_count _)

theorem allLines_valid (S : V → Triple K) : allLines S ⊆ blocks := by
  intro q hq
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
  exact List.get_mem _ _

theorem allLines_complete (S : V → Triple K) (t : Slot) :
    tri t ∈ allLines S ↔ exactLine S t := by
  constructor
  · intro ht
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp ht
    have he : u=t := tri_unique u t (fun _ => by rw [eq])
    subst u
    exact mem_indices.mp hu
  · intro ht
    exact List.mem_map.mpr ⟨t,mem_indices.mpr ht,rfl⟩

theorem exchange (x y u v z w : Triple K) :
    d3 x y z * d3 u v w =
      d3 x y u * d3 z v w + d3 x y v * d3 u z w + d3 x y w * d3 u v z := by
  simp only [d3,d2]
  grind

theorem pairline (hs : separated S) {t : Slot} (ht : exactLine S t)
    {u v : V} (hne : u≠v) (hu : marked (tri t) u) (hv : marked (tri t) v) (z : V) :
    d3 (S u) (S v) (S z) = 0 ↔ marked (tri t) z := by
  have e (w : Triple K) := exchange (S (tri t).1) (S (tri t).2.1) (S u) (S v) (S z) w
  have a := (ht u).mpr hu
  have b := (ht v).mpr hv
  rw [← ht z]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := hs u v hne
    have g := e w
    grind
  · intro h
    obtain ⟨w,hw⟩ := hs _ _ (Fin.ne_of_lt (tri_valid t).1)
    have g := e w
    grind

theorem allLines_packing (hs : separated S) : Packing (allLines S) := by
  refine ⟨allLines_valid S,?_⟩
  unfold used
  rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  refine ⟨fun q hq => (block_info (allLines_valid S hq)).1,?_⟩
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (nodup_indices _)
  intro j k hj hk hne E hE F hF he
  subst F
  have i₁ := (block_info (show tri j ∈ blocks from List.get_mem _ _)).2 E hE
  have i₂ := (block_info (show tri k ∈ blocks from List.get_mem _ _)).2 E hF
  exact hne (tri_unique j k fun z =>
    (pairline hs (mem_indices.mp hj) i₁.1 i₁.2.1 i₁.2.2 z).symm.trans
    (pairline hs (mem_indices.mp hk) i₂.1 i₂.2.1 i₂.2.2 z))


/- All orderings of an appearing triple have the same three distinct labels. -/
theorem appears_slot {a b c : V} (h : _root_.Orchard.Appears (allLines S) a b c) :
    a ≠ b ∧ ∃ t, exactLine S t ∧
      ∀ v, marked (tri t) v ↔ v=a ∨ v=b ∨ v=c := by
  have hg {u v w : V} (h : (u,v,w) ∈ allLines S) :
      (u < v ∧ v < w) ∧ ∃ t, exactLine S t ∧ tri t = (u,v,w) := by
    obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    have q := tri_valid t
    rw [he] at q
    exact ⟨q,t,mem_indices.mp ht,he⟩
  rcases h with h|h|h|h|h|h <;>
    obtain ⟨q,t,ht,he⟩ := hg h <;>
    refine ⟨by grind,t,ht,?_⟩ <;>
    intro v <;> rw [he] <;> simp only [marked] <;> grind

def exactOn3 (S : V → Triple K) (T : List Tri) : Prop :=
  ∀ a b c, _root_.Orchard.Appears T a b c →
    ∀ i, d3 (S a) (S b) (S i) = 0 ↔ i=a ∨ i=b ∨ i=c

theorem allLines_exact (hs : separated S) : exactOn3 S (allLines S) := by
  intro a b c h z
  obtain ⟨hne,t,ht,hv⟩ := appears_slot h
  exact (pairline hs ht hne ((hv a).mpr (Or.inl rfl))
    ((hv b).mpr (Or.inr (Or.inl rfl))) z).trans (hv z)

theorem projected_packing {P : Idx → Vec K} {i : Idx} {e : Others i}
    (h : noLines P) (hp : projects P e S) (hs : separated S) :
    (allLines S).length = valence P i ∧ Packing (allLines S) ∧
      exactOn3 S (allLines S) ∧ (∀ t, tri t ∈ allLines S ↔ exactLine S t) :=
  ⟨(allLines_length S).trans (projected_count h hp).symm,
    allLines_packing hs, allLines_exact hs, allLines_complete S⟩

end Circles.Space
end

-- From exactNormalize.lean
section
/- SPDX-License-Identifier: MIT
   The determinant normalization used in compat_match.py. -/

namespace Circles.ExactNormalize
open Lean.Grind Circles.Space

abbrev V3 (K : Type) := K × K × K
abbrev Matrix3 (K : Type) := V3 K × V3 K × V3 K

variable {K : Type} [Lean.Grind.Field K]

def vol (a b c : V3 K) : K :=
  a.2.2 * (b.1*c.2.1 - b.2.1*c.1) -
  b.2.2 * (a.1*c.2.1 - a.2.1*c.1) +
  c.2.2 * (a.1*b.2.1 - a.2.1*b.1)

theorem vol_eq (p q r : V3 K) : vol p q r = d3 p q r := by
  simp only [vol,d3,d2]; grind

def det3 (m : Matrix3 K) : K := vol m.1 m.2.1 m.2.2

def dot3 (u v : V3 K) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def rep (m : Matrix3 K) (s : K) (v : V3 K) : V3 K :=
  (s * dot3 m.1 v, s * dot3 m.2.1 v, s * dot3 m.2.2 v)

theorem rep_vol (m : Matrix3 K) (x y z : V3 K) (i j k : K) :
    vol (rep m i x) (rep m j y) (rep m k z) =
      i*j*k*det3 m * vol x y z := by
  simp only [rep,dot3,det3,vol]
  grind

/- Row prior to setting either its first or its second entry to one. -/
def raw (r a b c p : V3 K) : V3 K :=
  (vol r p b * vol r c a, vol r p a * vol r c b, vol a b p)

def scalar (s : K) (v : V3 K) : V3 K := (s*v.1,s*v.2.1,s*v.2.2)

structure Frame (K : Type) where
  mat : Matrix3 K
  kr : K
  ka : K
  kb : K
  kc : K
  za : K
  zb : K
  zc : K

def Frame.valid (F : Frame K) : Prop :=
  det3 F.mat ≠ 0 ∧ F.kr ≠ 0 ∧ F.ka ≠ 0 ∧ F.kb ≠ 0 ∧ F.kc ≠ 0

def Frame.rawAt (F : Frame K) (k : K) (p : V3 K) : V3 K :=
  raw (rep F.mat F.kr (0,0,1)) (rep F.mat F.ka (1,0,F.za))
      (rep F.mat F.kb (0,1,F.zb)) (rep F.mat F.kc (1,1,F.zc))
      (rep F.mat k p)

def Frame.scale (F : Frame K) : K := -(F.kr*F.kr*F.kc*det3 F.mat)
def Frame.common (F : Frame K) (k : K) := F.scale * (F.ka*F.kb*k*det3 F.mat)
def Frame.height (F : Frame K) (p : V3 K) :=
  (p.2.2-F.za*p.1-F.zb*p.2.1)/F.scale

theorem Frame.scale_ne {F : Frame K} (h : F.valid) : F.scale ≠ 0 := by
  unfold Frame.valid at h
  unfold Frame.scale
  grind

theorem Frame.common_ne {F : Frame K} (h : F.valid) {k : K} (hk : k ≠ 0) :
    F.common k ≠ 0 := by
  have hs := Frame.scale_ne h
  unfold Frame.valid at h
  unfold Frame.common
  grind

theorem raw_formula (F : Frame K) (h : F.valid) (k : K) (p : V3 K) :
    F.rawAt k p = scalar (F.common k) (p.1,p.2.1,F.height p) := by
  have hh : F.height p * F.scale = p.2.2-F.za*p.1-F.zb*p.2.1 :=
    Lean.Grind.Field.div_mul_cancel (Frame.scale_ne h)
  simp only [Frame.rawAt, raw, rep_vol, scalar, Frame.common]
  simp only [vol]
  apply Prod.ext
  · unfold Frame.scale; grind
  apply Prod.ext
  · unfold Frame.scale; grind
  · grind

def pivot (first : Bool) (p : V3 K) := if first then p.1 else p.2.1

def normalize (first : Bool) (p : V3 K) : V3 K :=
  (p.1 / pivot first p, p.2.1 / pivot first p, p.2.2 / pivot first p)

theorem normalized_scalar (first : Bool) (p : V3 K)
    (hu : pivot first p = 1) {k : K} (hk : k ≠ 0) :
    pivot first (scalar k p) ≠ 0 ∧ normalize first (scalar k p) = p := by
  have h : pivot first (scalar k p) = k := by
    cases first <;> simp only [pivot,scalar] at * <;> grind
  refine ⟨by rw [h]; exact hk,?_⟩
  have hd (x : K) : k*x/k = x := by
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have := Lean.Grind.Field.mul_inv_cancel hk
    grind
  unfold normalize
  rw [h]
  simp only [scalar,hd]

theorem normalized (F : Frame K) (h : F.valid) (k : K) (hk : k ≠ 0)
    (first : Bool) (p : V3 K) (hu : pivot first p = 1) :
    pivot first (F.rawAt k p) ≠ 0 ∧
    normalize first (F.rawAt k p) = (p.1,p.2.1,F.height p) := by
  rw [raw_formula F h]
  apply normalized_scalar _ _ _ (Frame.common_ne h hk)
  exact hu

/- Assemble both projections. The independently chosen representatives of
    the first two bundles may refer to different points in the two views. -/
def joined (F G : Frame K) (k l : K) (first : Bool) (p : Vec K) : Vec K :=
  let u := normalize first (F.rawAt k (dropA p))
  let v := normalize first (G.rawAt l (dropB p))
  (u.1,u.2.1,u.2.2,v.2.2)

def shear (F G : Frame K) (p : Vec K) : Vec K :=
  (p.1,p.2.1,F.height (dropA p), G.height (dropB p))

theorem joined_eq {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {k l : K} (hk : k ≠ 0) (hl : l ≠ 0)
    (first : Bool) (p : Vec K) (hu : pivot first (dropA p) = 1) :
    joined F G k l first p = shear F G p := by
  unfold joined
  rw [(normalized F hf k hk first _ hu).2, (normalized G hg l hl first (dropB p) hu).2]
  rfl

theorem directions_eq {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {k l : K} (hk : k ≠ 0) (hl : l ≠ 0)
    (first : Bool) (p : Vec K) (hu : pivot first (dropA p) = 1) :
    let u := normalize first (F.rawAt k (dropA p))
    let v := normalize first (G.rawAt l (dropB p))
    (u.1,u.2.1) = (v.1,v.2.1) := by
  rw [(normalized F hf k hk first _ hu).2, (normalized G hg l hl first (dropB p) hu).2]
  rfl

theorem shear_det (F G : Frame K) (x y z t : Vec K) :
    d4 (shear F G x) (shear F G y) (shear F G z) (shear F G t) =
    F.scale⁻¹ * G.scale⁻¹ * d4 x y z t := by
  simp only [shear,Frame.height,Lean.Grind.Field.div_eq_mul_inv,
    d4,dot4,normal,d3,d2,dropX,dropY,dropA,dropB]
  grind

theorem shear_a {F G : Frame K} (hg : G.valid) :
    a = smul4 G.scale (shear F G a) := by
  have hne := Frame.scale_ne hg
  have hm := Lean.Grind.Field.mul_inv_cancel hne
  simp only [a,smul4,shear,Frame.height,dropA,dropB,Lean.Grind.Field.div_eq_mul_inv,Prod.mk.injEq]
  grind

theorem shear_b {F G : Frame K} (hf : F.valid) :
    b = smul4 F.scale (shear F G b) := by
  have hne := Frame.scale_ne hf
  have hm := Lean.Grind.Field.mul_inv_cancel hne
  simp only [b,smul4,shear,Frame.height,dropA,dropB,Lean.Grind.Field.div_eq_mul_inv,Prod.mk.injEq]
  grind

/- Nonzero clearing of denominators is allowed separately in each output row.
    The two anchor rows are kept as coordinate vectors. -/
def ValidRow (F G : Frame K) (p q : Vec K) : Prop :=
  (p = a ∧ q = a) ∨ (p = b ∧ q = b) ∨
  ∃ (k l s : K) (first : Bool), k ≠ 0 ∧ l ≠ 0 ∧ s ≠ 0 ∧
    pivot first (dropA p) = 1 ∧ q = smul4 s (joined F G k l first p)

theorem row_scale {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {p q : Vec K} (h : ValidRow F G p q) :
    ∃ s, s ≠ 0 ∧ q = smul4 s (shear F G p) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨k,l,s,t,hk,hl,hs,hp,rfl⟩
  · exact ⟨G.scale, Frame.scale_ne hg, shear_a hg⟩
  · exact ⟨F.scale, Frame.scale_ne hf, shear_b hf⟩
  · exact ⟨s,hs,by rw [joined_eq hf hg hk hl t p hp]⟩

theorem smul_det (i j k l : K) (x y z t : Vec K) :
    d4 (smul4 i x) (smul4 j y) (smul4 k z) (smul4 l t) =
    i*j*k*l*d4 x y z t := by
  simp only [smul4,d4,dot4,normal,d3,d2,dropX,dropY,dropA,dropB]
  grind

theorem det_iff {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {x y z t X Y Z T : Vec K}
    (hx : ValidRow F G x X) (hy : ValidRow F G y Y)
    (hz : ValidRow F G z Z) (ht : ValidRow F G t T) :
    d4 X Y Z T = 0 ↔ d4 x y z t = 0 := by
  obtain ⟨i,hi,rfl⟩ := row_scale hf hg hx
  obtain ⟨j,hj,rfl⟩ := row_scale hf hg hy
  obtain ⟨k,hk,rfl⟩ := row_scale hf hg hz
  obtain ⟨l,hl,rfl⟩ := row_scale hf hg ht
  have hfi := Lean.Grind.Field.mul_inv_cancel (Frame.scale_ne hf)
  have hgi := Lean.Grind.Field.mul_inv_cancel (Frame.scale_ne hg)
  rw [smul_det, shear_det]
  grind

theorem noncollinear {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {x y z X Y Z : Vec K} (hx : ValidRow F G x X) (hy : ValidRow F G y Y)
    (hz : ValidRow F G z Z) (h : NoThree x y z) : NoThree X Y Z := by
  obtain ⟨i,hi,rfl⟩ := row_scale hf hg hx
  obtain ⟨j,hj,rfl⟩ := row_scale hf hg hy
  obtain ⟨k,hk,rfl⟩ := row_scale hf hg hz
  have hfi := Lean.Grind.Field.mul_inv_cancel (Frame.scale_ne hf)
  have hgi := Lean.Grind.Field.mul_inv_cancel (Frame.scale_ne hg)
  obtain ⟨t,ht⟩ := (noThree_iff _ _ _).mp h
  apply (noThree_iff _ _ _).mpr
  refine ⟨smul4 1 (shear F G t),?_⟩
  rw [smul_det, shear_det]
  grind

/- The two normalized projections retain *every* exact four-point plane.
    One pair of frames is shared across all rows. -/
theorem exact_equiv {ι : Type} {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {P Q : ι → Vec K} (rows : ∀ i, ValidRow F G (P i) (Q i))
    {i j k l : ι} (h : NoThree (P i) (P j) (P k)) :
    ExactPlane Q i j k l ↔ ExactPlane P i j k l := by
  have hn := noncollinear hf hg (rows i) (rows j) (rows k) h
  have hz := fun t => det_iff hf hg (rows i) (rows j) (rows k) (rows t)
  rw [exact_iff hn,exact_iff h]
  simp only [hz,Ne]

end Circles.ExactNormalize
end

-- From TwoCenters.lean
section
/- SPDX-License-Identifier: MIT
A change of coordinates for two centers in projective three-space.
No Euclidean signature, convexity or ordering is assumed. -/

namespace Circles.TwoCenters
open Lean.Grind Circles.Space
variable {K : Type} [Lean.Grind.Field K]

def mix (x y z w p : Vec K) : Vec K :=
  (x.1*p.1 + y.1*p.2.1 + z.1*p.2.2.1 + w.1*p.2.2.2,
   x.2.1*p.1 + y.2.1*p.2.1 + z.2.1*p.2.2.1 + w.2.1*p.2.2.2,
   x.2.2.1*p.1 + y.2.2.1*p.2.1 + z.2.2.1*p.2.2.1 + w.2.2.1*p.2.2.2,
   x.2.2.2*p.1 + y.2.2.2*p.2.1 + z.2.2.2*p.2.2.1 + w.2.2.2*p.2.2.2)

def cramer (x y z w p : Vec K) : Vec K :=
  (d4 p y z w, d4 x p z w, d4 x y p w, d4 x y z p)

theorem recover (x y z w p : Vec K) :
    mix x y z w (cramer x y z w p) = smul4 (d4 x y z w) p := by
  simp only [mix,cramer,smul4,d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY,
             Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> grind

theorem left (x y z w p u v r : Vec K) :
    d4 (mix x y z w p) u v r =
    p.1 * d4 x u v r + p.2.1 * d4 y u v r +
    p.2.2.1 * d4 z u v r + p.2.2.2 * d4 w u v r := by
  simp only [mix,d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
  grind

theorem rot (x y z w : Vec K) : d4 x y z w = -d4 y z w x := by
  simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
  grind

theorem second (x y z w p u v r : Vec K) :
    d4 u (mix x y z w p) v r =
    p.1 * d4 u x v r + p.2.1 * d4 u y v r +
    p.2.2.1 * d4 u z v r + p.2.2.2 * d4 u w v r := by
  rw [rot, left, rot u x, rot u y, rot u z, rot u w]
  grind

theorem third (x y z w p u v r : Vec K) :
    d4 u v (mix x y z w p) r =
    p.1 * d4 u v x r + p.2.1 * d4 u v y r +
    p.2.2.1 * d4 u v z r + p.2.2.2 * d4 u v w r := by
  rw [rot, second, rot u v x, rot u v y, rot u v z, rot u v w]
  grind

theorem last (x y z w p u v r : Vec K) :
    d4 u v r (mix x y z w p) =
    p.1 * d4 u v r x + p.2.1 * d4 u v r y +
    p.2.2.1 * d4 u v r z + p.2.2.2 * d4 u v r w := by
  rw [rot, third, rot u v r x, rot u v r y, rot u v r z, rot u v r w]
  grind

theorem d4_repeat (x y z : Vec K) :
    d4 x x y z = 0 ∧ d4 x y x z = 0 ∧ d4 x y z x = 0 ∧
    d4 x y y z = 0 ∧ d4 x y z y = 0 ∧ d4 x y z z = 0 := by
  simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
  grind

private theorem with_x (x y z w p q r : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) x =
    d4 x y z w * d4 p q r (1,0,0,0) := by
  have signs : d4 y z w x = -d4 x y z w ∧
      d4 y w z x = d4 x y z w ∧
      d4 z y w x = d4 x y z w ∧
      d4 z w y x = -d4 x y z w ∧
      d4 w y z x = -d4 x y z w ∧
      d4 w z y x = d4 x y z w := by
    simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
    grind
  have coord : d4 p q r (1,0,0,0) = -d3 (dropX p) (dropX q) (dropX r) := by
    simp only [d4,normal,dot4]
    grind
  rw [coord]
  simp only [left,second,third,d4_repeat,signs,d3,d2,dropX]
  grind

private theorem with_y (x y z w p q r : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) y =
    d4 x y z w * d4 p q r (0,1,0,0) := by
  have signs : d4 x z w y = d4 x y z w ∧
      d4 x w z y = -d4 x y z w ∧
      d4 z x w y = -d4 x y z w ∧
      d4 z w x y = d4 x y z w ∧
      d4 w x z y = d4 x y z w ∧
      d4 w z x y = -d4 x y z w := by
    simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
    grind
  have coord : d4 p q r (0,1,0,0) = d3 (dropY p) (dropY q) (dropY r) := by
    simp only [d4,normal,dot4]
    grind
  rw [coord]
  simp only [left,second,third,d4_repeat,signs,d3,d2,dropY]
  grind

private theorem with_z (x y z w p q r : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) z =
    d4 x y z w * d4 p q r b := by
  have signs : d4 x y w z = -d4 x y z w ∧
      d4 x w y z = d4 x y z w ∧
      d4 y x w z = d4 x y z w ∧
      d4 y w x z = -d4 x y z w ∧
      d4 w x y z = -d4 x y z w ∧
      d4 w y x z = d4 x y z w := by
    simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
    grind
  have coord : d4 p q r b = -d3 (dropB p) (dropB q) (dropB r) := by
    simp only [d4,normal,dot4,b]
    grind
  rw [coord]
  simp only [left,second,third,d4_repeat,signs,d3,d2,dropB]
  grind

private theorem with_w (x y z w p q r : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) w =
    d4 x y z w * d4 p q r a := by
  have signs : d4 x z y w = -d4 x y z w ∧
      d4 y x z w = -d4 x y z w ∧
      d4 y z x w = d4 x y z w ∧
      d4 z x y w = d4 x y z w ∧
      d4 z y x w = -d4 x y z w := by
    simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
    grind
  have coord : d4 p q r a = d3 (dropA p) (dropA q) (dropA r) := by
    simp only [d4,normal,dot4,a]
    grind
  rw [coord]
  simp only [left,second,third,d4_repeat,signs,d3,d2,dropA]
  grind

theorem mix_det (x y z w p q r s : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) (mix x y z w s) =
    d4 x y z w * d4 p q r s := by
  rw [last, with_x, with_y, with_z, with_w]
  simp only [d4,dot4,a,b]
  grind


theorem cramer_det (x y z w p q r s : Vec K) (h : d4 x y z w ≠ 0) :
    d4 (cramer x y z w p) (cramer x y z w q) (cramer x y z w r) (cramer x y z w s)
      = d4 x y z w ^ 3 * d4 p q r s := by
  have f := mix_det x y z w (cramer x y z w p) (cramer x y z w q)
    (cramer x y z w r) (cramer x y z w s)
  rw [recover,recover,recover,recover,ExactNormalize.smul_det] at f
  generalize d4 x y z w = D at f h ⊢
  have he := Lean.Grind.Field.mul_inv_cancel h
  grind

def factors (x y B A c : Vec K) : Vec K :=
  (d4 c y B A,d4 x c B A,d4 x y B A,d4 x y B A)

def normalize (x y B A c p : Vec K) : Vec K :=
  let f := factors x y B A c
  let u := cramer x y B A p
  (u.1/f.1,u.2.1/f.2.1,u.2.2.1/f.2.2.1,u.2.2.2/f.2.2.2)

/- A choice of three directions. In the quotient by the two centers
    the images of x, y and c are pairwise distinct projective points. -/
def Valid (x y B A c : Vec K) : Prop :=
  d4 x y B A ≠ 0 ∧ d4 c y B A ≠ 0 ∧ d4 x c B A ≠ 0

def diag (i j k l : K) (p : Vec K) : Vec K :=
  (p.1/i,p.2.1/j,p.2.2.1/k,p.2.2.2/l)

theorem diag_det (i j k l : K) (p q r s : Vec K) :
    d4 (diag i j k l p) (diag i j k l q) (diag i j k l r) (diag i j k l s)
      = (i⁻¹*j⁻¹*k⁻¹*l⁻¹) * d4 p q r s := by
  simp only [diag,Lean.Grind.Field.div_eq_mul_inv,d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
  grind

variable {x y B A c : Vec K}

theorem norm_zero (h : Valid x y B A c) (p q r s : Vec K) :
    let T := normalize x y B A c
    d4 (T p) (T q) (T r) (T s) = 0 ↔ d4 p q r s = 0 := by
  obtain ⟨h0,h1,h2⟩ := h
  have Z := Lean.Grind.Field.mul_inv_cancel h0
  have U := Lean.Grind.Field.mul_inv_cancel h1
  have V := Lean.Grind.Field.mul_inv_cancel h2
  let D := diag (d4 c y B A) (d4 x c B A) (d4 x y B A) (d4 x y B A)
  let M := cramer x y B A
  change d4 (D (M p)) (D (M q)) (D (M r)) (D (M s)) = 0 ↔ _
  unfold D M
  rw [diag_det,cramer_det _ _ _ _ _ _ _ _ h0]
  grind

theorem anchors (h : Valid x y B A c) :
    let T := normalize x y B A c
    T A = a ∧ T B = b ∧ direction (T c) = (1,1) ∧
    (T x).1 ≠ 0 ∧ (T x).2.1 = 0 ∧ (T y).1 = 0 ∧ (T y).2.1 ≠ 0 := by
  obtain ⟨h0,h1,h2⟩ := h
  have Z := Lean.Grind.Field.mul_inv_cancel h0
  have U := Lean.Grind.Field.mul_inv_cancel h1
  have V := Lean.Grind.Field.mul_inv_cancel h2
  simp only [normalize,cramer,factors,a,b,direction,d4_repeat,Lean.Grind.Field.div_eq_mul_inv,Prod.mk.injEq]
  grind

theorem norm_noThree (h : Valid x y B A c) {p q r : Vec K}
    (hp : NoThree p q r) :
    let T := normalize x y B A c
    NoThree (T p) (T q) (T r) := by
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp hp
  apply (noThree_iff _ _ _).mpr
  exact ⟨normalize x y B A c w, fun e => hw ((norm_zero h p q r w).mp e)⟩

theorem norm_pencil (h : Valid x y B A c) {p : Vec K}
    (hp : NoThree p B A) :
    let T := normalize x y B A c
    (T p).1 ≠ 0 ∨ (T p).2.1 ≠ 0 := by
  have hn := norm_noThree h hp
  let T := normalize x y B A c
  change NoThree (T p) (T B) (T A) at hn
  have ha : T A = a := (anchors h).1
  have hb : T B = b := (anchors h).2.1
  rw [ha,hb] at hn
  change (T p).1 ≠ 0 ∨ (T p).2.1 ≠ 0
  generalize T p = u at hn ⊢
  simp only [NoThree,normal,d3,d2,dropX,dropY,dropA,dropB,a,b] at hn
  grind

theorem norm_exact {ι : Type} (h : Valid x y B A c) (P : ι → Vec K)
    {i j k l : ι} (hp : NoThree (P i) (P j) (P k)) :
    ExactPlane (fun d => normalize x y B A c (P d)) i j k l ↔ ExactPlane P i j k l := by
  rw [exact_iff (P:=fun d => normalize x y B A c (P d)) (i:=i) (j:=j) (k:=k) (norm_noThree h hp),exact_iff hp]
  simp only [Ne,norm_zero h]


end Circles.TwoCenters
end

-- From searchChoice.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space
open Lean.Grind Classify.Twelve
variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx}

def throughTwo (P : Idx → Vec K) (i j : Idx) (r : Cell) : Prop :=
  member i (row r) ∧ member j (row r) ∧ exactRow P (row r)

/- A pair belongs to at most five exact four-point planes. -/
theorem pair_five (h : noLines P) (hn : i ≠ j) :
    count (throughTwo P i j) ≤ 5 := by
  let R (r : Cell) (k : Idx) := throughTwo P i j r ∧ (k ≠ i ∧ k ≠ j) ∧ member k (row r)
  have from_row (r : Cell) (hr : throughTwo P i j r) : count (R r) = 2 := by
    have a := count_erase (fun k => member k (row r)) j hr.2.1
    have b := count_erase (fun k => k≠j ∧ member k (row r)) i ⟨hn,hr.1⟩
    rw [row_four] at a
    rw [count_eq (q:=fun k => k ≠ i ∧ k ≠ j ∧ member k (row r)) (fun k => by unfold R; grind)]
    omega
  have x := sum_on (f:=fun r => count (R r)) 2 from_row
    (fun r hr => count_empty _ (fun _ hk => hr hk.1))
  have to_point (k : Idx) (_ : k≠i ∧ k≠j) : count (fun r => R r k) ≤ 1 := by
    apply count_at_most_one
    intro r s hr hs
    by_cases e : s=r
    · exact e.symm
    have a := (isolated_iff row_census h r).mp hr.1.2.2
    have b := (isolated_iff row_census h s).mp hs.1.2.2
    exact False.elim (a.2 s e ⟨i,j,k,⟨hn,Ne.symm hr.2.1.1,Ne.symm hr.2.1.2⟩,
      hr.1.1,hr.1.2.1,hr.2.2,hs.1.1,hs.1.2.1,hs.2.2⟩ b.1)
  have y := sum_le_on (f:=fun k => count (fun r => R r k)) 1 to_point
    (fun k hk => count_empty _ (fun _ hr => hk hr.2.1))
  have z := count_erase (fun k => k≠j) i hn
  have e := count_except j
  rw [← sum_count_swap R, x] at y
  omega

theorem excluding (h : noLines P) (hn : i ≠ j) (hi : 6 ≤ valence P i) :
    ∃ r, member i (row r) ∧ ¬member j (row r) ∧ exactRow P (row r) := by
  by_cases hh : ∃ r, member i (row r) ∧ ¬member j (row r) ∧ exactRow P (row r)
  · exact hh
  have b : valence P i ≤ count (throughTwo P i j) := by
    unfold valence
    rw [← exact715 P h]
    apply count_mono
    intro r hr
    have m : member j (row r) := Classical.byContradiction fun e => hh ⟨r,hr.1,e,hr.2⟩
    exact ⟨hr.1,m,hr.2⟩
  have := pair_five h hn
  omega

theorem others_exist (i : Idx) : Nonempty (Others i) :=
  Orientation.label_exists (by have := count_except i; omega)

/- The three points besides the first anchor on a plane missing the second
    supply distinct directions in the quotient by the axis. -/
theorem three_directions (h : noLines P) (hn : i ≠ j) (hi : 6 ≤ valence P i) :
    ∃ x y c, TwoCenters.Valid (P x) (P y) (P j) (P i) (P c) := by
  obtain ⟨r,hr,hj,n,hnz,supp⟩ := excluding h hn hi
  change ∀ k, dot4 n (P k) = 0 ↔ member k (row r) at supp
  obtain ⟨e⟩ := others_exist i
  obtain ⟨t,ht⟩ := around_onto e r hr
  have ne {u v : V} (hu : Orientation.marked (tri t) u)
      (hv : Orientation.marked (tri t) v) (hne : u ≠ v) :
      d4 (P (e.index u)) (P (e.index v)) (P j) (P i) ≠ 0 := by
    intro hz
    rw [d4_swap34] at hz
    have p := plane_iff (h _ _ _ ⟨fun eq => hne (e.inj _ _ eq),e.mem u,e.mem v⟩)
      hnz ((supp _).mpr ((ht.2 _).mpr hu)) ((supp _).mpr ((ht.2 _).mpr hv))
      ((supp _).mpr hr) (P j)
    exact hj ((supp _).mp (p.mpr (by grind)))
  have u : Orientation.marked (tri t) (tri t).1 := Or.inl rfl
  have v : Orientation.marked (tri t) (tri t).2.1 := Or.inr (Or.inl rfl)
  have w : Orientation.marked (tri t) (tri t).2.2 := Or.inr (Or.inr rfl)
  have lt := tri_valid t
  exact ⟨_,_,_,ne u v (Fin.ne_of_lt lt.1),ne w v (Ne.symm (Fin.ne_of_lt lt.2)),
    ne u w (Fin.ne_of_lt (Fin.lt_trans lt.1 lt.2))⟩


def firstChart (P : Idx → Vec K) (e : Others i) : V → Triple K :=
  fun u => dropA (P (e.index u))
def secondChart (P : Idx → Vec K) (f : Others j) : V → Triple K :=
  fun u => dropB (P (f.index u))

structure Chart (P : Idx → Vec K) (i : Idx) (e : Others i)
    (S : V → Triple K) : Prop where
  projection : projects P e S
  distinct : separated S
  length : (allLines S).length = valence P i
  packing : Packing (allLines S)
  exact : exactOn3 S (allLines S)
  complete : ∀ t, tri t ∈ allLines S ↔ exactLine S t

theorem chart {e : Others i} {S : V → Triple K} (h : noLines P)
    (hp : projects P e S) (hs : separated S) : Chart P i e S := by
  obtain ⟨a,b,c,d⟩ := projected_packing h hp hs
  exact ⟨hp,hs,a,b,c,d⟩

structure NormalizedPair (Q : Idx → Vec K) (i j : Idx) : Prop where
  lines : noLines Q
  ne : i ≠ j
  centerA : Q i = a
  centerB : Q j = b
  highA : High Q i
  highB : High Q j
  pencil : ∀ u, u ≠ i → u ≠ j → (Q u).1 ≠ 0 ∨ (Q u).2.1 ≠ 0
  chartA : ∀ e : Others i, Chart Q i e (firstChart Q e)
  chartB : ∀ f : Others j, Chart Q j f (secondChart Q f)

theorem normalized_pair (h : noLines P) (hn : i≠j) (hi : High P i) (hj : High P j) :
    ∃ Q, det_map P Q id ∧ planes P = planes Q ∧ NormalizedPair Q i j := by
  obtain ⟨x,y,c,ht⟩ := three_directions h hn (by unfold High at hi; omega)
  let T := TwoCenters.normalize (P x) (P y) (P j) (P i) (P c)
  let Q (u : Idx) := T (P u)
  have hl : noLines Q := fun u v w ht' => TwoCenters.norm_noThree ht (h _ _ _ ht')
  have he : det_map P Q id := fun u v w z => (TwoCenters.norm_zero ht _ _ _ _).symm
  obtain ⟨hp,hv⟩ := same_mask he
  have ha : Q i = a := (TwoCenters.anchors ht).1
  have hb : Q j = b := (TwoCenters.anchors ht).2.1
  refine ⟨Q,he,hp,hl,hn,ha,hb,?_,?_,?_,?_,?_⟩
  · unfold High at hi ⊢
    rw [← hv]
    exact hi
  · unfold High at hj ⊢
    rw [← hv]
    exact hj
  · intro u hui huj
    exact TwoCenters.norm_pencil ht (h u j i ⟨huj,hui,Ne.symm hn⟩)
  · intro e
    exact chart hl (project_a e ha) (separated_a hl e ha)
  · intro f
    exact chart hl (project_b f hb) (separated_b hl f hb)

theorem reduce_normalized (n : Nat)
    (bound : ∀ (Q : Idx → Vec K) (i j : Idx), NormalizedPair Q i j → planes Q ≤ n)
    (h : noLines P) (hn : i ≠ j) (hi : High P i) (hj : High P j) : planes P ≤ n := by
  obtain ⟨Q,_,he,hQ⟩ := normalized_pair h hn hi hj
  rw [he]
  exact bound Q i j hQ

end Circles.Space
end

-- From searchOrder.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space
open Lean.Grind Classify.Twelve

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

theorem onto_finite {n : Nat} {f : Fin n → Fin n} (h : Function.Injective f) :
    Function.Surjective f := by
  have hn : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun _ ne => by grind [Function.Injective])
      (List.nodup_finRange n))
  have hs : ((List.finRange n).map f) ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  have hp := same_length_subset hn hs (List.length_map _)
  intro z
  obtain ⟨x,_,hx⟩ := List.mem_map.mp (hp.symm.subset (List.mem_finRange z))
  exact ⟨x,hx⟩

theorem packing_nodup {T : List Tri} (h : Packing T) : T.Nodup := by
  have hh := h.2
  rw [used,List.nodup_iff_pairwise_ne,List.pairwise_flatMap] at hh
  apply List.Pairwise.imp _ hh.2
  intro x y e he
  subst y
  exact e (x.1,x.2.1) List.mem_cons_self (x.1,x.2.1) List.mem_cons_self rfl

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i : Idx}
    {e : Others i} {S : V → Triple K}

def reindex (e : Others i) {f : V → V} (hf : Function.Injective f) : Others i where
  index := e.index ∘ f
  inj _ _ h := hf (e.inj _ _ h)
  mem _ := e.mem _
  onto k hk := by
    obtain ⟨x,hx⟩ := e.onto k hk
    obtain ⟨y,rfl⟩ := onto_finite hf x
    exact ⟨y,hx⟩

theorem Chart.reindex (h : noLines P) (C : Chart P i e S)
    {f : V → V} (hf : Function.Injective f) :
    Chart P i (Space.reindex e hf) (S ∘ f) := by
  exact chart h (fun u v w => C.projection (f u) (f v) (f w))
    (fun u v hn => C.distinct (f u) (f v) (fun he => hn (hf he)))

theorem exactOn3_subset {T : List Tri} (hp : Packing T) (ht : exactOn3 S T) :
    T ⊆ allLines S := by
  intro q hq
  obtain ⟨t,he⟩ := List.get_of_mem (hp.1 hq)
  let r := Fin.cast triple_count t
  have hr : tri r = q := by unfold tri r; rw [Fin.cast_cast]; exact he
  rw [← hr,allLines_complete]
  unfold exactLine
  rw [hr]
  exact ht _ _ _ (Or.inl hq)

theorem Chart.full {T : List Tri} (C : Chart P i e S) (hp : Packing T)
    (hl : T.length = valence P i) (ht : exactOn3 S T) : T.Perm (allLines S) :=
  same_length_subset (packing_nodup hp) (exactOn3_subset hp ht) (hl.trans C.length.symm)


theorem sorted_member {u v w : V} (h₁ : u<v) (h₂ : v<w)
    (he : ∀ z, d3 (S u) (S v) (S z) = 0 ↔ z=u ∨ z=v ∨ z=w) :
    (u,v,w) ∈ allLines S := by
  obtain ⟨t,ht⟩ := List.get_of_mem ((mem_blocks u v w).mpr ⟨h₁,h₂⟩)
  let r := Fin.cast triple_count t
  have hr : tri r = (u,v,w) := by unfold tri r; rw [Fin.cast_cast]; exact ht
  rw [← hr,allLines_complete]
  unfold exactLine
  rw [hr]
  exact he

theorem appears_iff_exact (hs : separated S) {a b c : V} (ht : distinct3 a b c) :
    _root_.Orchard.Appears (allLines S) a b c ↔
      ∀ z, d3 (S a) (S b) (S z) = 0 ↔ z=a ∨ z=b ∨ z=c := by
  refine ⟨allLines_exact hs a b c,?_⟩
  intro he
  let mark (v : V) := v=a ∨ v=b ∨ v=c
  have line (u v : V) (hne : u ≠ v) (hu : mark u) (hv : mark v) (z : V) :
      d3 (S u) (S v) (S z) = 0 ↔ mark z := by
    have q (w : Triple K) := exchange (S a) (S b) (S u) (S v) (S z) w
    have gu := (he u).mpr hu
    have gv := (he v).mpr hv
    unfold mark
    rw [← he]
    constructor
    · intro h
      obtain ⟨w,hw⟩ := hs u v hne
      have e := q w
      grind
    · intro h
      obtain ⟨w,hw⟩ := hs a b ht.1
      have e := q w
      grind
  have sort (u v w : V) (hu : u<v) (hv : v<w)
      (perm : ∀ z, mark z ↔ z=u ∨ z=v ∨ z=w) :
      (u,v,w) ∈ allLines S :=
    sorted_member hu hv (fun z => (line u v (Fin.ne_of_lt hu)
      ((perm u).mpr (Or.inl rfl)) ((perm v).mpr (Or.inr (Or.inl rfl))) z).trans (perm z))
  unfold distinct3 at ht
  unfold _root_.Orchard.Appears
  have hx : (a<b ∧ b<c) ∨ (b<a ∧ a<c) ∨ (a<c ∧ c<b) ∨
      (c<a ∧ a<b) ∨ (b<c ∧ c<a) ∨ (c<b ∧ b<a) := by grind
  rcases hx with g|g|g|g|g|g
  · exact Or.inl (sort _ _ _ g.1 g.2 (fun _ => Iff.rfl))
  · exact Or.inr (Or.inl (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind)))
  · exact Or.inr (Or.inr (Or.inl (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind))))))

/- Thus the classifier may only discard an extra collinearity after also
    excluding the possibility of a fourth point on the same line. -/
theorem Chart.unlisted_fourth {T : List Tri} (C : Chart P i e S) (hp : Packing T)
    (hl : T.length = valence P i) (he : exactOn3 S T)
    {a b c : V} (ht : distinct3 a b c) (hnot : ¬_root_.Orchard.Appears T a b c)
    (hz : d3 (S a) (S b) (S c) = 0) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d3 (S a) (S b) (S d) = 0 := by
  have hp := C.full hp hl he
  have hne : ¬_root_.Orchard.Appears (allLines S) a b c := by
    unfold _root_.Orchard.Appears
    simp only [← hp.mem_iff]
    exact hnot
  apply Classical.byContradiction
  intro h
  apply hne
  apply (appears_iff_exact C.distinct ht).mpr
  intro d
  constructor
  · intro hd
    apply Classical.byContradiction
    intro e
    exact h ⟨d,by grind,by grind,by grind,hd⟩
  · rintro (rfl|rfl|rfl)
    · simp only [d3,d2]; grind
    · simp only [d3,d2]; grind
    · exact hz

end Circles.Space
end

-- From searchK4.lean
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space
open Lean.Grind Classify.Twelve

def edge (u v : V) : Edge := if u<v then (u,v) else (v,u)
def checkLeave (L : List Edge) (W : List V) : Bool :=
  L.all fun e => L.all fun f =>
    !(L.contains (edge e.1 f.1) && L.contains (edge e.1 f.2) &&
      L.contains (edge e.2 f.1) && L.contains (edge e.2 f.2)) ||
    (W.contains e.1 && W.contains e.2 && W.contains f.1 && W.contains f.2)

theorem checkLeave_sound {L : List Edge} {W : List V}
    (h : checkLeave L W = true) {a b c d : V}
    (hab : edge a b ∈ L) (hac : edge a c ∈ L) (had : edge a d ∈ L)
    (hbc : edge b c ∈ L) (hbd : edge b d ∈ L) (hcd : edge c d ∈ L) :
    a ∈ W ∧ b ∈ W ∧ c ∈ W ∧ d ∈ W := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp h _ hab) _ hcd
  by_cases x : a<b <;> by_cases y : c<d <;>
    simp [show edge a b = _ from (by unfold edge; first | rw [if_pos x] | rw [if_neg x]),
      show edge c d = _ from (by unfold edge; first | rw [if_pos y] | rw [if_neg y]),
      hac,had,hbc,hbd] at e <;> grind

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i : Idx}
    {e : Others i} {S : V → Triple K} {T : List Tri}

private theorem four_not_three {q : Block V} (hd : distinct4 q) (t : Tri)
    (h : ∀ z, member z q → Orientation.marked t z) : False := by
  have h₁ := h _ (Or.inl rfl)
  have h₂ := h _ (Or.inr (Or.inl rfl))
  have h₃ := h _ (Or.inr (Or.inr (Or.inl rfl)))
  have h₄ := h _ (Or.inr (Or.inr (Or.inr rfl)))
  unfold Orientation.marked at h₁ h₂ h₃ h₄
  unfold distinct4 distinct3 at hd
  grind

theorem four_unused (hs : separated S) (hp : Packing T) (ht : exactOn3 S T)
    {q : Block V} (hd : distinct4 q)
    (hz : ∀ z, member z q → d3 (S q.1) (S q.2.1) (S z) = 0)
    {u v : V} (hu : member u q) (hv : member v q) (hlt : u<v) :
    (u,v) ∈ leave T := by
  have huv := (mem_pairs _ _).mpr hlt
  have he : (u,v) ∉ used T := by
    intro he
    obtain ⟨s,hs',h₁⟩ := List.mem_flatMap.mp he
    obtain ⟨t,h₂,rfl⟩ := List.mem_map.mp (exactOn3_subset hp ht hs')
    have h₃ := (Orientation.block_info (hp.1 hs')).2 _ h₁
    have h₄ := pairline hs (Orientation.mem_indices.mp h₂) h₃.1 h₃.2.1 h₃.2.2
    apply four_not_three hd (tri t)
    intro z hz'
    apply (h₄ z).mp
    obtain ⟨w,hw⟩ := hs _ _ hd.1.1
    have eq := exchange (S q.1) (S q.2.1) (S u) (S v) (S z) w
    rw [hz _ hu,hz _ hv,hz _ hz'] at eq
    grind
  simp [leave,huv,he]

theorem four_edge (hs : separated S) (hp : Packing T) (ht : exactOn3 S T)
    {q : Block V} (hd : distinct4 q)
    (hz : ∀ z, member z q → d3 (S q.1) (S q.2.1) (S z) = 0)
    {u v : V} (hu : member u q) (hv : member v q) (hne : u≠v) :
    edge u v ∈ leave T := by
  unfold edge
  split
  · exact four_unused hs hp ht hd hz hu hv ‹u<v›
  · exact four_unused hs hp ht hd hz hv hu (by grind)

theorem Chart.unlisted_k4 (C : Chart P i e S) (hp : Packing T)
    (hl : T.length = valence P i) (he : exactOn3 S T)
    {W : List V} (hc : checkLeave (leave T) W = true)
    {a b c : V} (ht : distinct3 a b c) (hnot : ¬_root_.Orchard.Appears T a b c)
    (hz : d3 (S a) (S b) (S c) = 0) :
    ∃ d, a ∈ W ∧ b ∈ W ∧ c ∈ W ∧ d ∈ W ∧
      d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d3 (S a) (S b) (S d) = 0 := by
  obtain ⟨d,ha,hb,hc',hd⟩ := C.unlisted_fourth hp hl he ht hnot hz
  have hq : distinct4 (a,b,c,d) := ⟨ht,ha,hb,hc'⟩
  have hy (z : V) (h : member z (a,b,c,d)) : d3 (S a) (S b) (S z) = 0 := by
    simp only [member] at h
    rcases h with rfl|rfl|rfl|rfl
    · simp only [d3,d2]; grind
    · simp only [d3,d2]; grind
    · exact hz
    · exact hd
  have edge_of := @four_edge K _ S T C.distinct hp he _ hq hy
  have m₁ : member a (a,b,c,d) := Or.inl rfl
  have m₂ : member b (a,b,c,d) := Or.inr (Or.inl rfl)
  have m₃ : member c (a,b,c,d) := Or.inr (Or.inr (Or.inl rfl))
  have m₄ : member d (a,b,c,d) := Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨wa,wb,wc,wd⟩ := checkLeave_sound hc (edge_of m₁ m₂ ht.1)
    (edge_of m₁ m₃ ht.2.1) (edge_of m₁ m₄ ha.symm) (edge_of m₂ m₃ ht.2.2)
    (edge_of m₂ m₄ hb.symm) (edge_of m₃ m₄ hc'.symm)
  exact ⟨d,wa,wb,wc,wd,ha,hb,hc',hd⟩


theorem Chart.classified (C : Chart P i e S) (hp : Packing T)
    (hl : T.length = valence P i) (he : exactOn3 S T)
    {W : List V} (hc : checkLeave (leave T) W = true)
    (hW : ∀ u ∈ W, ∀ v ∈ W, ∀ z ∈ W, d3 (S u) (S v) (S z) = 0)
    {a b c : V} (ht : distinct3 a b c) :
    d3 (S a) (S b) (S c) = 0 ↔
      _root_.Orchard.Appears T a b c ∨ (a ∈ W ∧ b ∈ W ∧ c ∈ W) := by
  constructor
  · intro hz
    by_cases ha : _root_.Orchard.Appears T a b c
    · exact Or.inl ha
    obtain ⟨_,x,y,z,_⟩ := C.unlisted_k4 hp hl he hc ht ha hz
    exact Or.inr ⟨x,y,z⟩
  · rintro (h|⟨x,y,z⟩)
    · exact (he _ _ _ h c).mpr (Or.inr (Or.inr rfl))
    · exact hW _ x _ y _ z

theorem on_four (hs : separated S)
    (h₁ : d3 (S 0) (S 7) (S 10) = 0) (h₂ : d3 (S 0) (S 7) (S 11) = 0) :
    ∀ u ∈ [0,7,10,11], ∀ v ∈ [0,7,10,11], ∀ z ∈ [0,7,10,11], d3 (S u) (S v) (S z) = 0 := by
  have h (i : V) (hi : i ∈ [0,7,10,11]) : d3 (S 0) (S 7) (S i) = 0 := by
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl
    · simp only [d3,d2]; grind
    · simp only [d3,d2]; grind
    · exact h₁
    · exact h₂
  intro u hu v hv z hz
  obtain ⟨w,hw⟩ := hs 0 7 (by decide)
  have g := exchange (S 0) (S 7) (S u) (S v) (S z) w
  rw [h u hu,h v hv,h z hz] at g
  grind

end Circles.Space
end

-- From searchRetained.lean
section
/- SPDX-License-Identifier: MIT
Generated by search_k4.py. The row numbers use one-based indexing. -/
namespace Circles.Space.Retained
open Classify.Twelve


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_1673 : List Tri := [(0,1,3),(0,2,4),(0,5,9),(0,7,8),(1,2,6),(1,4,10),(1,5,11),(1,8,9),(2,3,10),(2,5,7),(3,4,5),(3,6,11),(3,7,9),(4,6,7),(4,8,11),(5,6,8),(6,9,10),(7,10,11)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_1673 : Packing p18_1673 ∧ p18_1673.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_2498 : List Tri := [(0,1,2),(0,3,8),(0,4,11),(0,5,7),(1,3,10),(1,4,8),(1,5,6),(2,3,6),(2,4,7),(2,5,9),(3,4,5),(3,7,11),(4,6,9),(5,8,10),(6,7,8),(6,10,11),(7,9,10),(8,9,11)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_2498 : Packing p18_2498 ∧ p18_2498.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_2527 : List Tri := [(0,1,4),(0,2,5),(0,3,8),(0,7,11),(1,2,3),(1,5,6),(1,8,10),(2,4,7),(2,6,9),(3,4,6),(3,5,7),(3,10,11),(4,5,8),(4,9,11),(5,9,10),(6,7,10),(6,8,11),(7,8,9)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_2527 : Packing p18_2527 ∧ p18_2527.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_2528 : List Tri := [(0,1,4),(0,2,5),(0,3,8),(0,7,11),(1,2,3),(1,5,6),(1,8,10),(2,4,7),(2,6,9),(3,4,11),(3,5,10),(3,6,7),(4,5,9),(4,6,8),(5,7,8),(6,10,11),(7,9,10),(8,9,11)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_2528 : Packing p18_2528 ∧ p18_2528.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_2587 : List Tri := [(0,1,3),(0,2,4),(0,5,7),(0,8,11),(1,2,5),(1,4,8),(1,6,10),(2,3,6),(2,7,9),(3,4,7),(3,5,8),(3,10,11),(4,5,6),(4,9,11),(5,9,10),(6,7,11),(6,8,9),(7,8,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_2587 : Packing p18_2587 ∧ p18_2587.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_2588 : List Tri := [(0,1,3),(0,2,4),(0,5,7),(0,8,11),(1,2,5),(1,4,8),(1,6,10),(2,3,6),(2,7,9),(3,4,11),(3,5,10),(3,7,8),(4,5,9),(4,6,7),(5,6,8),(6,9,11),(7,10,11),(8,9,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_2588 : Packing p18_2588 ∧ p18_2588.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_4701 : List Tri := [(0,1,2),(0,3,5),(0,4,6),(0,8,10),(1,3,10),(1,4,11),(1,5,7),(1,6,9),(2,3,11),(2,4,10),(2,5,9),(2,6,7),(3,4,7),(3,6,8),(4,5,8),(5,6,11),(7,8,9),(9,10,11)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_4701 : Packing p18_4701 ∧ p18_4701.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_5241 : List Tri := [(0,1,2),(0,3,4),(0,5,11),(0,6,9),(0,8,10),(1,3,10),(1,4,5),(1,6,7),(2,3,11),(2,4,9),(2,5,7),(2,6,10),(3,5,6),(3,7,8),(4,6,8),(4,7,11),(5,8,9),(7,9,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_5241 : Packing p18_5241 ∧ p18_5241.length = 18 ∧
    checkLeave (leave p18_5241) [] = true := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_5243 : List Tri := [(0,1,2),(0,3,4),(0,5,11),(0,6,8),(0,9,10),(1,3,5),(1,4,6),(1,7,10),(2,3,11),(2,4,5),(2,6,10),(2,7,9),(3,6,7),(3,8,10),(4,7,11),(4,8,9),(5,6,9),(5,7,8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_5243 : Packing p18_5243 ∧ p18_5243.length = 18 ∧
    checkLeave (leave p18_5243) [] = true := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_5253 : List Tri := [(0,1,6),(0,2,9),(0,3,10),(0,4,8),(0,5,11),(1,2,4),(1,3,5),(1,7,10),(2,3,11),(2,5,7),(2,6,10),(3,4,6),(3,7,8),(4,5,9),(4,7,11),(5,6,8),(6,7,9),(8,9,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_5253 : Packing p18_5253 ∧ p18_5253.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_6056 : List Tri := [(0,1,4),(0,2,5),(0,3,6),(0,8,11),(1,2,6),(1,3,5),(1,7,9),(2,3,4),(2,7,8),(2,10,11),(3,7,11),(3,8,9),(4,5,7),(4,6,9),(4,8,10),(5,6,8),(5,9,10),(6,7,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_6056 : Packing p18_6056 ∧ p18_6056.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_8302 : List Tri := [(0,1,3),(0,2,5),(0,4,8),(0,6,9),(1,2,10),(1,4,5),(1,6,7),(1,9,11),(2,3,7),(2,4,6),(2,8,11),(3,4,11),(3,5,9),(3,6,8),(4,7,9),(5,6,10),(5,7,8),(8,9,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_8302 : Packing p18_8302 ∧ p18_8302.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_9099 : List Tri := [(0,1,2),(0,3,4),(0,5,6),(0,7,10),(1,3,5),(1,4,7),(1,6,10),(1,8,11),(2,3,11),(2,4,5),(2,6,7),(2,8,9),(3,6,8),(3,7,9),(4,6,9),(4,8,10),(5,7,8),(5,9,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_9099 : Packing p18_9099 ∧ p18_9099.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_9772 : List Tri := [(0,1,3),(0,2,4),(0,5,11),(0,6,7),(0,8,10),(1,2,5),(1,4,11),(1,6,8),(1,7,10),(2,3,11),(2,6,10),(2,7,8),(3,4,8),(3,5,7),(3,6,9),(4,5,6),(4,7,9),(5,8,9)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_9772 : Packing p18_9772 ∧ p18_9772.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p19_238 : List Tri := [(0,1,6),(0,2,3),(0,4,9),(0,5,11),(0,8,10),(1,2,10),(1,3,11),(1,4,5),(1,7,9),(2,4,6),(2,5,7),(2,8,11),(3,4,8),(3,5,6),(3,7,10),(4,7,11),(5,8,9),(6,7,8),(6,9,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p19_238 : Packing p19_238 ∧ p19_238.length = 19 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p19_488 : List Tri := [(0,1,2),(0,3,6),(0,4,7),(0,5,8),(0,10,11),(1,3,7),(1,4,8),(1,5,11),(1,6,10),(2,3,11),(2,4,6),(2,5,7),(2,8,10),(3,4,5),(3,8,9),(4,9,11),(5,6,9),(6,7,8),(7,9,10)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p19_488 : Packing p19_488 ∧ p19_488.length = 19 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p19_491 : List Tri := [(0,1,2),(0,3,6),(0,4,7),(0,5,11),(0,8,10),(1,3,8),(1,4,11),(1,5,7),(1,6,10),(2,3,11),(2,4,8),(2,5,6),(2,7,10),(3,4,5),(3,7,9),(4,6,9),(5,8,9),(6,7,8),(9,10,11)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p19_491 : Packing p19_491 ∧ p19_491.length = 19 := by
  unfold Packing
  decide +kernel


end Circles.Space.Retained
end

-- From searchCases.lean
section
/- SPDX-License-Identifier: MIT
Generated by search_cases.py. Coverage of all possible projection types
is separate from the conclusions for each of these seventeen inputs. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

inductive Model where
  | c18_1673
  | c18_2498
  | c18_2527
  | c18_2528
  | c18_2587
  | c18_2588
  | c18_4701
  | c18_5241
  | c18_5243
  | c18_5253
  | c18_6056
  | c18_8302
  | c18_9099
  | c18_9772
  | c19_238
  | c19_488
  | c19_491

def Model.table : Model → List Tri
  | .c18_1673 => p18_1673
  | .c18_2498 => p18_2498
  | .c18_2527 => p18_2527
  | .c18_2528 => p18_2528
  | .c18_2587 => p18_2587
  | .c18_2588 => p18_2588
  | .c18_4701 => p18_4701
  | .c18_5241 => p18_5241
  | .c18_5243 => p18_5243
  | .c18_5253 => p18_5253
  | .c18_6056 => p18_6056
  | .c18_8302 => p18_8302
  | .c18_9099 => p18_9099
  | .c18_9772 => p18_9772
  | .c19_238 => p19_238
  | .c19_488 => p19_488
  | .c19_491 => p19_491

def Model.level : Model → Nat
  | .c18_1673 => 18
  | .c18_2498 => 18
  | .c18_2527 => 18
  | .c18_2528 => 18
  | .c18_2587 => 18
  | .c18_2588 => 18
  | .c18_4701 => 18
  | .c18_5241 => 18
  | .c18_5243 => 18
  | .c18_5253 => 18
  | .c18_6056 => 18
  | .c18_8302 => 18
  | .c18_9099 => 18
  | .c18_9772 => 18
  | .c19_238 => 19
  | .c19_488 => 19
  | .c19_491 => 19

def Model.extra : Model → List V
  | .c18_8302 => [0,7,10,11]
  | _ => []

def Model.rank : Model → Nat
  | .c18_4701 => 0
  | .c18_9772 => 1
  | .c19_488 => 2
  | .c19_491 => 3
  | .c18_1673 => 4
  | .c18_2498 => 5
  | .c18_2527 => 6
  | .c18_2528 => 7
  | .c18_2587 => 8
  | .c18_2588 => 9
  | .c18_5241 => 10
  | .c18_5243 => 11
  | .c18_5253 => 12
  | .c18_6056 => 13
  | .c18_8302 => 14
  | .c18_9099 => 15
  | .c19_238 => 16

def activeSlice : List Nat := [10, 11]

theorem Model.valid (m : Model) :
    Packing m.table ∧ m.table.length = m.level ∧
    (m.rank ∈ activeSlice → checkLeave (leave m.table) m.extra = true) := by
  cases m
  · exact ⟨check_p18_1673.1,check_p18_1673.2,fun hact => False.elim ((by decide +kernel : Model.c18_1673.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_2498.1,check_p18_2498.2,fun hact => False.elim ((by decide +kernel : Model.c18_2498.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_2527.1,check_p18_2527.2,fun hact => False.elim ((by decide +kernel : Model.c18_2527.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_2528.1,check_p18_2528.2,fun hact => False.elim ((by decide +kernel : Model.c18_2528.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_2587.1,check_p18_2587.2,fun hact => False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_2588.1,check_p18_2588.2,fun hact => False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_4701.1,check_p18_4701.2,fun hact => False.elim ((by decide +kernel : Model.c18_4701.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_5241.1,check_p18_5241.2.1,fun _ => check_p18_5241.2.2⟩
  · exact ⟨check_p18_5243.1,check_p18_5243.2.1,fun _ => check_p18_5243.2.2⟩
  · exact ⟨check_p18_5253.1,check_p18_5253.2,fun hact => False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_6056.1,check_p18_6056.2,fun hact => False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_8302.1,check_p18_8302.2,fun hact => False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_9099.1,check_p18_9099.2,fun hact => False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_9772.1,check_p18_9772.2,fun hact => False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p19_238.1,check_p19_238.2,fun hact => False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p19_488.1,check_p19_488.2,fun hact => False.elim ((by decide +kernel : Model.c19_488.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p19_491.1,check_p19_491.2,fun hact => False.elim ((by decide +kernel : Model.c19_491.rank ∉ activeSlice) hact)⟩

theorem Model.no_other (m : Model) (hn : m ≠ .c18_8302) : m.extra = [] := by
  cases m <;> first | rfl | contradiction

/- A negative control. Type 8302 does not pass the empty-exception test. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem negative8302 : checkLeave (leave p18_8302) [] = false := by decide +kernel

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i : Idx}
    {e : Others i} {S : V → Triple K}

theorem Model.incidences (m : Model) (hact : m.rank ∈ activeSlice) (C : Chart P i e S)
    (hl : valence P i = m.level) (he : exactOn3 S m.table)
    (h₄ : m = .c18_8302 → d3 (S 0) (S 7) (S 10) = 0 ∧ d3 (S 0) (S 7) (S 11) = 0)
    {a b c : V} (ht : distinct3 a b c) :
    d3 (S a) (S b) (S c) = 0 ↔
      _root_.Orchard.Appears m.table a b c ∨ (a ∈ m.extra ∧ b ∈ m.extra ∧ c ∈ m.extra) := by
  obtain ⟨hp,hT,hc⟩ := m.valid
  apply C.classified hp (hT.trans hl.symm) he (hc hact) _ ht
  by_cases hm : m = .c18_8302
  · subst m
    exact on_four C.distinct (h₄ rfl).1 (h₄ rfl).2
  · rw [m.no_other hm]
    simp

end Circles.Space.Retained
end

-- From CirclesKinds.lean
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained

/- These are the four models for which Model.condition is True. -/
def Model.free : Model → Bool
  | .c18_4701 | .c18_9772 | .c19_488 | .c19_491 => true
  | _ => false

end Circles.Space.Retained
end

-- From audit.lean
section
-- SPDX-License-Identifier: MIT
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

/- The normalized frame preserves all determinants up to a single nonzero scalar. -/
def FrameClaim : Prop := ∀ (a b c d : V K),
    det a b c ≠ 0 → det d b c ≠ 0 → det a d c ≠ 0 → det a b d ≠ 0 →
    ∃ (f : V K → V K) (t : K), t ≠ 0 ∧
      (∀ p q r, det (f p) (f q) (f r) = t * det p q r) ∧
      Projective f ∧ eqv (f a) e₁ ∧ eqv (f b) e₂ ∧ eqv (f c) e₃ ∧ eqv (f d) ones

/- One new point on a prescribed exact line uses a nonzero scalar. -/
def FreeClaim : Prop := ∀ (a b c p : V K),
    det a b c ≠ 0 → det p b c ≠ 0 → det a p c ≠ 0 → det a b p = 0 →
    ∃ u : K, u ≠ 0 ∧ eqv (add a (scale u b)) p

/- Two prescribed exact lines determine the new point uniquely up to scale. -/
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

/- For every legal chart the scalar count is exactly the number of line steps.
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

theorem adj_lin (x y z p : V K) :
    adj x y z (lin x y z p) = scale (det x y z) p := by
  simp only [adj,lin,add,scale,det,cross,dot,Prod.mk.injEq]
  grind

theorem inverse_exists {f : V K → V K} (hf : Projective f) :
    ∃ g : V K → V K, (∀ p, g (f p) = p) ∧ (∀ p, f (g p) = p) := by
  obtain ⟨x,y,z,h,e⟩ := hf
  have hi := Lean.Grind.Field.inv_mul_cancel h
  refine ⟨fun p => scale (det x y z)⁻¹ (adj x y z p), ?_, ?_⟩
  · intro p
    simp only [e p,adj_lin,scale]
    apply Prod.ext
    · grind
    · apply Prod.ext <;> grind
  · intro p
    have he := cramer x y z p
    rw [e]
    simp only [lin,add,scale,Prod.mk.injEq] at he
    apply Prod.ext
    · simp only [lin,add,scale]
      grind
    · apply Prod.ext <;> simp only [lin,add,scale] <;> grind

def numerator (r a b c i : V K) := det r a i * det r c b
def denominator (r a b c i : V K) := det r i b * det r a c

/- This is the ordered quotient used for the common pencil. Both entries
are multiplied by the same nonzero scalar. No denominator is inverted. -/
theorem pencil_ratio {r a b c i R A B C J : V K} {f : V K → V K}
    (hf : Projective f) (hr : eqv R (f r)) (ha : eqv A (f a)) (hb : eqv B (f b))
    (hc : eqv C (f c)) (hi : eqv J (f i)) :
    ∃ u : K, u ≠ 0 ∧ numerator R A B C J = u * numerator r a b c i ∧
      denominator R A B C J = u * denominator r a b c i := by
  obtain ⟨x,y,z,h,e⟩ := hf
  obtain ⟨α,hα,rfl⟩ := hr
  obtain ⟨β,hβ,rfl⟩ := ha
  obtain ⟨γ,hγ,rfl⟩ := hb
  obtain ⟨δ,hδ,rfl⟩ := hc
  obtain ⟨ε,hε,rfl⟩ := hi
  refine ⟨α*α*β*γ*δ*ε*det x y z*det x y z,?_,?_,?_⟩
  · clear e
    grind
  · simp only [numerator,e,det_scale,det_lin]
    clear e
    grind
  · simp only [denominator,e,det_scale,det_lin]
    clear e
    grind

end Audit
end

-- From auditBridge.lean
section
-- SPDX-License-Identifier: MIT

namespace Audit.Bridge
open Lean.Grind

open Circles.ExactNormalize (vol rep det3 Matrix3)
abbrev I := Fin 12
abbrev Row := I × I × I

variable {K : Type} [Lean.Grind.Field K]


theorem det_vol (x y z : Audit.V K) : det x y z = vol x y z := by
  simp only [det,dot,cross,vol]
  grind

def matrix (a b c : Audit.V K) : Matrix3 K :=
  ((a.1,b.1,c.1),(a.2.1,b.2.1,c.2.1),(a.2.2,b.2.2,c.2.2))

theorem matrix_det (a b c : Audit.V K) : det3 (matrix a b c) = det a b c := by
  simp only [det3,matrix,vol,det,dot,cross]
  grind

theorem rep_eq (a b c p : Audit.V K) (s : K) :
    rep (matrix a b c) s p = scale s (lin a b c p) := by
  simp only [matrix,rep,Circles.ExactNormalize.dot3,scale,lin,add,Prod.mk.injEq]
  grind
variable [Lean.Grind.IsCharP K 0]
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

omit [Lean.Grind.IsCharP K 0] in
theorem out_info {P : I → Audit.V K} {T : List Row} {a b i c : I}
    (hp : exactOn P T) (h : outside T a b i c) :
    det (P a) (P b) (P c) ≠ 0 ∧ det (P i) (P b) (P c) ≠ 0 ∧
    det (P a) (P i) (P c) ≠ 0 ∧ det (P a) (P b) (P i) = 0 := by
  obtain ⟨hh,h1,h2,h3⟩ := h
  have hu : Orchard.Appears T i b a := by unfold Orchard.Appears at hh ⊢; grind
  have hv : Orchard.Appears T a i b := by unfold Orchard.Appears at hh ⊢; grind
  rw [Ne,Ne,Ne,hp a b i hh c,hp i b a hu c,hp a i b hv c,hp a b i hh i]
  grind

omit [Lean.Grind.IsCharP K 0] in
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

omit [Lean.Grind.IsCharP K 0] in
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
end Audit.Bridge
end

-- From searchAudit.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Audit.Bridge
open Lean.Grind
open Circles.ExactNormalize (vol vol_eq rep det3 Matrix3)

variable {K : Type} [Lean.Grind.Field K]

/- Projective version of Output. No change to affine coordinates is needed. -/
def Output3 (p : I → Audit.V K) (a b c : I) (ops : List (Step I)) : Prop :=
  ∃ (us : List K) (M : Matrix3 K), us.length = (ops.map Step.cost).sum ∧
    (∀ v ∈ us, v ≠ 0) ∧ det3 M ≠ 0 ∧
    let q := run (start a b c) us ops
    (∀ i, ∃ s : K, s ≠ 0 ∧ q i = rep M s (p i)) ∧
    (∀ i j k, vol (q i) (q j) (q k) = 0 ↔ vol (p i) (p j) (p k) = 0)

theorem from_packing3 {T : List Row} {p : I → Audit.V K}
    (hex : exactOn p T) {a b c d : I} {ops : List (Step I)}
    (hb : Base T a b c d) (hs : plan T [a,b,c,d] ops) :
    Output3 p a b c ops := by
  obtain ⟨hn,h₁,h₂,h₃,h₄⟩ := base_info hex hb
  obtain ⟨us,hl,hu,he,f,⟨x,y,z,hdet,hf⟩,_,hq⟩ :=
    reconstruct _ _ _ _ _ _ hn h₁ h₂ h₃ h₄ (plan_legal hex hs)
  refine ⟨us,matrix x y z,hl,hu,by rw [matrix_det]; exact hdet,?_,?_⟩
  · intro i
    obtain ⟨s,h₀,hq'⟩ := hq i
    refine ⟨s,h₀,?_⟩
    rw [rep_eq,← hf]
    exact hq'
  · intro i j k
    rw [← det_vol,← det_vol]
    exact he i j k

theorem exactOn_iff {T : List Row} {p : I → Audit.V K} :
    exactOn p T ↔ Circles.Space.exactOn3 p T := by
  simp only [exactOn,Circles.Space.exactOn3,det_vol,vol_eq]

theorem pullback3 {X T : List Row} {p : I → Audit.V K}
    (he : exactOn p X) {f : I → I} (hf : Function.Injective f)
    (hm : ∀ a b c, (a,b,c) ∈ T → Orchard.Appears X (f a) (f b) (f c)) :
    exactOn (p ∘ f) T := by
  intro a b c h i
  have hh : Orchard.Appears X (f a) (f b) (f c) := by
    rcases h with h|h|h|h|h|h <;> have g := hm _ _ _ h <;>
      unfold Orchard.Appears at g ⊢ <;> grind
  simp only [Function.comp_apply,he _ _ _ hh,hf.eq_iff]


/- The model's labels may be unrelated to the sorted projection labels.
    Any covering embedding returned by the packing classifier suffices. -/
theorem from_chart3 {P : Circles.Space.Idx → Circles.Space.Vec K}
    {o : Circles.Space.Idx} {e : Circles.Space.Others o} {S : I → Audit.V K}
    (C : Circles.Space.Chart P o e S) {T : List Row}
    {f : I → I} (hf : Function.Injective f)
    (hm : ∀ a b c, (a,b,c) ∈ T → Orchard.Appears (Circles.Space.allLines S) (f a) (f b) (f c))
    {a b c d : I} {ops : List (Step I)}
    (hb : Base T a b c d) (hs : plan T [a,b,c,d] ops) :
    Output3 (S ∘ f) a b c ops :=
  from_packing3 (pullback3 (exactOn_iff.mpr C.exact) hf hm) hb hs

end Audit.Bridge
end

-- From auditCharts.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by audit_generate.py, one theorem per labelled row.
namespace Audit.Rows
open Lean.Grind Audit.Bridge

open Circles.ExactNormalize (vol rep det3 Matrix3)

set_option synthInstance.maxSize 4096 in
local instance appDec (T : List Row) (a b c : I) :
    Decidable (Orchard.Appears T a b c) := by
  change Decidable ((a,b,c) ∈ T ∨ (b,a,c) ∈ T ∨ (a,c,b) ∈ T ∨
    (c,a,b) ∈ T ∨ (b,c,a) ∈ T ∨ (c,b,a) ∈ T)
  infer_instance

set_option synthInstance.maxSize 4096 in
local instance outDec (T : List Row) (a b i c : I) :
    Decidable (outside T a b i c) := by
  unfold outside
  infer_instance

set_option synthInstance.maxSize 4096 in
local instance suppDec (T : List Row) (S : List I) (op : Step I) :
    Decidable (supported T S op) := by
  cases op <;> unfold supported <;> infer_instance

set_option synthInstance.maxSize 4096 in
noncomputable local instance planDec (T : List Row) (S : List I) (ops : List (Step I)) :
    Decidable (plan T S ops) := by
  induction ops generalizing S with
  | nil => unfold plan; infer_instance
  | cons op ops ih =>
    letI := ih (op.out::S)
    unfold plan
    infer_instance



variable {K : Type} [Lean.Grind.Field K]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem cases12 (i : I) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
  revert i
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem rescale {M : Matrix3 K} {p v w : V K}
    (hu : ∃ u : K, u ≠ 0 ∧ w = scale u v)
    (hs : ∃ s : K, s ≠ 0 ∧ v = rep M s p) :
    ∃ s : K, s ≠ 0 ∧ w = rep M s p := by
  obtain ⟨u,hu,rfl⟩ := hu
  obtain ⟨s,hs,rfl⟩ := hs
  refine ⟨u*s,by grind,?_⟩
  simp only [scale,rep,Prod.mk.injEq]
  grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def Claim (T : List Row)
    (table : K → I → V K) (cond : K → Prop) : Prop :=
  ∀ p : I → V K, exactOn p T →
  ∃ (t : K) (M : Matrix3 K), cond t ∧ det3 M ≠ 0 ∧
    ∀ i, ∃ s : K, s ≠ 0 ∧ table t i = rep M s (p i)


omit [Lean.Grind.Field K] in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem single {us : List K} (h : us.length = 1) : ∃ x, us = [x] := by
  cases us with
  | nil => contradiction
  | cons x v =>
    have e : v = [] := by simpa using h
    exact ⟨x,by rw [e]⟩

omit [Lean.Grind.Field K] in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pair {us : List K} (h : us.length = 2) : ∃ x y, us = [x,y] := by
  cases us with
  | nil => contradiction
  | cons x v =>
    obtain ⟨y,rfl⟩ := single (us:=v) (by simpa using h)
    exact ⟨x,y,rfl⟩

namespace C18_1673
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (0,1,0)
  | 4 => (1,1,1)
  | 5 => (-t^2+t,-t^2+t+1,-t^2+t)
  | 6 => (1,0,t)
  | 7 => (t^2-t,t^2-t-1,t^2-1)
  | 8 => (-t^2+t+1,-2*t^2+3*t+1,-2*t^2+3*t)
  | 9 => (t-1,-2*t^2+4*t-1,-t^2+3*t-1)
  | 10 => (0,-1,-1)
  | _ => (-t^2+t,-t^2+2*t-1,-t^2+t-1)
end C18_1673
namespace C18_2498
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (-2*t^2-11*t+1,3,3)
  | 5 => (t^2+7*t-2,3*t,3*t+3)
  | 6 => (0,t,t+1)
  | 7 => (t^2+4*t+1,2*t^2+8*t-1,-3*t-3)
  | 8 => (1,1,1)
  | 9 => (-6*t^2-15*t+3,-9*t^2-27*t+9,-3*t^2+6*t+6)
  | 10 => (-t^2-4*t+2,0,-3)
  | _ => (9,-6*t^2-33*t+12,3*t^2+12*t-6)
end C18_2498
namespace C18_2527
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (1,0,t)
  | 4 => (0,1,0)
  | 5 => (1,1,1)
  | 6 => (-1,-t,-t)
  | 7 => (0,1,-t+1)
  | 8 => (-t,-t+1,-t)
  | 9 => (-t,-t^2,t^3-2*t^2+t-1)
  | 10 => (-t^4+2*t^3-3*t^2+3*t-1,-t^4+2*t^3-2*t^2+2*t-1,-t^4+t^3-t^2+t)
  | _ => (t-1,-t^4+2*t^3-2*t^2+2*t-1,-t^4+t^3+1)
end C18_2527
namespace C18_2528
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (1,0,t^2+3*t+2)
  | 4 => (0,1,0)
  | 5 => (1,1,1)
  | 6 => (t+1,t,t)
  | 7 => (0,t,t^2+3*t+2)
  | 8 => (t^2+2*t+2,t^2+3*t+2,2*t^2+5*t+4)
  | 9 => (-t-1,-t,-t-1)
  | 10 => (-2*t^2-3*t-2,-t^2-t,-4*t^2-7*t-4)
  | _ => (t^2+3*t+2,-t^2-2*t-2,t^2+t)
end C18_2528
namespace C18_2587
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (0,1,0)
  | 4 => (1,1,1)
  | 5 => (1,0,t)
  | 6 => (0,-1,t-1)
  | 7 => (-t,-t+1,-t)
  | 8 => (1,t,t)
  | 9 => (-t,-t+1,-t^2-t)
  | 10 => (t^2-t+1,-t^2+t,1)
  | _ => (-t^2-1,-t^2-t,-t)
end C18_2587
namespace C18_2588
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (0,1,0)
  | 4 => (1,1,1)
  | 5 => (1,0,-2*t+3)
  | 6 => (0,t,1)
  | 7 => (t-1,-1,t-2)
  | 8 => (t-1,t-2,t-2)
  | 9 => (-t+1,1,-t+3)
  | 10 => (1,t-2,-2*t+3)
  | _ => (-t+2,-t+3,-t+2)
end C18_2588
namespace C18_4701
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (2*t^3+4*t^2+3*t+1,2*t^3+2*t^2+t,t^3+2*t^2+t)
  | 5 => (1,1,1)
  | 6 => (t^4+3*t^3+3*t^2+t,t^4+t^3+t^2,t^4+2*t^3+t^2)
  | 7 => (t+1,t,t)
  | 8 => (t^4+3*t^3+3*t^2+t,t^4+t^3+t^2,t^3+t^2)
  | 9 => (t^4+2*t^3+t^2,t^4+t^3+t^2,t^4+2*t^3+t^2)
  | 10 => (2*t^3+2*t^2+t,0,t^3+t^2)
  | _ => (0,2*t^3+2*t^2+t,t^3+2*t^2+t)
end C18_4701
namespace C18_5241

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def T : List Row := [(0,1,2),(0,3,4),(0,5,11),(0,6,9),(0,8,10),(1,3,10),(1,4,5),(1,6,7),(2,3,11),(2,4,9),(2,5,7),(2,6,10),(3,5,6),(3,7,8),(4,6,8),(4,7,11),(5,8,9),(7,9,10)]
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def ops : List (Step I) := [.meet 0 1 2 3 4,.line 5 1 4 0,.meet 11 0 5 2 3,.meet 7 2 5 11 4,.meet 6 7 1 3 5,.meet 8 3 7 4 6,.meet 9 0 6 2 4,.meet 10 0 8 1 3]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pack : Classify.Twelve.Packing T := by
  unfold Classify.Twelve.Packing
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem base : Base T 1 2 3 4 := by
  exact ⟨0,by decide +kernel,by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem plan_ok : plan T [1,2,3,4] ops := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def q (x : K) := run (start 1 2 3) [x] ops

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def raw (x : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (1,1,1)
  | 5 => (x+1,x,x)
  | 6 => (-x^3-2*x^2-2*x-1,-x^3-x^2-x,-x^3)
  | 7 => (-x^2-x,-x^2-x-1,-x^2)
  | 8 => (-x^4-2*x^3-2*x^2-x,-x^4-2*x^3-3*x^2-2*x-1,-x^4-2*x^3-4*x^2-3*x-1)
  | 9 => (x^3,x^3-x^2-x-1,x^3)
  | 10 => (x^2+x+1,0,-x^4-2*x^3-4*x^2-3*x-1)
  | _ => (0,1,-x)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (1,1,1)
  | 5 => (t+1,t,t)
  | 6 => (-t^3-2*t^2-2*t-1,-t^3-t^2-t,-t^3)
  | 7 => (-t^2-t,-t^2-t-1,-t^2)
  | 8 => (-t^4-2*t^3-2*t^2-t,-t^4-2*t^3-3*t^2-2*t-1,-t^4-2*t^3-4*t^2-3*t-1)
  | 9 => (t^3,t^3-t^2-t-1,t^3)
  | 10 => (t^2+t+1,0,-t^4-2*t^3-4*t^2-3*t-1)
  | _ => (0,1,-t)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem raw_eq (x : K) (i : I) : q x i = raw x i := by
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [q,ops,run,start,Step.write,Step.supply,Step.out,Step.cost,
      e₁,e₂,e₃,ones,add,scale,raw,cross,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem fit1 (x : K) : vol (raw x 2) (raw x 6) (raw x 10) = -x^7-4*x^6-11*x^5-17*x^4-18*x^3-12*x^2-5*x-1 := by
  simp [vol,raw,show (6:I).val=6 from rfl,show (10:I).val=10 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem fit2 (x : K) : vol (raw x 5) (raw x 8) (raw x 9) = -x^6-4*x^5-10*x^4-14*x^3-11*x^2-5*x-1 := by
  simp [vol,raw,show (5:I).val=5 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl] <;> grind

variable [Lean.Grind.IsCharP K 0]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem eliminate (x : K) (_hx : x ≠ 0)
    (h1 : vol (q x 2) (q x 6) (q x 10) = 0)
    (h2 : vol (q x 5) (q x 8) (q x 9) = 0)
    : x^5+3*x^4+7*x^3+7*x^2+4*x+1 = 0 := by
  simp only [raw_eq,fit1,fit2] at h1 h2
  grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem table_eq (x : K) (_hx : x ≠ 0) (_hg0 : x^5+3*x^4+7*x^3+7*x^2+4*x+1 = 0)
    (i : I) : ∃ u : K, u ≠ 0 ∧ table x i = scale u (q x i) := by
  rw [raw_eq]
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨1,by grind,?_⟩
  all_goals simp [raw,table,scale,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem covered : Claim (K:=K) T table (fun t => t^5+3*t^4+7*t^3+7*t^2+4*t+1 = 0) := by
  intro p hh
  obtain ⟨us,M,hl,hu,hm,he,hZ⟩ := from_packing3 hh base plan_ok
  change us.length = 1 at hl
  obtain ⟨x,rfl⟩ := single hl
  have e1 := hh 2 6 10 (by decide +kernel) 10
  have e2 := hh 5 8 9 (by decide +kernel) 9
  simp only [det_vol] at e1 e2
  have hg0 := eliminate x (hu x (by simp))
    ((hZ 2 6 10).mpr (e1.mpr (by simp)))
    ((hZ 5 8 9).mpr (e2.mpr (by simp)))
  refine ⟨x,M,hg0,hm,?_⟩
  intro i
  exact rescale (table_eq x (hu x (by simp)) hg0 i) (he i)

end C18_5241
namespace C18_5243

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def T : List Row := [(0,1,2),(0,3,4),(0,5,11),(0,6,8),(0,9,10),(1,3,5),(1,4,6),(1,7,10),(2,3,11),(2,4,5),(2,6,10),(2,7,9),(3,6,7),(3,8,10),(4,7,11),(4,8,9),(5,6,9),(5,7,8)]
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def ops : List (Step I) := [.meet 0 1 2 3 4,.meet 5 1 3 2 4,.meet 11 0 5 2 3,.line 6 1 4 0,.meet 7 3 6 11 4,.meet 8 0 6 5 7,.meet 9 2 7 4 8,.meet 10 0 9 1 7]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pack : Classify.Twelve.Packing T := by
  unfold Classify.Twelve.Packing
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem base : Base T 1 2 3 4 := by
  exact ⟨0,by decide +kernel,by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem plan_ok : plan T [1,2,3,4] ops := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def q (x : K) := run (start 1 2 3) [x] ops

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def raw (x : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (1,1,1)
  | 5 => (1,0,1)
  | 6 => (x+1,x,x)
  | 7 => (-x-1,-x,-x-2)
  | 8 => (-x^2-1,-x^2+x,-x^2-x)
  | 9 => (-x^2+1,-x^2+x+2,-x^2-x+2)
  | 10 => (x^3+2*x^2+x+2,x^3+x^2-2*x,x^3+3*x^2-4)
  | _ => (0,1,-1)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (1,1,1)
  | 5 => (1,0,1)
  | 6 => (t+1,t,t)
  | 7 => (-t-1,-t,-t-2)
  | 8 => (-t-2,-1,-2*t-1)
  | 9 => (-t,1,-2*t+1)
  | 10 => (5*t+5,t+2,5*t)
  | _ => (0,1,-1)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem raw_eq (x : K) (i : I) : q x i = raw x i := by
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [q,ops,run,start,Step.write,Step.supply,Step.out,Step.cost,
      e₁,e₂,e₃,ones,add,scale,raw,cross,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem fit1 (x : K) : vol (raw x 5) (raw x 6) (raw x 9) = -2*x^2+2*x+2 := by
  simp [vol,raw,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (9:I).val=9 from rfl] <;> grind

variable [Lean.Grind.IsCharP K 0]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem eliminate (x : K) (_hx : x ≠ 0)
    (h1 : vol (q x 5) (q x 6) (q x 9) = 0)
    : x^2-x-1 = 0 := by
  simp only [raw_eq,fit1] at h1
  grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem table_eq (x : K) (_hx : x ≠ 0) (_hg0 : x^2-x-1 = 0)
    (i : I) : ∃ u : K, u ≠ 0 ∧ table x i = scale u (q x i) := by
  rw [raw_eq]
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨1,by grind,?_⟩
  all_goals simp [raw,table,scale,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem covered : Claim (K:=K) T table (fun t => t^2-t-1 = 0) := by
  intro p hh
  obtain ⟨us,M,hl,hu,hm,he,hZ⟩ := from_packing3 hh base plan_ok
  change us.length = 1 at hl
  obtain ⟨x,rfl⟩ := single hl
  have e1 := hh 5 6 9 (by decide +kernel) 9
  simp only [det_vol] at e1
  have hg0 := eliminate x (hu x (by simp))
    ((hZ 5 6 9).mpr (e1.mpr (by simp)))
  refine ⟨x,M,hg0,hm,?_⟩
  intro i
  exact rescale (table_eq x (hu x (by simp)) hg0 i) (he i)

end C18_5243
namespace C18_5253
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (1,t,2*t-1)
  | 4 => (1,0,2*t-1)
  | 5 => (2*t^2-1,2*t^2-t,4*t^2-4*t+1)
  | 6 => (0,1,0)
  | 7 => (2*t^2-1,2*t^2-t,2*t^2-1)
  | 8 => (-4*t^4+2*t^3+2*t^2+2*t-2,-4*t^4+4*t^3+2*t^2-2*t,-4*t^4+2*t^3+8*t^2-8*t+2)
  | 9 => (1,1,1)
  | 10 => (2*t^3-2*t^2+2*t-1,4*t^3-4*t^2+t,4*t^3-2*t^2-2*t+1)
  | _ => (-t+1,-t^2+t,4*t^3-8*t^2+5*t-1)
end C18_5253
namespace C18_6056
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (0,-1,-1)
  | 4 => (0,1,0)
  | 5 => (1,1,1)
  | 6 => (1,0,-1)
  | 7 => (t,t+1,t)
  | 8 => (-t,-t-1,-t-2)
  | 9 => (-t,t+1,t)
  | 10 => (-8*t-2,-4*t,-4*t-2)
  | _ => (8*t+2,4*t,6*t)
end C18_6056
namespace C18_8302
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (0,1,0)
  | 4 => (t-1,1,1)
  | 5 => (1,1,1)
  | 6 => (1,t,t+1)
  | 7 => (0,-t,-t-1)
  | 8 => (-1,-2,-t-1)
  | 9 => (-t-1,-2*t,-t-1)
  | 10 => (-t+1,0,1)
  | _ => (-2*t,-4*t,-2*t-2)
end C18_8302
namespace C18_9099
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (1,1,1)
  | 5 => (1,0,1)
  | 6 => (t-1,-1,t)
  | 7 => (t-1,t,t)
  | 8 => (-2*t+1,-t,-2*t)
  | 9 => (5*t-3,3*t-2,4*t-2)
  | 10 => (-2*t,-t,-t+1)
  | _ => (0,-t,-2*t)
end C18_9099
namespace C18_9772
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (0,1,0)
  | 4 => (1,1,1)
  | 5 => (-1,0,1)
  | 6 => (-t+1,1,t+1)
  | 7 => (t+1,1,-t-1)
  | 8 => (-t-1,-1,-t-1)
  | 9 => (-2*t^2+2,2,2*t^2+4*t+2)
  | 10 => (t^2-1,-t-1,t^2+2*t+1)
  | _ => (0,-1,-1)
end C18_9772
namespace C19_238
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (1,1,1)
  | 4 => (0,1,t)
  | 5 => (t,1,t)
  | 6 => (0,1,0)
  | 7 => (7*t-4,2*t-1,-3*t+2)
  | 8 => (-2*t+1,-t,t-1)
  | 9 => (10*t-6,7*t-4,-10*t+6)
  | 10 => (-t+1,0,t-1)
  | _ => (2*t-1,t,t)
end C19_238
namespace C19_488
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (1,t+1,1)
  | 5 => (t,t^2+t,-1)
  | 6 => (1,1,1)
  | 7 => (-t,0,1)
  | 8 => (-t^2-t-1,-t-1,-1)
  | 9 => (t^4+t^3+t^2,t^3+t^2,t^4+2*t^3+2*t^2)
  | 10 => (-t^2-t-1,-1,-1)
  | _ => (0,-t^2-t,1)
end C19_488
namespace C19_491
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def table (t : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (t,t^2+t,t+1)
  | 5 => (1,t+1,1)
  | 6 => (1,1,1)
  | 7 => (2*t+1,t^2+2*t+1,t+1)
  | 8 => (t,0,t+1)
  | 9 => (-2*t^3-t^2,-t^4-2*t^3-t^2,-2*t^3-2*t^2)
  | 10 => (2*t+1,t+1,t+1)
  | _ => (0,-t,-1)
end C19_491

end Audit.Rows
end

-- From searchRealized.lean
section
/- SPDX-License-Identifier: MIT
Generated by search_realized.py. Each finite input has an attestation in
searchRetained.lean, and every referenced parameter proof is checked here. -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Audit.Rows
open Circles.ExactNormalize (vol vol_eq det3 rep rep_vol Matrix3)

variable {K : Type} [Lean.Grind.Field K]

def Model.points : Model → K → V → Triple K
  | .c18_1673 => C18_1673.table
  | .c18_2498 => C18_2498.table
  | .c18_2527 => C18_2527.table
  | .c18_2528 => C18_2528.table
  | .c18_2587 => C18_2587.table
  | .c18_2588 => C18_2588.table
  | .c18_4701 => C18_4701.table
  | .c18_5241 => C18_5241.table
  | .c18_5243 => C18_5243.table
  | .c18_5253 => C18_5253.table
  | .c18_6056 => C18_6056.table
  | .c18_8302 => C18_8302.table
  | .c18_9099 => C18_9099.table
  | .c18_9772 => C18_9772.table
  | .c19_238 => C19_238.table
  | .c19_488 => C19_488.table
  | .c19_491 => C19_491.table

def Model.condition : Model → K → Prop
  | .c18_1673 => (fun t => t^3-2*t^2+t-1 = 0)
  | .c18_2498 => (fun t => t^3+6*t^2+3*t-1 = 0)
  | .c18_2527 => (fun t => t^5-2*t^4+3*t^3-3*t^2+t-1 = 0)
  | .c18_2528 => (fun t => t^3+5*t^2+7*t+4 = 0)
  | .c18_2587 => (fun t => t^3-2*t^2+t-1 = 0)
  | .c18_2588 => (fun t => t^2-t-1 = 0)
  | .c18_4701 => (fun _ => True)
  | .c18_5241 => (fun t => t^5+3*t^4+7*t^3+7*t^2+4*t+1 = 0)
  | .c18_5243 => (fun t => t^2-t-1 = 0)
  | .c18_5253 => (fun t => 2*t^3-2*t^2+2*t-1 = 0)
  | .c18_6056 => (fun t => t^2+4*t+1 = 0)
  | .c18_8302 => (fun t => t^2-t-1 = 0)
  | .c18_9099 => (fun t => t^2+t-1 = 0)
  | .c18_9772 => (fun _ => True)
  | .c19_238 => (fun t => t^2-4*t+2 = 0)
  | .c19_488 => (fun _ => True)
  | .c19_491 => (fun _ => True)

def Model.fits (m : Model) (S : V → Triple K) : Prop :=
  ∀ a b c, distinct3 a b c →
    (d3 (S a) (S b) (S c) = 0 ↔
      _root_.Orchard.Appears m.table a b c ∨ (a ∈ m.extra ∧ b ∈ m.extra ∧ c ∈ m.extra))

def Model.admissible (m : Model) (t : K) : Prop :=
  m.condition t ∧ m.fits (m.points t) ∧ m.rank ∈ activeSlice

def change (S U : V → Triple K) (M : Matrix3 K) : Prop :=
  det3 M ≠ 0 ∧ ∀ i, ∃ s : K, s ≠ 0 ∧ U i = rep M s (S i)

theorem change.same_lines {S U : V → Triple K} {M : Matrix3 K} (h : change S U M)
    (a b c : V) : d3 (U a) (U b) (U c) = 0 ↔ d3 (S a) (S b) (S c) = 0 := by
  obtain ⟨x,hx,ea⟩ := h.2 a
  obtain ⟨y,hy,eb⟩ := h.2 b
  obtain ⟨z,hz,ec⟩ := h.2 c
  have hm := h.1
  rw [← vol_eq, ← vol_eq _ _ (S c),ea,eb,ec,rep_vol]
  grind

theorem exceptional (t : K) (ht : Model.c18_8302.condition t) :
    let S := Model.c18_8302.points t
    d3 (S 0) (S 7) (S 10) = 0 ∧ d3 (S 0) (S 7) (S 11) = 0 := by
  change t^2-t-1 = 0 at ht
  simp [Model.points, C18_8302.table,d3,d2,show (7:V).val=7 from rfl,
    show (10:V).val=10 from rfl,show (11:V).val=11 from rfl]
  grind

variable [Lean.Grind.IsCharP K 0]


theorem Model.covered (m : Model) (ha : m.rank ∈ activeSlice) :
    Claim (K:=K) m.table m.points m.condition := by
  cases m
  · exact False.elim ((by decide +kernel : Model.c18_1673.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_2498.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_2527.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_2528.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_4701.rank ∉ activeSlice) ha)
  · exact C18_5241.covered
  · exact C18_5243.covered
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c19_488.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c19_491.rank ∉ activeSlice) ha)

variable {P : Idx → Vec K} {i : Idx} {e : Others i} {S : V → Triple K}

theorem Model.realized (m : Model) (ha : m.rank ∈ activeSlice) (C : Chart P i e S)
    (hl : valence P i = m.level) (he : exactOn3 S m.table) :
    ∃ (t : K) (M : Matrix3 K), m.admissible t ∧ change S (m.points t) M ∧ m.fits S := by
  obtain ⟨t,M,hc,hm,hr⟩ := m.covered ha S (Audit.Bridge.exactOn_iff.mpr he)
  have H : change S (m.points t) M := ⟨hm,hr⟩
  have h₄ : m = .c18_8302 →
      d3 (S 0) (S 7) (S 10) = 0 ∧ d3 (S 0) (S 7) (S 11) = 0 := by
    intro h
    subst m
    rw [← H.same_lines,← H.same_lines 0 7 11]
    exact exceptional t hc
  have hS : m.fits S := fun _ _ _ h => m.incidences ha C hl he h₄ h
  exact ⟨t,M,⟨hc,(fun a b c h => (H.same_lines a b c).trans (hS _ _ _ h)),ha⟩,H,hS⟩
end Circles.Space.Retained
end

-- From searchOrbit.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Classify.Twelve

def fetch (p : List V) (r : V) : V := p[r.val]?.getD r

def sort3 (a b c : V) : Tri :=
  if a < b then
    if b < c then (a,b,c) else if a < c then (a,c,b) else (c,a,b)
  else
    if a < c then (b,a,c) else if b < c then (b,c,a) else (c,b,a)

def preserves (T : List Tri) (p : List V) : Bool :=
  decide (((List.finRange 12).map (fetch p)).Nodup) &&
  T.all fun t => T.contains (sort3 (fetch p t.1) (fetch p t.2.1) (fetch p t.2.2))

def checkMoves (T : List Tri) (R : List V) (M : List (List V)) : Bool :=
  (M.all (preserves T)) && (List.finRange 12).all (fun r =>
    R.contains r || M.any fun p => R.any fun s => fetch p s == r)

def moves (T : List Tri) (R : List V) : Prop :=
  ∀ r : V, ∃ s ∈ R, ∃ g : V → V, g s = r ∧ Function.Injective g ∧
    ∀ a b c, (a,b,c) ∈ T → _root_.Orchard.Appears T (g a) (g b) (g c)

theorem preserves_sound {T : List Tri} {p : List V} (h : preserves T p = true) :
    Function.Injective (fetch p) ∧
      ∀ a b c, (a,b,c) ∈ T → _root_.Orchard.Appears T (fetch p a) (fetch p b) (fetch p c) := by
  obtain ⟨hn,hc⟩ := Bool.and_eq_true _ _ |>.mp h
  have hd := of_decide_eq_true hn
  constructor
  · intro u v he
    have hu : u.val < ((List.finRange 12).map (fetch p)).length := by simp
    have hv : v.val < ((List.finRange 12).map (fetch p)).length := by simp
    have hh := @List.Nodup.circle_getElem_inj _ _ _ _ hd hu hv
    apply Fin.ext
    apply hh.mp
    simpa using he
  · intro a b c ht
    have e := List.contains_iff_mem.mp (List.all_eq_true.mp hc _ ht)
    simp only at e
    unfold sort3 at e
    unfold _root_.Orchard.Appears
    split at e <;> split at e <;> first | grind | split at e <;> grind

theorem checkMoves_sound {T : List Tri} {R : List V} {M : List (List V)}
    (h : checkMoves T R M = true) : moves T R := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
  intro r
  have e := List.all_eq_true.mp hb r (List.mem_finRange r)
  rcases (Bool.or_eq_true _ _).mp e with e|e
  · exact ⟨r,List.contains_iff_mem.mp e,id,rfl,fun _ _ h => h,fun _ _ _ h => Or.inl h⟩
  · obtain ⟨p,hp,he⟩ := List.any_eq_true.mp e
    obtain ⟨s,hs,hh⟩ := List.any_eq_true.mp he
    exact ⟨s,hs,fetch p,eq_of_beq hh,preserves_sound (List.all_eq_true.mp ha p hp)⟩

end Circles.Space.Retained
end

-- From searchRoots.lean
section
/- SPDX-License-Identifier: MIT
Generated by search_orbit.py. The witnesses are checked by the kernel.
Only coverage is required, not completeness of an automorphism group. -/
namespace Circles.Space.Retained
open Classify.Twelve


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def Model.roots : Model → List V
  | .c18_1673 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | .c18_2498 => [0, 3, 6, 9]
  | .c18_2527 => [0, 3, 6, 9]
  | .c18_2528 => [0, 3, 6, 9]
  | .c18_2587 => [0, 3, 6, 9]
  | .c18_2588 => [0, 3, 6, 9]
  | .c18_4701 => [0, 1, 8]
  | .c18_5241 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | .c18_5243 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | .c18_5253 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | .c18_6056 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | .c18_8302 => [0, 1, 3, 10]
  | .c18_9099 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | .c18_9772 => [0, 9]
  | .c19_238 => [0, 2, 3, 6, 7, 9, 11]
  | .c19_488 => [0, 1, 9]
  | .c19_491 => [0, 9]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private def witnesses : Model → List (List V)
  | .c18_1673 => []
  | .c18_2498 => [[1, 2, 0, 5, 3, 4, 7, 8, 6, 11, 9, 10], [2, 0, 1, 4, 5, 3, 8, 6, 7, 10, 11, 9]]
  | .c18_2527 => [[1, 2, 0, 5, 3, 4, 7, 8, 6, 11, 9, 10], [2, 0, 1, 4, 5, 3, 8, 6, 7, 10, 11, 9]]
  | .c18_2528 => [[1, 2, 0, 5, 3, 4, 7, 8, 6, 11, 9, 10], [2, 0, 1, 4, 5, 3, 8, 6, 7, 10, 11, 9]]
  | .c18_2587 => [[1, 2, 0, 5, 3, 4, 7, 8, 6, 11, 9, 10], [2, 0, 1, 4, 5, 3, 8, 6, 7, 10, 11, 9]]
  | .c18_2588 => [[1, 2, 0, 5, 3, 4, 7, 8, 6, 11, 9, 10], [2, 0, 1, 4, 5, 3, 8, 6, 7, 10, 11, 9]]
  | .c18_4701 => [[7, 3, 4, 6, 5, 2, 1, 11, 9, 10, 8, 0], [11, 5, 6, 2, 1, 3, 4, 0, 10, 8, 9, 7], [0, 2, 1, 4, 3, 6, 5, 7, 8, 9, 10, 11], [7, 4, 3, 5, 6, 1, 2, 11, 9, 10, 8, 0], [11, 6, 5, 1, 2, 4, 3, 0, 10, 8, 9, 7]]
  | .c18_5241 => []
  | .c18_5243 => []
  | .c18_5253 => []
  | .c18_6056 => []
  | .c18_8302 => [[7, 8, 2, 5, 6, 3, 4, 0, 1, 9, 11, 10], [7, 9, 8, 4, 3, 5, 6, 0, 2, 1, 10, 11], [7, 2, 1, 3, 4, 6, 5, 0, 9, 8, 10, 11], [0, 9, 1, 6, 5, 3, 4, 7, 2, 8, 11, 10]]
  | .c18_9099 => []
  | .c18_9772 => [[3, 4, 5, 8, 7, 6, 0, 1, 2, 10, 11, 9], [6, 7, 8, 0, 1, 2, 5, 4, 3, 11, 9, 10], [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11], [2, 0, 1, 4, 5, 3, 7, 8, 6, 9, 10, 11], [4, 3, 5, 8, 6, 7, 0, 2, 1, 10, 11, 9], [5, 3, 4, 7, 6, 8, 1, 2, 0, 10, 11, 9], [7, 6, 8, 0, 2, 1, 5, 3, 4, 11, 9, 10], [8, 6, 7, 1, 2, 0, 4, 3, 5, 11, 9, 10]]
  | .c19_238 => [[1, 0, 4, 5, 2, 3, 6, 8, 7, 10, 9, 11]]
  | .c19_488 => [[4, 3, 5, 1, 0, 2, 8, 7, 6, 10, 9, 11], [7, 6, 8, 2, 0, 1, 5, 4, 3, 11, 9, 10], [0, 2, 1, 5, 4, 3, 8, 7, 6, 9, 10, 11], [4, 5, 3, 2, 0, 1, 6, 7, 8, 10, 9, 11], [7, 8, 6, 1, 0, 2, 3, 4, 5, 11, 9, 10]]
  | .c19_491 => [[3, 4, 5, 0, 1, 2, 6, 8, 7, 10, 9, 11], [6, 7, 8, 0, 2, 1, 3, 5, 4, 11, 9, 10], [1, 0, 2, 3, 5, 4, 8, 7, 6, 9, 10, 11], [2, 0, 1, 4, 5, 3, 8, 6, 7, 9, 10, 11], [4, 3, 5, 0, 2, 1, 7, 8, 6, 10, 9, 11], [5, 3, 4, 1, 2, 0, 7, 6, 8, 10, 9, 11], [7, 6, 8, 0, 1, 2, 4, 5, 3, 11, 9, 10], [8, 6, 7, 2, 1, 0, 4, 3, 5, 11, 9, 10]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def models : List Model := [.c18_1673,.c18_2498,.c18_2527,.c18_2528,.c18_2587,.c18_2588,.c18_4701,.c18_5241,.c18_5243,.c18_5253,.c18_6056,.c18_8302,.c18_9099,.c18_9772,.c19_238,.c19_488,.c19_491]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem models_unique : models.Nodup ∧ ∀ m : Model, m ∈ models := by
  constructor
  · simp [models]
  · intro m
    cases m <;> simp [models]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Model.roots_nodup (m : Model) : m.roots.Nodup := by
  cases m <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem root_count : (models.map Model.roots).flatten.length = 113 ∧
    (models.map fun _ => List.finRange 12).flatten.length = 204 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Model.moves (m : Model) : Retained.moves m.table m.roots := by
  apply checkMoves_sound (M:=witnesses m)
  cases m <;> decide +kernel

end Circles.Space.Retained
end

-- From searchRooted.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve
open Circles.ExactNormalize (Matrix3)

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {P : Idx → Vec K} {i : Idx}
    {e : Others i} {S : V → Triple K}

/- The move is applied before solving for the parameter. The new parameter
    need not equal any parameter for the initial labeling. -/
theorem Model.rooted (m : Model) (hact : m.rank ∈ activeSlice) (h : noLines P) (C : Chart P i e S)
    (hl : valence P i = m.level) {f : V → V} (hf : Function.Injective f)
    (hm : ∀ a b c, (a,b,c) ∈ m.table → _root_.Orchard.Appears (allLines S) (f a) (f b) (f c))
    (r : V) :
    ∃ s ∈ m.roots, ∃ g : V → V, Function.Injective g ∧ g s = r ∧
      ∃ (t : K) (M : Matrix3 K), m.admissible t ∧
        change (S ∘ g) (m.points t) M ∧ m.fits (S ∘ g) := by
  obtain ⟨p,hp⟩ := onto_finite hf r
  obtain ⟨s,hs,q,hqs,hq,ha⟩ := m.moves p
  have h₁ := Audit.Bridge.pullback3 (Audit.Bridge.exactOn_iff.mpr C.exact) hf hm
  have h₂ := Audit.Bridge.pullback3 h₁ hq ha
  refine ⟨s,hs,f ∘ q,hf.comp hq,by simp [hqs,hp],?_⟩
  exact m.realized hact (C.reindex h (hf.comp hq)) hl (Audit.Bridge.exactOn_iff.mp h₂)
end Circles.Space.Retained
end

-- From CirclesRatios.lean
section
/- Signed determinants and cross ratios for the matched direction pencils.
   The brackets use exactly the order [i,b][c,a] and [i,a][c,b]. -/
namespace Circles.Ratios
open Lean.Grind ExactNormalize
variable {K I : Type} [Lean.Grind.Field K]

def det2 (v w : Point K) : K := v.1*w.2 - v.2*w.1
def times (k : K) (v : Point K) : Point K := (k*v.1,k*v.2)

theorem det_times (v w : Point K) (s t : K) :
    det2 (times s v) (times t w) = s*t*det2 v w := by
  simp only [times,det2]; grind
def xCoord (B : I → I → K) (a b c i : I) := B i b * B c a
def yCoord (B : I → I → K) (a b c i : I) := B i a * B c b
structure Projective (L R : I → I → K) : Prop where
  zero_iff : ∀ i j, L i j = 0 ↔ R i j = 0
  sameXY : ∀ a b c i, ∃ k : K, k ≠ 0 ∧ xCoord L a b c i = k * xCoord R a b c i ∧
    yCoord L a b c i = k * yCoord R a b c i

variable {L R S : I → I → K}
theorem Projective.trans (u : Projective L R) (v : Projective R S) : Projective L S := by
  refine ⟨fun i j => (u.zero_iff i j).trans (v.zero_iff i j),?_⟩
  intro a b c i
  obtain ⟨k,hk,hx,hy⟩ := u.sameXY a b c i
  obtain ⟨l,hl,hx',hy'⟩ := v.sameXY a b c i
  exact ⟨k*l,by grind,by rw [hx,hx']; grind,by rw [hy,hy']; grind⟩

theorem Projective.symm (u : Projective L R) : Projective R L := by
  refine ⟨fun i j => (u.zero_iff i j).symm,?_⟩
  intro a b c i
  obtain ⟨k,hk,hx,hy⟩ := u.sameXY a b c i
  have := Lean.Grind.Field.mul_inv_cancel hk
  exact ⟨k⁻¹,by grind,by rw [hx]; grind,by rw [hy]; grind⟩

theorem Projective.ratio (h : Projective L R) (a b c i : I)
    (hia : L i a ≠ 0) (hcb : L c b ≠ 0) :
    yCoord L a b c i ≠ 0 ∧ yCoord R a b c i ≠ 0 ∧
    xCoord L a b c i / yCoord L a b c i = xCoord R a b c i / yCoord R a b c i := by
  have hl : yCoord L a b c i ≠ 0 := by unfold yCoord; grind
  obtain ⟨k,hk,hx,hy⟩ := h.sameXY a b c i
  have hr : yCoord R a b c i ≠ 0 := by grind
  refine ⟨hl,hr,?_⟩
  have h₁ : xCoord L a b c i / yCoord L a b c i * yCoord L a b c i = xCoord L a b c i :=
    Lean.Grind.Field.div_mul_cancel hl
  have h₂ : xCoord R a b c i / yCoord R a b c i * yCoord R a b c i = xCoord R a b c i :=
    Lean.Grind.Field.div_mul_cancel hr
  grind

def bracket (o : V3 K) (p : I → V3 K) (i j : I) := vol o (p i) (p j)

/- Row scales and changes of projective frame can be different in the two charts. -/
theorem Projective.change (o : V3 K) (p : I → V3 K)
    (M : Matrix3 K) (s : K) (t : I → K) (hm : det3 M ≠ 0)
    (hs : s ≠ 0) (ht : ∀ i, t i ≠ 0) :
    Projective (bracket (rep M s o) (fun i => rep M (t i) (p i))) (bracket o p) := by
  constructor
  · intro i j
    unfold bracket
    rw [rep_vol]
    have hi := ht i
    have hj := ht j
    grind
  · intro a b c i
    refine ⟨s*s*det3 M*det3 M*t a*t b*t c*t i,?_,?_,?_⟩
    · have ha := ht a
      have hb := ht b
      have hc := ht c
      have hi := ht i
      grind
    · unfold xCoord bracket
      rw [rep_vol,rep_vol]
      grind
    · unfold yCoord bracket
      rw [rep_vol,rep_vol]
      grind

theorem Projective.pivot (h : Projective L R) (a b c i : I)
    (hca : L c a ≠ 0) (hcb : L c b ≠ 0)
    (hblock : L i a = 0 → L i b ≠ 0) :
    (L i a = 0 → xCoord L a b c i ≠ 0 ∧ xCoord R a b c i ≠ 0) ∧
    (L i a ≠ 0 → yCoord L a b c i ≠ 0 ∧ yCoord R a b c i ≠ 0) := by
  obtain ⟨k,hk,hx,hy⟩ := h.sameXY a b c i
  constructor
  · intro e
    have h₀ := hblock e
    have hn : xCoord L a b c i ≠ 0 := by unfold xCoord; grind
    exact ⟨hn, by grind⟩
  · intro e
    exact ⟨(h.ratio a b c i e hcb).1,(h.ratio a b c i e hcb).2.1⟩
def Noncollapsed (L : I → I → K) := ∀ i a b, L a b ≠ 0 → L i a = 0 → L i b ≠ 0

theorem Transport {L R : I → I → K} (h : Projective L R) (hn : Noncollapsed L) :
    Noncollapsed R := by
  intro i a b hab hia hib
  exact hn i a b (fun e => hab ((h.zero_iff _ _).mp e))
    ((h.zero_iff _ _).mpr hia) ((h.zero_iff _ _).mpr hib)

theorem two_lines (i a b : Point K) (hi : i ≠ (0,0))
    (hab : det2 a b ≠ 0) (hia : det2 i a = 0) : det2 i b ≠ 0 := by
  intro hib
  unfold det2 at *
  have hf : i.1 * (a.1*b.2-a.2*b.1) = 0 := by grind
  have hg : i.2 * (a.1*b.2-a.2*b.1) = 0 := by grind
  grind
end Circles.Ratios
end

-- From CirclesDirections.lean
section
/- SPDX-License-Identifier: MIT -/

/- The two ordered lists of representatives may choose different labels
   within a common direction block. The arbitrary label type I also permits
   repeated directions and repeated representatives. -/
namespace Circles.Directions
open Lean.Grind Space Ratios ExactNormalize
variable {K I : Type} [Lean.Grind.Field K]

theorem multiple {u v : Point K} (hu : u ≠ (0,0)) (hv : v ≠ (0,0))
    (e : det2 u v = 0) : ∃ k : K, k ≠ 0 ∧ u = times k v := by
  unfold det2 at e
  by_cases h : v.1 = 0
  · have h₂ : v.2 ≠ 0 := by grind
    have eq : u.2 / v.2 * v.2 = u.2 := Lean.Grind.Field.div_mul_cancel h₂
    refine ⟨u.2/v.2,?_,?_⟩
    · grind
    · unfold times; grind
  · have eq : u.1 / v.1 * v.1 = u.1 := Lean.Grind.Field.div_mul_cancel h
    have eq₂ : u.1 / v.1 * v.2 = u.2 := by grind
    refine ⟨u.1/v.1,?_,?_⟩
    · grind
    · unfold times; grind

theorem proportional (U V : I → Point K)
    (hu : ∀ m, U m ≠ (0,0)) (hv : ∀ m, V m ≠ (0,0))
    (hz : ∀ m, det2 (U m) (V m) = 0) :
    Projective (fun i j => det2 (U i) (U j)) (fun i j => det2 (V i) (V j)) := by
  let h (m : I) := multiple (hu m) (hv m) (hz m)
  let w (m : I) := Classical.choose (h m)
  have hn (m : I) : w m ≠ 0 := (Classical.choose_spec (h m)).1
  have he (m : I) : U m = times (w m) (V m) := (Classical.choose_spec (h m)).2
  have eq (m n : I) : det2 (U m) (U n) = w m * w n * det2 (V m) (V n) := by
    rw [he m,he n,det_times]
  constructor
  · intro m n
    have := hn m
    have := hn n
    rw [eq]
    grind
  · intro a b c m
    refine ⟨w a*w b*w c*w m,?_,?_,?_⟩
    · have := hn a
      have := hn b
      have := hn c
      have := hn m
      grind
    · simp only [xCoord,eq]; grind
    · simp only [yCoord,eq]; grind

structure View (K I : Type) [Lean.Grind.Field K] (i j : Idx) where
  idx : I → Idx
  avoid : ∀ m, idx m ≠ i ∧ idx m ≠ j
  mat : Matrix3 K
  mat_ne : det3 mat ≠ 0
  s : K
  s_ne : s ≠ 0
  t : I → K
  t_ne : ∀ m, t m ≠ 0

variable {i j : Idx} {Q : Idx → Vec K}
def View.ray (v : View K I i j) (Q : Idx → Vec K) (m : I) :=
  direction (Q (v.idx m))

def View.base (v : View K I i j) (Q : Idx → Vec K) (m n : I) :=
  det2 (v.ray Q m) (v.ray Q n)

def View.root (v : View K I i j) : V3 K := rep v.mat v.s (0,0,1)

def View.fromA (v : View K I i j) (Q : Idx → Vec K) (m : I) :=
  rep v.mat (v.t m) (dropA (Q (v.idx m)))
def View.fromB (v : View K I i j) (Q : Idx → Vec K) (m : I) :=
  rep v.mat (v.t m) (dropB (Q (v.idx m)))

def View.leftB (v : View K I i j) (Q : Idx → Vec K) := bracket v.root (v.fromA Q)
def View.rightB (v : View K I i j) (Q : Idx → Vec K) := bracket v.root (v.fromB Q)

theorem View.ray_ne (v : View K I i j) (h : NormalizedPair Q i j) (m : I) :
    v.ray Q m ≠ (0,0) := by
  have := h.pencil _ (v.avoid m).1 (v.avoid m).2
  unfold ray direction
  grind

theorem View.nonsingular (v : View K I i j) (h : NormalizedPair Q i j) :
    Noncollapsed (v.base Q) :=
  fun m _ _ => two_lines _ _ _ (v.ray_ne h m)

theorem View.baseA (v : View K I i j) (Q : Idx → Vec K) :
    Projective (v.leftB Q) (v.base Q) := by
  have eq : v.base Q = bracket (0,0,1) (fun m => dropA (Q (v.idx m))) := by
    funext m n
    simp only [base,ray,direction,bracket,dropA,vol,det2]
    grind
  rw [eq]
  exact Projective.change _ _ v.mat _ _ v.mat_ne v.s_ne v.t_ne

theorem View.baseB (v : View K I i j) (Q : Idx → Vec K) :
    Projective (v.rightB Q) (v.base Q) := by
  have eq : v.base Q = bracket (0,0,1) (fun m => dropB (Q (v.idx m))) := by
    funext m n
    simp only [base,ray,direction,bracket,dropB,vol,det2]
    grind
  rw [eq]
  exact Projective.change _ _ v.mat _ _ v.mat_ne v.s_ne v.t_ne

def Aligned (Q : Idx → Vec K) (v w : View K I i j) : Prop :=
  ∀ m, d4 (Q (v.idx m)) (Q (w.idx m)) (Q j) (Q i) = 0

theorem aligned {v w : View K I i j} (h : NormalizedPair Q i j) (e : Aligned Q v w) :
    Projective (v.leftB Q) (w.rightB Q) ∧ Noncollapsed (v.leftB Q) := by
  have hh : Projective (v.base Q) (w.base Q) := by
    apply proportional _ _ (v.ray_ne h) (w.ray_ne h)
    intro m
    have hm := e m
    rw [h.centerA,h.centerB,d4_ba] at hm
    exact hm
  exact ⟨((v.baseA Q).trans hh).trans (w.baseB Q).symm,
    Transport (v.baseA Q).symm (v.nonsingular h)⟩

end Circles.Directions

namespace Circles.Directions
open Lean.Grind Space Ratios ExactNormalize
variable {K I : Type} [Lean.Grind.Field K] {i j : Idx} {Q : Idx → Vec K} {v w : View K I i j}

theorem block_iff (h : NormalizedPair Q i j) (e : Aligned Q v w) (m n : I) :
    (v.leftB Q m n = 0 ↔ d4 (Q (v.idx m)) (Q (v.idx n)) (Q j) (Q i) = 0) ∧
    (v.leftB Q m n = 0 ↔ w.rightB Q m n = 0) ∧
    (w.rightB Q m n = 0 ↔ d4 (Q (w.idx m)) (Q (w.idx n)) (Q j) (Q i) = 0) := by
  rw [h.centerA,h.centerB,d4_ba,d4_ba]
  exact ⟨(v.baseA Q).zero_iff m n,(aligned h e).1.zero_iff m n,
    (w.baseB Q).zero_iff m n⟩

theorem self_ratio {x : K} (hx : x ≠ 0) : x/x = 1 := by
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.mul_inv_cancel hx]

def coords (o : V3 K) (p : I → V3 K) (a b c m : I) :=
  raw o (p a) (p b) (p c) (p m)

/- The two actually normalized rows have identical leading coordinates.
    Nonzero pivots are included on both sides, even on the first block
    (which is not tested by a finite ratio). -/
theorem matching (h : NormalizedPair Q i j) (e : Aligned Q v w) (a b c m : I)
    (hab : v.leftB Q a b ≠ 0) (hca : v.leftB Q c a ≠ 0) (hcb : v.leftB Q c b ≠ 0)
    (first : Bool) (hf : first = true ↔ v.leftB Q m a = 0) :
    let L := coords v.root (v.fromA Q) a b c m
    let R := coords w.root (w.fromB Q) a b c m
    pivot first L ≠ 0 ∧ pivot first R ≠ 0 ∧
      (normalize first L).1 = (normalize first R).1 ∧
      (normalize first L).2.1 = (normalize first R).2.1 := by
  obtain ⟨p,n⟩ := aligned h e
  cases first
  · have hm : v.leftB Q m a ≠ 0 := by intro f; cases hf.mpr f
    obtain ⟨l,r,xy⟩ := p.ratio a b c m hm hcb
    exact ⟨l,r,xy,(self_ratio l).trans (self_ratio r).symm⟩
  · have hm := hf.mp rfl
    obtain ⟨l,r⟩ := (p.pivot a b c m hca hcb (n m a b hab)).1 hm
    refine ⟨l,r,(self_ratio l).trans (self_ratio r).symm,?_⟩
    change yCoord (v.leftB Q) a b c m / xCoord (v.leftB Q) a b c m =
      yCoord (w.rightB Q) a b c m / xCoord (w.rightB Q) a b c m
    unfold yCoord
    rw [hm,(p.zero_iff m a).mp hm,Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Field.div_eq_mul_inv]
    grind

end Circles.Directions
end

-- From searchAligned.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve
open Circles.ExactNormalize (Matrix3 det3 rep vol)
open Circles.Ratios (Projective Noncollapsed bracket)

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx}

structure Marked (P : Idx → Vec K) (i j : Idx) (project : Vec K → Triple K) where
  m : Model
  labels : Others i
  root : V
  param : K
  mat : Matrix3 K
  scale : V → K
  opposite : labels.index root = j
  mem : root ∈ m.roots
  level : valence P i = m.level
  allowed : m.admissible param
  mat_ne : det3 mat ≠ 0
  scale_ne : ∀ u, scale u ≠ 0
  image : ∀ u, m.points param u = rep mat (scale u) (project (P (labels.index u)))

def Marked.pt {pr : Vec K → Triple K} (A : Marked P i j pr) := A.m.points A.param

theorem Marked.ne {pr : Vec K → Triple K} (A : Marked P i j pr) {x : V} (hx : x ≠ A.root) :
    A.labels.index x ≠ j := by
  exact fun he => hx (A.labels.inj _ _ (he.trans A.opposite.symm))


/- The label permutation sends the marked root to the opposite root, and
    identifies the other eleven entries by their original spatial labels. -/
structure Twins (P : Idx → Vec K) (i j : Idx) where
  left : Marked P i j dropA
  right : Marked P j i dropB
  sync : V → V
  inj : Function.Injective sync
  anchor : sync left.root = right.root
  agree : ∀ u, u ≠ left.root → right.labels.index (sync u) = left.labels.index u

theorem sync_named (A : Marked P i j dropA) (B : Marked P j i dropB) :
    ∃ T : Twins P i j, T.left = A ∧ T.right = B := by
  have ex (u : V) : ∃ v, (u=A.root → v=B.root) ∧ (u≠A.root → B.labels.index v=A.labels.index u) := by
    by_cases hu : u=A.root
    · exact ⟨B.root,fun _ => rfl,fun f => False.elim (f hu)⟩
    · obtain ⟨v,hv⟩ := B.labels.onto _ (A.ne hu)
      exact ⟨v,fun f => False.elim (hu f),fun _ => hv⟩
  obtain ⟨g,hg⟩ := Classical.skolem.mp ex
  have ar := (hg A.root).1 rfl
  have eq (u : V) (hu : g u = B.root) : u=A.root := by
    by_cases hx : u=A.root
    · exact hx
    · have hq := (hg u).2 hx
      rw [hu,B.opposite] at hq
      exact False.elim (A.labels.mem u hq.symm)
  refine ⟨⟨A,B,g,?_,ar,fun u => (hg u).2⟩,rfl,rfl⟩
  intro u v he
  by_cases hu : u=A.root
  · exact hu.trans (eq v (he.symm.trans ((congrArg g hu).trans ar))).symm
  by_cases hv : v=A.root
  · exact (eq u (he.trans ((congrArg g hv).trans ar))).trans hv.symm
  exact A.labels.inj u v (((hg u).2 hu).symm.trans ((congrArg B.labels.index he).trans ((hg v).2 hv)))

theorem sync_exists (A : Marked P i j dropA) (B : Marked P j i dropB) :
    Nonempty (Twins P i j) := by
  obtain ⟨T,_,_⟩ := sync_named A B
  exact ⟨T⟩
end Circles.Space.Retained
end

-- From compatFrame.lean
section
/- SPDX-License-Identifier: MIT
   Generated by compat_frames.py. Ordered blocks use the frames in
   recheck_pairs.Mark, with the four pivot directions first. -/
namespace Circles.Space.Retained
open Classify.Twelve

def Model.blocks (m : Model) (r : V) : List (List V) :=
  let L : List (List (List V)) := match m with
    | .c18_1673 => [
      [[6],[10],[11],[1,3],[2,4],[5,9],[7,8]],
      [[7],[0,3],[2,6],[4,10],[5,11],[8,9]],
      [[8],[9],[11],[0,4],[1,6],[3,10],[5,7]],
      [[8],[0,1],[2,10],[4,5],[6,11],[7,9]],
      [[9],[0,2],[1,10],[3,5],[6,7],[8,11]],
      [[10],[0,9],[1,11],[2,7],[3,4],[6,8]],
      [[0],[1,2],[3,11],[4,7],[5,8],[9,10]],
      [[1],[0,8],[2,5],[3,9],[4,6],[10,11]],
      [[2],[3],[10],[0,7],[1,9],[4,11],[5,6]],
      [[2],[4],[11],[0,5],[1,8],[3,7],[6,10]],
      [[0],[5],[8],[1,4],[2,3],[6,9],[7,11]],
      [[0],[2],[9],[1,5],[3,6],[4,8],[7,10]]]
    | .c18_2498 => [
      [[6],[9],[10],[1,2],[3,8],[4,11],[5,7]],
      [[7],[9],[11],[0,2],[3,10],[4,8],[5,6]],
      [[8],[10],[11],[0,1],[3,6],[4,7],[5,9]],
      [[9],[0,8],[1,10],[2,6],[4,5],[7,11]],
      [[10],[0,11],[1,8],[2,7],[3,5],[6,9]],
      [[11],[0,7],[1,6],[2,9],[3,4],[8,10]],
      [[0],[1,5],[2,3],[4,9],[7,8],[10,11]],
      [[1],[0,5],[2,4],[3,11],[6,8],[9,10]],
      [[2],[0,3],[1,4],[5,10],[6,7],[9,11]],
      [[0],[1],[3],[2,5],[4,6],[7,10],[8,11]],
      [[0],[2],[4],[1,3],[5,8],[6,11],[7,9]],
      [[1],[2],[5],[0,4],[3,7],[6,10],[8,9]]]
    | .c18_2527 => [
      [[6],[9],[10],[1,4],[2,5],[3,8],[7,11]],
      [[7],[9],[11],[0,4],[2,3],[5,6],[8,10]],
      [[8],[10],[11],[0,5],[1,3],[4,7],[6,9]],
      [[9],[0,8],[1,2],[4,6],[5,7],[10,11]],
      [[10],[0,1],[2,7],[3,6],[5,8],[9,11]],
      [[11],[0,2],[1,6],[3,7],[4,8],[9,10]],
      [[0],[1,5],[2,9],[3,4],[7,10],[8,11]],
      [[1],[0,11],[2,4],[3,5],[6,10],[8,9]],
      [[2],[0,3],[1,10],[4,5],[6,11],[7,9]],
      [[0],[1],[3],[2,6],[4,11],[5,10],[7,8]],
      [[0],[2],[4],[1,8],[3,11],[5,9],[6,7]],
      [[1],[2],[5],[0,7],[3,10],[4,9],[6,8]]]
    | .c18_2528 => [
      [[6],[9],[10],[1,4],[2,5],[3,8],[7,11]],
      [[7],[9],[11],[0,4],[2,3],[5,6],[8,10]],
      [[8],[10],[11],[0,5],[1,3],[4,7],[6,9]],
      [[9],[0,8],[1,2],[4,11],[5,10],[6,7]],
      [[10],[0,1],[2,7],[3,11],[5,9],[6,8]],
      [[11],[0,2],[1,6],[3,10],[4,9],[7,8]],
      [[0],[1,5],[2,9],[3,7],[4,8],[10,11]],
      [[1],[0,11],[2,4],[3,6],[5,8],[9,10]],
      [[2],[0,3],[1,10],[4,6],[5,7],[9,11]],
      [[0],[1],[3],[2,6],[4,5],[7,10],[8,11]],
      [[0],[2],[4],[1,8],[3,5],[6,11],[7,9]],
      [[1],[2],[5],[0,7],[3,4],[6,10],[8,9]]]
    | .c18_2587 => [
      [[6],[9],[10],[1,3],[2,4],[5,7],[8,11]],
      [[7],[9],[11],[0,3],[2,5],[4,8],[6,10]],
      [[8],[10],[11],[0,4],[1,5],[3,6],[7,9]],
      [[9],[0,1],[2,6],[4,7],[5,8],[10,11]],
      [[10],[0,2],[1,8],[3,7],[5,6],[9,11]],
      [[11],[0,7],[1,2],[3,8],[4,6],[9,10]],
      [[0],[1,10],[2,3],[4,5],[7,11],[8,9]],
      [[1],[0,5],[2,9],[3,4],[6,11],[8,10]],
      [[2],[0,11],[1,4],[3,5],[6,9],[7,10]],
      [[0],[1],[3],[2,7],[4,11],[5,10],[6,8]],
      [[0],[2],[4],[1,6],[3,11],[5,9],[7,8]],
      [[1],[2],[5],[0,8],[3,10],[4,9],[6,7]]]
    | .c18_2588 => [
      [[6],[9],[10],[1,3],[2,4],[5,7],[8,11]],
      [[7],[9],[11],[0,3],[2,5],[4,8],[6,10]],
      [[8],[10],[11],[0,4],[1,5],[3,6],[7,9]],
      [[9],[0,1],[2,6],[4,11],[5,10],[7,8]],
      [[10],[0,2],[1,8],[3,11],[5,9],[6,7]],
      [[11],[0,7],[1,2],[3,10],[4,9],[6,8]],
      [[0],[1,10],[2,3],[4,7],[5,8],[9,11]],
      [[1],[0,5],[2,9],[3,8],[4,6],[10,11]],
      [[2],[0,11],[1,4],[3,7],[5,6],[9,10]],
      [[0],[1],[3],[2,7],[4,5],[6,11],[8,10]],
      [[0],[2],[4],[1,6],[3,5],[7,11],[8,9]],
      [[1],[2],[5],[0,8],[3,4],[6,9],[7,10]]]
    | .c18_4701 => [
      [[7],[3,5],[4,6],[8,10],[9],[11],[1,2]],
      [[8],[0,2],[3,10],[6,9],[4,11],[5,7]],
      [[8],[0,1],[3,11],[6,7],[4,10],[5,9]],
      [[9],[0,5],[2,11],[4,7],[1,10],[6,8]],
      [[9],[0,6],[1,11],[3,7],[2,10],[5,8]],
      [[10],[0,3],[1,7],[6,11],[2,9],[4,8]],
      [[10],[0,4],[1,9],[3,8],[2,7],[5,11]],
      [[0],[10],[1,5],[2,6],[11],[3,4],[8,9]],
      [[1],[11],[0,10],[4,5],[2],[3,6],[7,9]],
      [[0],[3],[2,5],[7,8],[4],[1,6],[10,11]],
      [[5],[7],[1,3],[9,11],[6],[0,8],[2,4]],
      [[0],[1,4],[2,3],[9,10],[7],[8],[5,6]]]
    | .c18_5241 => [
      [[7],[1,2],[3,4],[5,11],[6,9],[8,10]],
      [[8],[9],[11],[0,2],[3,10],[4,5],[6,7]],
      [[8],[0,1],[3,11],[4,9],[5,7],[6,10]],
      [[9],[0,4],[1,10],[2,11],[5,6],[7,8]],
      [[10],[0,3],[1,5],[2,9],[6,8],[7,11]],
      [[10],[0,11],[1,4],[2,7],[3,6],[8,9]],
      [[11],[0,9],[1,7],[2,10],[3,5],[4,8]],
      [[0],[1,6],[2,5],[3,8],[4,11],[9,10]],
      [[1],[2],[11],[0,10],[3,7],[4,6],[5,9]],
      [[1],[3],[11],[0,6],[2,4],[5,8],[7,10]],
      [[4],[5],[11],[0,8],[1,3],[2,6],[7,9]],
      [[1],[6],[8],[9],[10],[0,5],[2,3],[4,7]]]
    | .c18_5243 => [
      [[7],[1,2],[3,4],[5,11],[6,8],[9,10]],
      [[8],[9],[11],[0,2],[3,5],[4,6],[7,10]],
      [[8],[0,1],[3,11],[4,5],[6,10],[7,9]],
      [[9],[0,4],[1,5],[2,11],[6,7],[8,10]],
      [[10],[0,3],[1,6],[2,5],[7,11],[8,9]],
      [[10],[0,11],[1,3],[2,4],[6,9],[7,8]],
      [[11],[0,8],[1,4],[2,10],[3,7],[5,9]],
      [[0],[1,10],[2,9],[3,6],[4,11],[5,8]],
      [[1],[2],[11],[0,6],[3,10],[4,9],[5,7]],
      [[1],[3],[11],[0,10],[2,7],[4,8],[5,6]],
      [[4],[5],[11],[0,9],[1,7],[2,6],[3,8]],
      [[1],[6],[8],[9],[10],[0,5],[2,3],[4,7]]]
    | .c18_5253 => [
      [[7],[1,6],[2,9],[3,10],[4,8],[5,11]],
      [[8],[9],[11],[0,6],[2,4],[3,5],[7,10]],
      [[8],[0,9],[1,4],[3,11],[5,7],[6,10]],
      [[9],[0,10],[1,5],[2,11],[4,6],[7,8]],
      [[10],[0,8],[1,2],[3,6],[5,9],[7,11]],
      [[10],[0,11],[1,3],[2,7],[4,9],[6,8]],
      [[11],[0,1],[2,10],[3,4],[5,8],[7,9]],
      [[0],[1,10],[2,5],[3,8],[4,11],[6,9]],
      [[1],[2],[11],[0,4],[3,7],[5,6],[9,10]],
      [[1],[3],[11],[0,2],[4,5],[6,7],[8,10]],
      [[4],[5],[11],[0,3],[1,7],[2,6],[8,9]],
      [[1],[6],[8],[9],[10],[0,5],[2,3],[4,7]]]
    | .c18_6056 => [
      [[7],[9],[10],[1,4],[2,5],[3,6],[8,11]],
      [[8],[10],[11],[0,4],[2,6],[3,5],[7,9]],
      [[9],[0,5],[1,6],[3,4],[7,8],[10,11]],
      [[10],[0,6],[1,5],[2,4],[7,11],[8,9]],
      [[11],[0,1],[2,3],[5,7],[6,9],[8,10]],
      [[11],[0,2],[1,3],[4,7],[6,8],[9,10]],
      [[11],[0,3],[1,2],[4,9],[5,8],[7,10]],
      [[0],[1,9],[2,8],[3,11],[4,5],[6,10]],
      [[1],[0,11],[2,7],[3,9],[4,10],[5,6]],
      [[0],[2],[11],[1,7],[3,8],[4,6],[5,10]],
      [[0],[1],[3],[2,11],[4,8],[5,9],[6,7]],
      [[1],[4],[5],[6],[9],[0,8],[2,10],[3,7]]]
    | .c18_8302 => [
      [[1,3],[2,5],[4,8],[6,9],[7,10,11]],
      [[8],[0,3],[2,10],[4,5],[6,7],[9,11]],
      [[9],[0,5],[1,10],[3,7],[4,6],[8,11]],
      [[10],[0,1],[2,7],[5,9],[4,11],[6,8]],
      [[10],[0,8],[1,5],[2,6],[3,11],[7,9]],
      [[11],[0,2],[1,4],[3,9],[6,10],[7,8]],
      [[11],[0,9],[1,7],[2,4],[3,8],[5,10]],
      [[1,6],[2,3],[4,9],[5,8],[0,10,11]],
      [[1],[0,4],[2,11],[5,7],[3,6],[9,10]],
      [[2],[0,6],[1,11],[3,5],[4,7],[8,10]],
      [[3],[4],[1,2],[5,6],[8,9],[0,7,11]],
      [[5],[6],[1,9],[2,8],[3,4],[0,7,10]]]
    | .c18_9099 => [
      [[8],[9],[11],[1,2],[3,4],[5,6],[7,10]],
      [[9],[0,2],[3,5],[4,7],[6,10],[8,11]],
      [[10],[0,1],[3,11],[4,5],[6,7],[8,9]],
      [[10],[0,4],[1,5],[6,8],[2,11],[7,9]],
      [[11],[0,3],[1,7],[6,9],[2,5],[8,10]],
      [[11],[0,6],[1,3],[7,8],[2,4],[9,10]],
      [[11],[0,5],[1,10],[2,7],[3,8],[4,9]],
      [[11],[0,10],[1,4],[2,6],[3,9],[5,8]],
      [[0],[1,11],[2,9],[3,6],[4,10],[5,7]],
      [[0],[1],[11],[2,8],[3,7],[4,6],[5,10]],
      [[2],[3],[11],[0,7],[1,6],[4,8],[5,9]],
      [[0],[4],[5],[6],[7],[9],[10],[1,8],[2,3]]]
    | .c18_9772 => [
      [[9],[1,3],[2,4],[6,7],[5,11],[8,10]],
      [[9],[0,3],[2,5],[6,8],[4,11],[7,10]],
      [[9],[0,4],[1,5],[6,10],[3,11],[7,8]],
      [[10],[0,1],[2,11],[4,8],[5,7],[6,9]],
      [[10],[0,2],[1,11],[3,8],[5,6],[7,9]],
      [[10],[0,11],[1,2],[3,7],[4,6],[8,9]],
      [[11],[0,7],[1,8],[3,9],[2,10],[4,5]],
      [[11],[0,6],[1,10],[3,5],[2,8],[4,9]],
      [[11],[0,10],[1,6],[3,4],[2,7],[5,9]],
      [[0],[1],[10],[4,7],[2],[11],[3,6],[5,8]],
      [[3],[4],[11],[1,7],[5],[9],[0,8],[2,6]],
      [[6],[7],[9],[1,4],[8],[10],[0,5],[2,3]]]
    | .c19_238 => [
      [[7],[1,6],[2,3],[4,9],[5,11],[8,10]],
      [[8],[0,6],[2,10],[3,11],[4,5],[7,9]],
      [[9],[0,3],[1,10],[4,6],[5,7],[8,11]],
      [[9],[0,2],[1,11],[4,8],[5,6],[7,10]],
      [[10],[0,9],[1,5],[2,6],[3,8],[7,11]],
      [[10],[0,11],[1,4],[2,7],[3,6],[8,9]],
      [[11],[0,1],[2,4],[3,5],[7,8],[9,10]],
      [[0],[1,9],[2,5],[3,10],[4,11],[6,8]],
      [[1],[0,10],[2,11],[3,4],[5,9],[6,7]],
      [[2],[3],[11],[0,4],[1,7],[5,8],[6,10]],
      [[4],[5],[11],[0,8],[1,2],[3,7],[6,9]],
      [[6],[9],[10],[0,5],[1,3],[2,8],[4,7]]]
    | .c19_488 => [
      [[9],[3,6],[4,7],[5,8],[1,2],[10,11]],
      [[9],[3,7],[5,11],[6,10],[0,2],[4,8]],
      [[9],[3,11],[4,6],[8,10],[0,1],[5,7]],
      [[10],[0,6],[2,11],[8,9],[1,7],[4,5]],
      [[10],[0,7],[1,8],[2,6],[3,5],[9,11]],
      [[10],[0,8],[1,11],[6,9],[2,7],[3,4]],
      [[11],[0,3],[1,10],[5,9],[2,4],[7,8]],
      [[11],[0,4],[1,3],[2,5],[6,8],[9,10]],
      [[11],[0,5],[2,10],[3,9],[1,4],[6,7]],
      [[0],[3,8],[4,11],[5,6],[1],[2],[7,10]],
      [[3],[0,11],[1,6],[7,9],[4],[5],[2,8]],
      [[6],[0,10],[2,3],[4,9],[7],[8],[1,5]]]
    | .c19_491 => [
      [[9],[1,2],[3,6],[5,11],[4,7],[8,10]],
      [[9],[0,2],[3,8],[4,11],[5,7],[6,10]],
      [[9],[0,1],[3,11],[4,8],[5,6],[7,10]],
      [[10],[0,6],[1,8],[2,11],[4,5],[7,9]],
      [[10],[0,7],[1,11],[2,8],[3,5],[6,9]],
      [[10],[0,11],[1,7],[2,6],[3,4],[8,9]],
      [[11],[0,3],[1,10],[2,5],[4,9],[7,8]],
      [[11],[0,4],[1,5],[2,10],[3,9],[6,8]],
      [[11],[0,10],[1,3],[2,4],[5,9],[6,7]],
      [[0],[1],[3,7],[4,6],[2],[5,8],[10,11]],
      [[3],[4],[0,8],[1,6],[5],[2,7],[9,11]],
      [[6],[7],[0,5],[1,4],[8],[2,3],[9,10]]]
  L[r.val]?.getD []

def Model.pivot (m : Model) (r : V) (i : Nat) : V :=
  ((m.blocks r)[i]?.getD []).headD 0

end Circles.Space.Retained
end

-- From CirclesPivots.lean
section
/- SPDX-License-Identifier: MIT -/

/- The 17 retained labelled configurations, rooted in all 12 ways. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Model.different (m : Model) (r a b : V) :=
  distinct3 r a b ∧ ¬(_root_.Orchard.Appears m.table r a b ∨
                       (r ∈ m.extra ∧ a ∈ m.extra ∧ b ∈ m.extra))

set_option synthInstance.maxSize 4096 in
local instance decDifferent (m : Model) (r a b : V) : Decidable (m.different r a b) := by
  unfold Model.different distinct3 _root_.Orchard.Appears
  infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Model.test (m : Model) (r : V) :=
  4 ≤ (m.blocks r).length ∧
    ((m.blocks r).map (fun B => B.headD 0)).Pairwise (m.different r)

set_option synthInstance.maxSize 4096 in
local instance decTest (m : Model) (r : V) : Decidable (m.test r) := by
  unfold Model.test
  infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
mutual
  private theorem test_c18_5241 : ∀ r, Model.c18_5241.test r := by decide +kernel
  private theorem test_c18_5243 : ∀ r, Model.c18_5243.test r := by decide +kernel
end

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Model.tested (m : Model) (hact : m.rank ∈ activeSlice) : ∀ r, m.test r := by
  cases m
  · exact False.elim ((by decide +kernel : Model.c18_1673.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2498.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2527.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2528.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_4701.rank ∉ activeSlice) hact)
  · exact test_c18_5241
  · exact test_c18_5243
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_488.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_491.rank ∉ activeSlice) hact)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Model.four (m : Model) (r : V) : 4 ≤ (m.blocks r).length := by
  revert r
  cases m <;> decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Model.ordered {m : Model} (hact : m.rank ∈ activeSlice) {r : V} {a b : Nat}
    (ha : a < (m.blocks r).length) (hb : b < (m.blocks r).length) (hab : a < b) :
    m.different r (m.pivot r a) (m.pivot r b) := by
  have hp := List.pairwise_map.mp (m.tested hact r).2
  have h := List.pairwise_iff_getElem.mp hp a b ha hb hab
  unfold Model.pivot
  rw [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
  exact h

variable {K : Type} [Lean.Grind.Field K] {m : Model} {S : V → Space.Triple K}

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Model.pivot_ne (h : m.fits S ∧ m.rank ∈ activeSlice) (r : V) (a b : Nat)
    (ha : a < (m.blocks r).length) (hb : b < (m.blocks r).length) (hab : a ≠ b) :
    d3 (S r) (S (m.pivot r a)) (S (m.pivot r b)) ≠ 0 := by
  have aux {u v : V} (e : m.different r u v) :
      d3 (S r) (S u) (S v) ≠ 0 := fun eq => e.2 ((h.1 _ _ _ e.1).mp eq)
  rcases Nat.lt_or_gt_of_ne hab with t|t
  · exact aux (Model.ordered h.2 ha hb t)
  · have hh := aux (Model.ordered h.2 hb ha t)
    simp only [d3,d2] at hh ⊢
    grind

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Model.frame_ne (h : m.fits S ∧ m.rank ∈ activeSlice) (r : V) :
    d3 (S r) (S (m.pivot r 3)) (S (m.pivot r 1)) ≠ 0 ∧
    d3 (S r) (S (m.pivot r 2)) (S (m.pivot r 0)) ≠ 0 := by
  have := m.four r
  exact ⟨Model.pivot_ne h r 3 1 (by omega) (by omega) (by decide),
    Model.pivot_ne h r 2 0 (by omega) (by omega) (by decide)⟩

end Circles.Space.Retained
end

-- From CirclesPartition.lean
section
/- SPDX-License-Identifier: MIT -/

/- Check the entire rooted partition, including the nonrepresentative
   labels on every shared direction. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Model.link (m : Model) (r a x : V) :=
  r ≠ x ∧ (a = x ∨ (distinct3 r a x ∧
    (_root_.Orchard.Appears m.table r a x ∨ r ∈ m.extra ∧ a ∈ m.extra ∧ x ∈ m.extra)))

set_option synthInstance.maxSize 4096 in
local instance decLink (m : Model) (r a x : V) : Decidable (m.link r a x) := by
  unfold Model.link distinct3 _root_.Orchard.Appears
  infer_instance
set_option synthInstance.maxSize 4096 in
local instance decDiff (m : Model) (r a b : V) : Decidable (m.different r a b) := by
  unfold Model.different distinct3 _root_.Orchard.Appears
  infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Model.enum (m : Model) (r : V) :=
  (m.blocks r).flatten.Nodup ∧
  (∀ x : V, r ≠ x → x ∈ (m.blocks r).flatten) ∧
  (∀ B ∈ m.blocks r, B ≠ [] ∧ ∀ x ∈ B,
    m.link r (B.headD 0) x ∧
    (m.different r x (m.pivot r 0) ∨ m.different r x (m.pivot r 1)))

set_option synthInstance.maxSize 4096 in
local instance decEnum (m : Model) (r : V) : Decidable (m.enum r) := by
  unfold Model.enum
  infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
mutual
  private theorem enum_c18_5241 : ∀ r, Model.c18_5241.enum r := by decide +kernel
  private theorem enum_c18_5243 : ∀ r, Model.c18_5243.enum r := by decide +kernel
end

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Model.enumerated (m : Model) (hact : m.rank ∈ activeSlice) : ∀ r, m.enum r := by
  cases m
  · exact False.elim ((by decide +kernel : Model.c18_1673.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2498.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2527.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2528.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_4701.rank ∉ activeSlice) hact)
  · exact enum_c18_5241
  · exact enum_c18_5243
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_488.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_491.rank ∉ activeSlice) hact)

end Circles.Space.Retained
end

-- From CirclesBlocks.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

variable {K : Type} [Lean.Grind.Field K] {m : Model} {S : V → Space.Triple K}

theorem Model.separation (h : m.fits S ∧ m.rank ∈ activeSlice) : separated S := by
  intro r x n
  obtain ⟨B,hB,hx⟩ := List.mem_flatten.mp ((m.enumerated h.2 r).2.1 x n)
  have ne (y : V) (e : m.different r x y) :
      ∃ w : Space.Triple K, d3 (S r) (S x) w ≠ 0 :=
    ⟨S y,fun eq => e.2 ((h.1 _ _ _ e.1).mp eq)⟩
  exact (((m.enumerated h.2 r).2.2 B hB).2 x hx).2.elim (ne _) (ne _)

theorem Model.contains (m : Model) (hact : m.rank ∈ activeSlice) {r x : V} (hx : r ≠ x) :
    ∃ (i : Nat) (hi : i < (m.blocks r).length), x ∈ (m.blocks r)[i] := by
  obtain ⟨B,hB,he⟩ := List.mem_flatten.mp ((m.enumerated hact r).2.1 x hx)
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hB
  exact ⟨i,hi,he⟩

theorem Model.through (h : m.fits S ∧ m.rank ∈ activeSlice) {r x : V} {i : Nat} (hi : i < (m.blocks r).length)
    (hx : x ∈ (m.blocks r)[i]) :
    r ≠ x ∧ d3 (S r) (S (m.pivot r i)) (S x) = 0 := by
  have hb := List.getElem_mem hi
  have hl := (((m.enumerated h.2 r).2.2 _ hb).2 x hx).1
  have hp : m.pivot r i = (m.blocks r)[i].headD 0 := by
    unfold Model.pivot
    rw [List.getElem?_eq_getElem hi]
    rfl
  rw [hp]
  refine ⟨hl.1,?_⟩
  rcases hl.2 with e|e
  · rw [e]
    simp only [d3,d2]
    grind
  · exact (h.1 _ _ _ e.1).mpr e.2

theorem shared {r x a b : V} (s : separated S) (hr : r ≠ x)
    (ha : d3 (S r) (S a) (S x) = 0) (hb : d3 (S r) (S b) (S x) = 0) :
    d3 (S r) (S a) (S b) = 0 := by
  obtain ⟨w,hw⟩ := s r x hr
  have e := exchange (S r) (S a) (S r) (S x) (S b) w
  have f : d3 (S r) (S a) (S r) = 0 := by simp only [d3,d2]; grind
  have g : d3 (S r) (S x) (S b) = 0 := by simp only [d3,d2] at hb ⊢; grind
  rw [ha,f,g] at e
  grind

theorem Model.member_iff (h : m.fits S ∧ m.rank ∈ activeSlice) {r x : V} {i : Nat} (hi : i < (m.blocks r).length) :
    x ∈ (m.blocks r)[i] ↔ r ≠ x ∧ d3 (S r) (S (m.pivot r i)) (S x) = 0 := by
  refine ⟨Model.through h hi,?_⟩
  intro hx
  obtain ⟨j,hj,hxj⟩ := m.contains h.2 hx.1
  have hz := shared (Model.separation h) hx.1 hx.2 (Model.through h hj hxj).2
  have e : i = j := by
    apply Classical.byContradiction
    intro hn
    exact Model.pivot_ne h r i j hi hj hn hz
  subst j
  exact hxj

theorem Model.same_group (h : m.fits S ∧ m.rank ∈ activeSlice) {r x y : V} {i j : Nat}
    (hi : i < (m.blocks r).length) (hj : j < (m.blocks r).length)
    (hx : x ∈ (m.blocks r)[i]) (hy : y ∈ (m.blocks r)[j]) :
    d3 (S r) (S x) (S y) = 0 ↔ i = j := by
  have s := Model.separation h
  obtain ⟨rx,dx⟩ := Model.through h hi hx
  obtain ⟨ry,dy⟩ := Model.through h hj hy
  constructor
  · intro hz
    have e := shared s ry dy hz
    have f := shared s rx dx e
    apply Classical.byContradiction
    intro n
    exact Model.pivot_ne h r i j hi hj n f
  · intro e
    subst j
    have hpr : r ≠ m.pivot r i := by
      by_cases eq : i = 0
      · have hz := Model.ordered h.2 hi (b := 1) (by have := m.four r; omega) (by omega)
        exact hz.1.1
      · have hz := Model.ordered h.2 (a := 0) (by have := m.four r; omega) hi (by omega)
        exact hz.1.2.1
    apply shared s hpr
    · simp only [d3,d2] at dx ⊢; grind
    · simp only [d3,d2] at dy ⊢; grind

end Circles.Space.Retained
end

-- From compatInverse.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

structure Formula (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K

variable {K : Type} [Lean.Grind.Field K]

def Formula.good (p : Formula K) : Prop :=
  (p.f ≠ 0 ∧ p.g = 0) ∨ (p.c = 0 ∧ p.d = 0 ∧ p.e = 0 ∧ p.a*p.g ≠ p.b*p.f)

def Formula.top (p : Formula K) (x : K) : K :=
  p.a + x * (p.b + x * (p.c + x * (p.d + x*p.e)))

def Formula.bottom (p : Formula K) (x : K) : K := p.f + x*p.g

def Formula.get (p : Formula K) (x : K) : K := p.top x / p.bottom x

def Formula.ident (p : Formula K) (n u t : K) : Prop :=
  p.a*u^4 + p.b*n*u^3 + p.c*n^2*u^2 + p.d*n^3*u + p.e*n^4 =
  (p.f*u^4 + p.g*n*u^3)*t

theorem Formula.extract {p : Formula K} {n u t : K}
    (h : p.good) (e : p.ident n u t) (hu : u ≠ 0) :
    p.bottom (n/u) ≠ 0 ∧ p.get (n/u) = t := by
  have hz : n/u*u = n := Lean.Grind.Field.div_mul_cancel hu
  generalize hx : n/u = x at *
  have id : p.top x = p.bottom x * t := by
    have ee : p.top x*u^4 = p.bottom x*t*u^4 := by
      rw [← hz] at e
      unfold Formula.ident at e
      unfold Formula.top Formula.bottom
      grind
    grind
  have hn : p.bottom x ≠ 0 := by
    unfold Formula.good at h
    unfold Formula.top Formula.bottom at id
    unfold Formula.bottom
    grind
  refine ⟨hn, ?_⟩
  have hq : p.get x*p.bottom x = p.top x := Lean.Grind.Field.div_mul_cancel hn
  grind

def Model.br (m : Model) (r : V) (t : K) (i j : Nat) : K :=
  d3 (m.points t r) (m.points t (m.pivot r i)) (m.points t (m.pivot r j))

def Model.num (m : Model) (r : V) (t : K) (i : Nat) : K :=
  m.br r t i 0 * m.br r t 2 1

def Model.den (m : Model) (r : V) (t : K) (i : Nat) : K :=
  m.br r t i 1 * m.br r t 2 0

def Model.ratio (m : Model) (r : V) (t : K) (i : Nat) : K :=
  m.num r t i / m.den r t i

end Circles.Space.Retained
end

-- From compatRecover.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Ratios Directions

abbrev Model.Dir (m : Model) (r : V) := Fin (m.blocks r).length

variable {K : Type} [Lean.Grind.Field K] {m : Model} {t : K}

def Model.idx (m : Model) (r : V) (i : Fin 4) : m.Dir r :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (m.four r)⟩

def Model.rays (m : Model) (r : V) (t : K) (i j : m.Dir r) : K :=
  m.br r t i.val j.val

def Model.pair (m : Model) (r : V) (B : m.Dir r → m.Dir r → K) (i : m.Dir r) : K × K :=
  (xCoord B (m.idx r 1) (m.idx r 0) (m.idx r 2) i,
   yCoord B (m.idx r 1) (m.idx r 0) (m.idx r 2) i)

def Model.query (m : Model) (r : V) (B : m.Dir r → m.Dir r → K) : K :=
  let p := m.pair r B (m.idx r 3)
  p.1 / p.2


theorem Model.same_pair (h : m.admissible t) {r : V} {B : m.Dir r → m.Dir r → K}
    (hp : Projective (m.rays r t) B) (i : m.Dir r) (hi : 3 ≤ i.val) :
    m.den r t i.val ≠ 0 ∧ (m.pair r B i).2 ≠ 0 ∧
    m.ratio r t i.val = (m.pair r B i).1 / (m.pair r B i).2 := by
  have hl := m.four r
  exact hp.ratio (m.idx r 1) (m.idx r 0) (m.idx r 2) i
    (Model.pivot_ne h.2 r i.val 1 i.isLt (by omega) (by omega))
    (Model.pivot_ne h.2 r 2 0 (by omega) (by omega) (by decide))
end Circles.Space.Retained
end

-- From CirclesTwins.lean
section
/- SPDX-License-Identifier: MIT -/

/- Pass from two marked models of one spatial arrangement to a bijection
   on their direction blocks. Block representatives need not match. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve
open Circles.ExactNormalize (det3 rep vol vol_eq rep_vol)
open Ratios Directions

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx}
    {pr : Vec K → Space.Triple K}

namespace Marked
variable (A : Marked P i j pr)

abbrev Slot := A.m.Dir A.root
def bag (s : A.Slot) := (A.m.blocks A.root)[s.val]
def point (s : A.Slot) := A.m.pivot A.root s.val

theorem hits (s : A.Slot) : A.point s ∈ A.bag s := by
  have h := ((A.m.enumerated A.allowed.2.2 A.root).2.2 _ (List.getElem_mem s.isLt)).1
  unfold point Model.pivot bag
  rw [List.getElem?_eq_getElem s.isLt]
  change ((A.m.blocks A.root)[s.val]).headD 0 ∈ (A.m.blocks A.root)[s.val]
  revert h
  generalize (A.m.blocks A.root)[s.val] = L
  cases L <;> simp

theorem nodup (s : A.Slot) : (A.bag s).Nodup :=
  (List.pairwise_flatten.mp (A.m.enumerated A.allowed.2.2 A.root).1).1 _ (List.getElem_mem s.isLt)

theorem not_root {s : A.Slot} {x : V} (h : x ∈ A.bag s) : x ≠ A.root :=
  (Model.through A.allowed.2 s.isLt h).1.symm

theorem has {x : V} (h : x ≠ A.root) : ∃ s : A.Slot, x ∈ A.bag s := by
  obtain ⟨a,ha,he⟩ := A.m.contains A.allowed.2.2 h.symm
  exact ⟨⟨a,ha⟩,he⟩

theorem unique {x : V} {s t : A.Slot} (u : x ∈ A.bag s) (v : x ∈ A.bag t) : s = t := by
  apply Fin.ext
  apply (Model.same_group A.allowed.2 s.isLt t.isLt u v).mp
  simp only [d3,d2]
  grind

theorem has_iff {s : A.Slot} {x : V} (h : x ∈ A.bag s) (y : V) :
    y ∈ A.bag s ↔ y ≠ A.root ∧ d3 (A.pt A.root) (A.pt x) (A.pt y) = 0 := by
  constructor
  · intro hy
    exact ⟨A.not_root hy,(Model.same_group A.allowed.2 s.isLt s.isLt h hy).mpr rfl⟩
  · rintro ⟨hy,e⟩
    obtain ⟨t,ht⟩ := A.has hy
    have eq := (Model.same_group A.allowed.2 s.isLt t.isLt h ht).mp e
    have st : s=t := Fin.ext eq
    rw [st]
    exact ht

theorem original (u v : V) :
    d3 (A.pt A.root) (A.pt u) (A.pt v) = 0 ↔
    d3 (pr (P j)) (pr (P (A.labels.index u))) (pr (P (A.labels.index v))) = 0 := by
  have c : change (fun x => pr (P (A.labels.index x))) A.pt A.mat :=
    ⟨A.mat_ne,fun x => ⟨_,A.scale_ne x,A.image x⟩⟩
  have hh := c.same_lines A.root u v
  rw [A.opposite] at hh
  exact hh

end Marked

namespace Twins
variable (T : Twins P i j)

theorem sync_ne {x : V} : T.sync x ≠ T.right.root ↔ x ≠ T.left.root := by
  rw [← T.anchor]
  exact ⟨fun h e => h (congrArg T.sync e),fun h e => h (T.inj e)⟩

theorem left_axis (h : NormalizedPair P i j) (x y : V) :
    d3 (T.left.pt T.left.root) (T.left.pt x) (T.left.pt y) = 0 ↔
    d4 (P (T.left.labels.index x)) (P (T.left.labels.index y)) (P j) (P i) = 0 := by
  rw [T.left.original,h.centerA,h.centerB,d4_ba]
  simp only [dropA,b,d3,d2,direction]; grind

theorem right_axis (h : NormalizedPair P i j) (x y : V) :
    d3 (T.right.pt T.right.root) (T.right.pt x) (T.right.pt y) = 0 ↔
    d4 (P (T.right.labels.index x)) (P (T.right.labels.index y)) (P j) (P i) = 0 := by
  rw [T.right.original,h.centerA,h.centerB,d4_ba]
  simp only [dropB,a,d3,d2,direction]; grind

theorem line (h : NormalizedPair P i j) (x y : V) (hx : x ≠ T.left.root) (hy : y ≠ T.left.root) :
    d3 (T.left.pt T.left.root) (T.left.pt x) (T.left.pt y) = 0 ↔
    d3 (T.right.pt T.right.root) (T.right.pt (T.sync x)) (T.right.pt (T.sync y)) = 0 := by
  rw [T.left_axis h,T.right_axis h,T.agree x hx,T.agree y hy]

theorem slot_exists (h : NormalizedPair P i j) (s : T.left.Slot) :
    ∃ t : T.right.Slot, ∀ y, y ∈ T.left.bag s ↔ T.sync y ∈ T.right.bag t := by
  have hp := T.left.hits s
  have hn := T.left.not_root hp
  obtain ⟨t,ht⟩ := T.right.has (T.sync_ne.mpr hn)
  refine ⟨t,?_⟩
  intro y
  rw [T.left.has_iff hp,T.right.has_iff ht,T.sync_ne]
  exact and_congr_right (fun hy => T.line h _ y hn hy)

structure Pairing where
  perm : T.left.Slot → T.right.Slot
  inj : Function.Injective perm
  onto : Function.Surjective perm
  maps : ∀ s y, y ∈ T.left.bag s ↔ T.sync y ∈ T.right.bag (perm s)

theorem pairing (h : NormalizedPair P i j) : Nonempty T.Pairing := by
  obtain ⟨f,hf⟩ := Classical.skolem.mp (T.slot_exists h)
  refine ⟨⟨f,?_,?_,hf⟩⟩
  · intro u v eq
    have hu := T.left.hits u
    have a := (hf u _).mp hu
    rw [eq] at a
    exact T.left.unique hu ((hf v _).mpr a)
  · intro v
    obtain ⟨x,hx⟩ := onto_finite T.inj (T.right.point v)
    have hv : T.sync x ∈ T.right.bag v := hx.symm ▸ T.right.hits v
    obtain ⟨s,hs⟩ := T.left.has (T.sync_ne.mp (T.right.not_root hv))
    exact ⟨s,T.right.unique ((hf s _).mp hs) hv⟩

variable {T}
theorem Pairing.permutation (H : T.Pairing) (s : T.left.Slot) :
    ((T.left.bag s).map T.sync).Perm (T.right.bag (H.perm s)) := by
  have hnd : ((T.left.bag s).map T.sync).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp
      (fun e he => e (T.inj he)) (T.left.nodup s))
  apply (List.perm_ext_iff_of_nodup hnd (T.right.nodup _)).mpr
  intro y
  obtain ⟨x,rfl⟩ := onto_finite T.inj y
  rw [← H.maps,List.mem_map]
  exact ⟨fun ⟨z,hz,e⟩ => T.inj e ▸ hz,fun hx => ⟨_,hx,rfl⟩⟩

theorem Pairing.length (H : T.Pairing) (s : T.left.Slot) :
    (T.left.bag s).length = (T.right.bag (H.perm s)).length := by
  rw [← (H.permutation s).length_eq,List.length_map]

end Twins
end Circles.Space.Retained

namespace Circles.Space.Retained.Twins
open Lean.Grind Classify.Twelve
open Circles.ExactNormalize (det3 rep vol vol_eq rep_vol)
open Ratios Directions

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx}
variable (T : Twins P i j)

def leftView : View K T.left.Slot i j where
  idx k := T.left.labels.index (T.left.point k)
  avoid k := ⟨T.left.labels.mem _,T.left.ne (T.left.not_root (T.left.hits k))⟩
  mat := T.left.mat
  mat_ne := T.left.mat_ne
  s := T.left.scale T.left.root
  s_ne := T.left.scale_ne _
  t k := T.left.scale (T.left.point k)
  t_ne _ := T.left.scale_ne _

variable {T}
namespace Pairing
variable (H : T.Pairing)

def rightView : View K T.left.Slot i j where
  idx k := T.right.labels.index (T.right.point (H.perm k))
  avoid k := ⟨T.right.ne (T.right.not_root (T.right.hits (H.perm k))),T.right.labels.mem _⟩
  mat := T.right.mat
  mat_ne := T.right.mat_ne
  s := T.right.scale T.right.root
  s_ne := T.right.scale_ne _
  t k := T.right.scale (T.right.point (H.perm k))
  t_ne _ := T.right.scale_ne _

theorem linked (h : NormalizedPair P i j) : Aligned P T.leftView H.rightView := by
  intro k
  have hx := T.left.hits k
  have hy := (H.maps k _).mp hx
  have hz := (T.right.has_iff hy _).mp (T.right.hits (H.perm k))
  have e := (T.right_axis h _ _).mp hz.2
  rw [T.agree _ (T.left.not_root hx)] at e
  exact e

def rightTable (x y : T.left.Slot) : K :=
  T.right.m.br T.right.root T.right.param (H.perm x).val (H.perm y).val

theorem frame (h : NormalizedPair P i j) :
    Projective (T.left.m.rays T.left.root T.left.param) H.rightTable := by
  have ea : T.leftView.root = T.left.pt T.left.root := by
    unfold Marked.pt
    rw [T.left.image,T.left.opposite,h.centerB]
    rfl
  have eb : H.rightView.root = T.right.pt T.right.root := by
    unfold Marked.pt
    rw [T.right.image,T.right.opposite,h.centerA]
    rfl
  have va (x : T.left.Slot) : T.leftView.fromA P x = T.left.pt (T.left.point x) :=
    (T.left.image _).symm
  have vb (x : T.left.Slot) : H.rightView.fromB P x = T.right.pt (T.right.point (H.perm x)) :=
    (T.right.image _).symm
  have left : T.leftView.leftB P = T.left.m.rays T.left.root T.left.param := by
    funext x y
    simp only [View.leftB,bracket,ea,va,vol_eq]
    rfl
  have right : H.rightView.rightB P = H.rightTable := by
    funext x y
    simp only [View.rightB,bracket,eb,vb,vol_eq]
    rfl
  rw [← left,← right]
  exact (aligned h (H.linked h)).1
end Pairing
end Circles.Space.Retained.Twins
end

-- From CirclesReduction.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Reduction
open Lean.Grind Space Space.Retained

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx}
    {T : Twins P i j}

/- The shared information is entirely projective. Only the mixed branch
    reconstructs the left parameter, where the first chart is free. -/
structure Compatible (H : T.Pairing) : Prop where
  sizes : ∀ s, (T.left.bag s).length = (T.right.bag (H.perm s)).length
  projective : Ratios.Projective (T.left.m.rays T.left.root T.left.param) H.rightTable

theorem compatible (h : NormalizedPair P i j) (H : T.Pairing) : Compatible H :=
  ⟨H.length,H.frame h⟩

variable {H : T.Pairing}

theorem Compatible.cross (hc : Compatible H) (s : T.left.Slot) (hs : 3 ≤ s.val) :
    (T.left.m.pair T.left.root H.rightTable s).2 ≠ 0 ∧
    T.left.m.den T.left.root T.left.param s.val ≠ 0 ∧
    T.left.m.num T.left.root T.left.param s.val *
        (T.left.m.pair T.left.root H.rightTable s).2 =
      T.left.m.den T.left.root T.left.param s.val *
        (T.left.m.pair T.left.root H.rightTable s).1 := by
  obtain ⟨a,b,c⟩ := Model.same_pair T.left.allowed hc.projective s hs
  refine ⟨b,a,?_⟩
  let m := T.left.m
  let r := T.left.root
  let t := T.left.param
  have l : m.ratio r t s.val * m.den r t s.val = m.num r t s.val :=
    Lean.Grind.Field.div_mul_cancel a
  have h : m.ratio r t s.val * (m.pair r H.rightTable s).2 =
      (m.pair r H.rightTable s).1 := by rw [c]; exact Lean.Grind.Field.div_mul_cancel b
  change m.num r t s.val * (m.pair r H.rightTable s).2 =
    m.den r t s.val * (m.pair r H.rightTable s).1
  rw [← l, ← h]
  grind

end Circles.Reduction
end

-- From CirclesTable.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

/- Free models first, then increasing line count and table number. -/

def Model.key (m : Model) (r : V) := 12 * m.rank + r.val

structure MatchRow where
  a : Model × V
  b : Model × V
  sigma : List Nat
  U : List Int
  V : List Int
  g : List Int

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

/- Increasing powers, with the empty list denoting zero. -/
def ev : List Int → K → K
  | [], _ => 0
  | z::zs, t => @Int.cast K Lean.Grind.Ring.intCast z + t * ev zs t

def Twins.Pairing.sigma (H : T.Pairing) : List Nat :=
  (List.finRange (T.left.m.blocks T.left.root).length).map (fun s => (H.perm s).val)

def MatchRow.Valid (e : MatchRow) (H : T.Pairing) : Prop :=
  e.a = (T.left.m,T.left.root) ∧ e.b = (T.right.m,T.right.root) ∧
  (∀ s, e.sigma[s.val]? = some (H.perm s).val) ∧
  ev e.V T.right.param ≠ 0 ∧ T.left.param * ev e.V T.right.param = ev e.U T.right.param ∧
  ev e.g T.right.param = 0

def Twins.ordered (T : Twins P i j) :=
  T.left.m.key T.left.root ≤ T.right.m.key T.right.root

def Validated (table : List MatchRow) (H : T.Pairing) : Prop :=
  ∃ e ∈ table, e.Valid H

def Branch (table : List MatchRow) (K : Type) [Lean.Grind.Field K] (l r : Bool) : Prop :=
  ∀ {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} (H : T.Pairing),
    Reduction.Compatible H → T.ordered → T.left.m.free = l → T.right.m.free = r →
    Validated table H

end Circles.Space.Retained
end

-- From sourcesFF.lean
section
/- SPDX-License-Identifier: MIT
Generated by sources_tables_lean.py. Parameters use the original chart coordinates.
Membership and exhaustiveness are separate obligations. -/
namespace Circles.Space.Retained

def ff : List MatchRow := [
  ⟨(.c18_4701,0),(.c18_4701,0),[0,1,2,3,4,5,6],[0,1],[1],[]⟩,
  ⟨(.c18_4701,0),(.c18_4701,0),[0,2,1,3,4,5,6],[-1,-1],[1],[]⟩,
  ⟨(.c18_4701,1),(.c18_4701,1),[0,1,2,3,4,5],[0,1],[1],[]⟩,
  ⟨(.c18_4701,1),(.c18_4701,1),[0,1,3,4,5,2],[0,0,1],[1,1],[1,3,4,3,2]⟩,
  ⟨(.c18_4701,1),(.c18_4701,1),[0,1,5,2,3,4],[-1,-1,-1],[1,1],[1,2,3,3,2]⟩,
  ⟨(.c18_4701,1),(.c18_4701,1),[0,1,5,4,3,2],[0,1],[1],[1,1,2]⟩,
  ⟨(.c18_4701,1),(.c18_4701,1),[0,2,1,4,3,5],[0,0,0,-1],[1,2,2,1],[1,3,4,2,1]⟩,
  ⟨(.c18_4701,1),(.c18_4701,1),[0,2,5,3,1,4],[-1,-1],[1],[1,2,3,1]⟩,
  ⟨(.c18_4701,1),(.c18_4701,1),[0,4,1,3,5,2],[-1,-1,-1],[0,0,1],[-1,-1,0,1]⟩,
  ⟨(.c18_4701,1),(.c18_9772,0),[0,1,2,3,4,5],[-1],[1,1],[1,1,2]⟩,
  ⟨(.c18_4701,1),(.c18_9772,0),[0,1,2,5,4,3],[-1,-2],[1,1],[1,3,4]⟩,
  ⟨(.c18_4701,1),(.c18_9772,0),[0,2,1,3,4,5],[1],[0,1],[2,3,2]⟩,
  ⟨(.c18_4701,1),(.c18_9772,0),[0,2,1,5,4,3],[-1,-2],[0,1],[2,5,4]⟩,
  ⟨(.c18_4701,1),(.c19_488,0),[0,2,1,3,5,4],[-1,-1],[2,1],[3,5,4,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,0),[0,2,3,1,5,4],[-1],[2,1],[3,4,3,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,1,3,4,2,5],[-2,-2,-1],[1,1],[-1,0,1,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,2,1,4,5,3],[0,-2,-2,-1],[1,2,2,1],[1,3,2,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,2,3,5,1,4],[-1,-1],[0,1],[1,2,4,3,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,3,2,1,5,4],[1],[0,1],[1,2,4,3,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,3,5,4,1,2],[0,2,2,1],[1,1,1],[-1,0,1,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,4,1,3,2,5],[-1,-1,-1],[2,2,1],[2,5,6,3,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,4,1,5,2,3],[-1,-2,-1],[2,2,1],[2,5,7,4,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,4,2,5,1,3],[-1,-1],[2,2,1],[2,3,2]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,4,3,1,5,2],[-1,-1],[2,2,1],[2,1,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,4,5,1,3,2],[-1],[2,2,1],[2,3,4,3,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,4,5,2,3,1],[-1,-1,-1],[2,2,1],[2,3,3,2,1]⟩,
  ⟨(.c18_4701,1),(.c19_488,1),[0,5,2,4,3,1],[-2,-2,-1],[1,1],[1,3,2,1]⟩,
  ⟨(.c18_4701,1),(.c19_491,0),[0,1,2,3,5,4],[-2,-1],[2,2],[4,5,2]⟩,
  ⟨(.c18_4701,1),(.c19_491,0),[0,1,2,5,3,4],[-2,-1],[2],[4,3,1]⟩,
  ⟨(.c18_4701,1),(.c19_491,0),[0,1,3,2,4,5],[0,-1],[2,2],[2,3,2]⟩,
  ⟨(.c18_4701,1),(.c19_491,0),[0,1,3,4,2,5],[0,1],[2],[2,1,1]⟩,
  ⟨(.c18_4701,1),(.c19_491,0),[0,1,4,3,5,2],[-2,-1],[2],[4,3,1]⟩,
  ⟨(.c18_4701,1),(.c19_491,0),[0,1,4,5,3,2],[-2,-1],[2,2],[4,5,2]⟩,
  ⟨(.c18_4701,1),(.c19_491,0),[0,1,5,2,4,3],[0,1],[2],[2,1,1]⟩,
  ⟨(.c18_4701,1),(.c19_491,0),[0,1,5,4,2,3],[0,-1],[2,2],[2,3,2]⟩,
  ⟨(.c18_4701,8),(.c18_4701,8),[0,1,2,3,4,5,6],[0,1],[1],[]⟩,
  ⟨(.c18_4701,8),(.c18_4701,8),[4,1,2,5,0,3,6],[-1,-1],[1],[]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,1,2,3,4,5],[0,1],[1],[]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,1,2,5,4,3],[0,-1],[1,2],[]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,1,5,4,3,2],[0,1],[1],[1,3]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,2,1,3,4,5],[-1,-1],[1],[]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,2,1,5,4,3],[-1,-1],[1,2],[]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,2,5,4,3,1],[-1,-1],[1],[2,3]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,3,5,1,4,2],[-1,-2],[2,2],[1,2,2]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,3,5,2,4,1],[-1,-2],[0,2],[1,2,2]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,5,1,4,3,2],[-1,-1],[1],[1,3]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,5,2,4,3,1],[0,1],[1],[2,3]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,5,3,1,4,2],[-1],[2,2],[1,2,2]⟩,
  ⟨(.c18_9772,0),(.c18_9772,0),[0,5,3,2,4,1],[1],[0,2],[1,2,2]⟩,
  ⟨(.c18_9772,0),(.c19_488,1),[0,2,4,3,1,5],[-2,-2,-1],[1],[2,3,2]⟩,
  ⟨(.c18_9772,0),(.c19_488,1),[0,2,4,5,1,3],[-2,-2,-1],[1,1],[2,3,2]⟩,
  ⟨(.c18_9772,0),(.c19_488,1),[0,3,4,1,5,2],[-2,-2,-1],[1,1],[2,1,1]⟩,
  ⟨(.c18_9772,0),(.c19_488,1),[0,3,4,2,5,1],[-2,-2,-1],[1,2,1],[2,1,1]⟩,
  ⟨(.c18_9772,0),(.c19_488,1),[0,4,2,3,1,5],[1,2,1],[1],[2,3,2]⟩,
  ⟨(.c18_9772,0),(.c19_488,1),[0,4,2,5,1,3],[1,1,1],[1,1],[2,3,2]⟩,
  ⟨(.c18_9772,0),(.c19_488,1),[0,4,3,1,5,2],[1,1,1],[1,1],[2,1,1]⟩,
  ⟨(.c18_9772,0),(.c19_488,1),[0,4,3,2,5,1],[1],[1,2,1],[2,1,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,1,3,2,4,5],[2,1],[0,1],[3,2]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,1,3,4,2,5],[-2,-1],[0,1],[3,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,1,5,2,4,3],[-2,-1],[0,1],[3,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,1,5,4,2,3],[2,1],[0,1],[3,2]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,2,4,3,1,5],[-1,-1],[2,1],[2,2,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,2,4,5,1,3],[-1],[2,1],[2,2,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,3,1,2,4,5],[-2,-2],[0,1],[3,2]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,3,1,4,2,5],[2],[0,1],[3,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,3,5,2,1,4],[-1,-1],[0,1],[2,2,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,3,5,4,1,2],[1],[0,1],[2,2,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,4,2,3,1,5],[-1],[2,1],[2,2,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,4,2,5,1,3],[-1,-1],[2,1],[2,2,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,5,1,2,4,3],[2],[0,1],[3,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,5,1,4,2,3],[-2,-2],[0,1],[3,2]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,5,3,2,1,4],[1],[0,1],[2,2,1]⟩,
  ⟨(.c18_9772,0),(.c19_491,0),[0,5,3,4,1,2],[-1,-1],[0,1],[2,2,1]⟩,
  ⟨(.c18_9772,9),(.c18_9772,9),[0,1,2,3,4,5,6,7],[0,1],[1],[]⟩,
  ⟨(.c18_9772,9),(.c18_9772,9),[0,4,2,6,1,5,3,7],[-1,-1],[1],[]⟩,
  ⟨(.c18_9772,9),(.c18_9772,9),[1,0,2,7,4,5,6,3],[1],[0,1],[]⟩,
  ⟨(.c18_9772,9),(.c18_9772,9),[1,4,2,6,0,5,7,3],[-1,-1],[0,1],[]⟩,
  ⟨(.c18_9772,9),(.c18_9772,9),[4,0,2,7,1,5,3,6],[-1],[1,1],[]⟩,
  ⟨(.c18_9772,9),(.c18_9772,9),[4,1,2,3,0,5,7,6],[0,-1],[1,1],[]⟩,
  ⟨(.c19_488,0),(.c19_488,0),[0,1,2,3,4,5],[0,1],[1],[]⟩,
  ⟨(.c19_488,0),(.c19_488,0),[0,1,4,3,2,5],[0,2,1],[1],[3,3,1]⟩,
  ⟨(.c19_488,0),(.c19_488,0),[0,3,2,1,4,5],[0,-1],[1,1],[]⟩,
  ⟨(.c19_488,0),(.c19_488,0),[0,3,4,1,2,5],[0,-2,-1],[1,2,1],[3,3,1]⟩,
  ⟨(.c19_488,0),(.c19_491,0),[0,2,3,4,5,1],[0,1],[1],[3,3,1]⟩,
  ⟨(.c19_488,0),(.c19_491,0),[0,2,5,4,3,1],[0,-1],[1,1],[3,3,1]⟩,
  ⟨(.c19_488,0),(.c19_491,0),[0,3,2,5,4,1],[-2,-1],[1],[1,1,1]⟩,
  ⟨(.c19_488,0),(.c19_491,0),[0,3,4,5,2,1],[-2,-1],[1,1],[1,1,1]⟩,
  ⟨(.c19_488,0),(.c19_491,0),[0,4,3,2,5,1],[0,-1],[1,1],[3,3,1]⟩,
  ⟨(.c19_488,0),(.c19_491,0),[0,4,5,2,3,1],[0,1],[1],[3,3,1]⟩,
  ⟨(.c19_488,0),(.c19_491,0),[0,5,2,3,4,1],[-2,-1],[1,1],[1,1,1]⟩,
  ⟨(.c19_488,0),(.c19_491,0),[0,5,4,3,2,1],[-2,-1],[1],[1,1,1]⟩,
  ⟨(.c19_488,1),(.c19_488,1),[0,1,2,3,4,5],[0,1],[1],[]⟩,
  ⟨(.c19_488,1),(.c19_488,1),[0,5,3,2,4,1],[0,-1],[1,1],[]⟩,
  ⟨(.c19_488,9),(.c19_488,9),[0,1,2,3,4,5,6],[0,1],[1],[]⟩,
  ⟨(.c19_488,9),(.c19_488,9),[0,1,6,3,4,5,2],[0,-1],[1,1],[]⟩,
  ⟨(.c19_488,9),(.c19_488,9),[0,3,2,1,5,4,6],[0,-1],[1,1],[]⟩,
  ⟨(.c19_488,9),(.c19_488,9),[0,3,6,1,5,4,2],[0,1],[1],[]⟩,
  ⟨(.c19_491,0),(.c19_491,0),[0,1,2,3,4,5],[0,1],[1],[]⟩,
  ⟨(.c19_491,0),(.c19_491,0),[0,1,2,5,4,3],[0,-1],[1,1],[]⟩,
  ⟨(.c19_491,0),(.c19_491,0),[0,1,3,2,5,4],[-2,-1],[1],[]⟩,
  ⟨(.c19_491,0),(.c19_491,0),[0,1,3,4,5,2],[-2,-1],[1,1],[]⟩,
  ⟨(.c19_491,0),(.c19_491,0),[0,1,4,3,2,5],[0,-1],[1,1],[]⟩,
  ⟨(.c19_491,0),(.c19_491,0),[0,1,4,5,2,3],[0,1],[1],[]⟩,
  ⟨(.c19_491,0),(.c19_491,0),[0,1,5,2,3,4],[-2,-1],[1,1],[]⟩,
  ⟨(.c19_491,0),(.c19_491,0),[0,1,5,4,3,2],[-2,-1],[1],[]⟩,
  ⟨(.c19_491,9),(.c19_491,9),[0,1,2,3,4,5,6],[0,1],[1],[]⟩,
  ⟨(.c19_491,9),(.c19_491,9),[0,4,3,2,1,5,6],[0,-1],[1,1],[]⟩,
  ⟨(.c19_491,9),(.c19_491,9),[1,0,2,5,4,3,6],[-1,-1],[1],[]⟩,
  ⟨(.c19_491,9),(.c19_491,9),[1,4,5,2,0,3,6],[-1,-1],[0,1],[]⟩,
  ⟨(.c19_491,9),(.c19_491,9),[4,0,3,5,1,2,6],[-1],[1,1],[]⟩,
  ⟨(.c19_491,9),(.c19_491,9),[4,1,5,3,0,2,6],[1],[0,1],[]⟩]

end Circles.Space.Retained
end

-- From sourcesFD.lean
section
/- SPDX-License-Identifier: MIT
Generated by sources_tables_lean.py. Parameters use the original chart coordinates.
Membership and exhaustiveness are separate obligations. -/
namespace Circles.Space.Retained

def fd : List MatchRow := [
  ⟨(.c18_4701,1),(.c18_1673,5),[0,2,3,5,4,1],[0,2,-1],[-1,-1,1],[-1,1,-2,1]⟩,
  ⟨(.c18_4701,1),(.c18_1673,5),[0,4,2,5,1,3],[0,-1],[-1,1],[-1,1,-2,1]⟩,
  ⟨(.c18_4701,1),(.c18_2587,6),[0,1,4,5,2,3],[-1,1,-2],[1,-1,1],[-1,1,-2,1]⟩,
  ⟨(.c18_4701,1),(.c18_2587,6),[0,4,3,5,1,2],[1],[-1,1],[-1,1,-2,1]⟩,
  ⟨(.c18_4701,1),(.c18_5243,3),[0,2,5,4,3,1],[1,1],[0,1],[-1,-1,1]⟩,
  ⟨(.c18_4701,8),(.c18_1673,8),[0,1,4,6,2,5,3],[-1,4,-2],[4,-4,1],[-1,1,-2,1]⟩,
  ⟨(.c18_4701,8),(.c18_1673,8),[2,1,4,5,0,6,3],[1,1,-1],[-2,1],[-1,1,-2,1]⟩,
  ⟨(.c18_9772,0),(.c18_2588,6),[0,3,4,1,2,5],[-2,1],[1],[-1,-1,1]⟩,
  ⟨(.c18_9772,0),(.c18_2588,6),[0,3,4,5,2,1],[1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_9772,0),(.c18_2588,6),[0,4,3,1,2,5],[1,-1],[1],[-1,-1,1]⟩,
  ⟨(.c18_9772,0),(.c18_2588,6),[0,4,3,5,2,1],[0,-1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_9772,0),(.c18_5243,7),[0,3,5,1,2,4],[-1,-2],[1,3],[-1,-1,1]⟩,
  ⟨(.c18_9772,0),(.c18_5243,7),[0,3,5,4,2,1],[-1,-1],[0,1],[-1,-1,1]⟩,
  ⟨(.c18_9772,0),(.c18_5243,7),[0,5,3,1,2,4],[0,-1],[1,3],[-1,-1,1]⟩,
  ⟨(.c18_9772,0),(.c18_5243,7),[0,5,3,4,2,1],[1],[0,1],[-1,-1,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,3),[0,2,3,4,1,5],[-1,-4],[1,5],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,3),[0,2,3,5,1,4],[-1,-4],[1,3],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,3),[0,3,2,4,1,5],[0,-1],[1,5],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,3),[0,3,2,5,1,4],[0,1],[1,3],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,7),[0,1,2,4,3,5],[0,1],[1,3],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,7),[0,1,2,5,3,4],[-1,-1],[2,4],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,7),[0,2,1,4,3,5],[-1,-4],[1,3],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,7),[0,2,1,5,3,4],[-1,-3],[2,4],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,8),[0,2,3,4,1,5],[0,1],[1,2],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,8),[0,2,3,5,1,4],[1],[0,1],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,8),[0,3,2,4,1,5],[-1,-3],[1,2],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_6056,8),[0,3,2,5,1,4],[-1,-1],[0,1],[1,4,1]⟩,
  ⟨(.c18_9772,0),(.c18_9099,2),[0,1,5,3,2,4],[-1,-1],[2],[-1,1,1]⟩,
  ⟨(.c18_9772,0),(.c18_9099,2),[0,1,5,4,2,3],[1],[-2,2],[-1,1,1]⟩,
  ⟨(.c18_9772,0),(.c18_9099,2),[0,5,1,3,2,4],[-1,1],[2],[-1,1,1]⟩,
  ⟨(.c18_9772,0),(.c18_9099,2),[0,5,1,4,2,3],[1,-2],[-2,2],[-1,1,1]⟩,
  ⟨(.c19_488,0),(.c18_1673,7),[0,2,1,5,4,3],[-1,1],[1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,0),(.c18_1673,7),[0,5,1,2,4,3],[1,-1],[0,1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,0),(.c18_9099,4),[0,2,1,5,3,4],[2,-3],[-1,1],[-1,1,1]⟩,
  ⟨(.c19_488,0),(.c18_9099,4),[0,5,1,2,3,4],[2,-3],[-1,2],[-1,1,1]⟩,
  ⟨(.c19_488,0),(.c18_9099,7),[0,4,2,5,1,3],[3,-5],[-1,2],[-1,1,1]⟩,
  ⟨(.c19_488,0),(.c18_9099,7),[0,5,2,4,1,3],[3,-5],[-2,3],[-1,1,1]⟩,
  ⟨(.c19_488,1),(.c18_1673,4),[0,3,5,2,1,4],[-1,1],[0,-2,1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,1),(.c18_1673,4),[0,4,2,5,1,3],[1,-2,1],[-2,1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,1),(.c18_1673,5),[0,3,2,1,5,4],[1,-1],[0,1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,1),(.c18_1673,5),[0,4,1,2,5,3],[-1,1],[1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,1),(.c18_1673,6),[0,3,1,2,5,4],[0,-1],[1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,1),(.c18_1673,6),[0,4,2,1,5,3],[0,-1],[-1,1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,1),(.c18_2587,6),[0,1,2,4,5,3],[1],[0,-1,1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,1),(.c18_2587,6),[0,3,4,2,5,1],[1,-1],[0,1],[-1,1,-2,1]⟩,
  ⟨(.c19_488,1),(.c18_2588,3),[0,2,4,3,1,5],[1],[-2,1],[-1,-1,1]⟩,
  ⟨(.c19_488,1),(.c18_2588,3),[0,5,3,4,1,2],[-1,1],[-2,1],[-1,-1,1]⟩,
  ⟨(.c19_488,1),(.c18_5243,5),[0,1,5,4,3,2],[-1,-3],[-1,2],[-1,-1,1]⟩,
  ⟨(.c19_488,1),(.c18_5243,5),[0,2,4,5,3,1],[-3,-4],[1,3],[-1,-1,1]⟩,
  ⟨(.c19_488,9),(.c18_2587,9),[1,4,3,6,0,2,5],[-2,1,-4],[1,0,2],[-1,1,-2,1]⟩,
  ⟨(.c19_488,9),(.c18_2587,9),[1,4,5,6,0,2,3],[-4,2,-7],[2,-1,3],[-1,1,-2,1]⟩,
  ⟨(.c19_488,9),(.c18_2587,9),[1,6,3,4,2,0,5],[-2,1,-4],[1,-1,2],[-1,1,-2,1]⟩,
  ⟨(.c19_488,9),(.c18_2587,9),[1,6,5,4,2,0,3],[-4,2,-7],[2,-1,4],[-1,1,-2,1]⟩,
  ⟨(.c19_491,0),(.c18_5243,6),[0,2,1,3,5,4],[1],[0,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_5243,6),[0,2,1,4,5,3],[-1],[1,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_5243,6),[0,2,3,1,4,5],[-1,-2],[0,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_5243,6),[0,2,3,5,4,1],[-1,-2],[1,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_5243,6),[0,2,4,1,3,5],[-1,-2],[1,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_5243,6),[0,2,4,5,3,1],[-1,-2],[0,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_5243,6),[0,2,5,3,1,4],[-1],[1,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_5243,6),[0,2,5,4,1,3],[1],[0,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_6056,2),[0,4,1,2,5,3],[-1,-5],[0,2],[1,4,1]⟩,
  ⟨(.c19_491,0),(.c18_6056,2),[0,4,1,3,5,2],[-2,-7],[1,4],[1,4,1]⟩,
  ⟨(.c19_491,0),(.c18_6056,2),[0,4,2,1,3,5],[1,1],[0,2],[1,4,1]⟩,
  ⟨(.c19_491,0),(.c18_6056,2),[0,4,2,5,3,1],[-1,-4],[4,15],[1,4,1]⟩,
  ⟨(.c19_491,0),(.c18_6056,2),[0,4,3,1,2,5],[0,-1],[1,4],[1,4,1]⟩,
  ⟨(.c19_491,0),(.c18_6056,2),[0,4,3,5,2,1],[3,11],[8,30],[1,4,1]⟩,
  ⟨(.c19_491,0),(.c18_6056,2),[0,4,5,2,1,3],[-7,-26],[4,15],[1,4,1]⟩,
  ⟨(.c19_491,0),(.c18_6056,2),[0,4,5,3,1,2],[-19,-71],[8,30],[1,4,1]⟩,
  ⟨(.c19_491,0),(.c18_8302,3),[0,4,1,3,2,5],[-2,1],[1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_8302,3),[0,4,1,5,2,3],[-1,1],[1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_8302,3),[0,4,2,3,1,5],[3,-2],[-2,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_8302,3),[0,4,2,5,1,3],[-2,1],[1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_8302,3),[0,4,3,1,5,2],[0,-1],[1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_8302,3),[0,4,3,2,5,1],[1],[-2,1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_8302,3),[0,4,5,1,3,2],[-1,-1],[1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_8302,3),[0,4,5,2,3,1],[0,-1],[1],[-1,-1,1]⟩,
  ⟨(.c19_491,0),(.c18_9099,3),[0,4,1,3,2,5],[1,-2],[0,1],[-1,1,1]⟩,
  ⟨(.c19_491,0),(.c18_9099,3),[0,4,1,5,2,3],[1,-2],[-1,1],[-1,1,1]⟩,
  ⟨(.c19_491,0),(.c18_9099,3),[0,4,2,3,1,5],[1,-2],[-1,1],[-1,1,1]⟩,
  ⟨(.c19_491,0),(.c18_9099,3),[0,4,2,5,1,3],[1,-2],[0,1],[-1,1,1]⟩,
  ⟨(.c19_491,0),(.c18_9099,3),[0,4,3,1,5,2],[-1],[0,1],[-1,1,1]⟩,
  ⟨(.c19_491,0),(.c18_9099,3),[0,4,3,2,5,1],[1],[-1,1],[-1,1,1]⟩,
  ⟨(.c19_491,0),(.c18_9099,3),[0,4,5,1,3,2],[1],[-1,1],[-1,1,1]⟩,
  ⟨(.c19_491,0),(.c18_9099,3),[0,4,5,2,3,1],[-1],[0,1],[-1,1,1]⟩]

end Circles.Space.Retained
end

-- From sourcesDD.lean
section
/- SPDX-License-Identifier: MIT
Generated by sources_tables_lean.py. Parameters use the original chart coordinates.
Membership and exhaustiveness are separate obligations. -/
namespace Circles.Space.Retained

def dd : List MatchRow := [
  ⟨(.c18_1673,0),(.c18_1673,0),[0,1,2,3,4,5,6],[0,1],[1],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,1),(.c18_1673,1),[0,1,2,3,4,5],[2,-3,1],[-1,-3,2],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,2),(.c18_1673,2),[0,1,2,3,4,5,6],[3,14,-9],[17,-15,3],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,3),(.c18_1673,3),[0,1,2,3,4,5],[1,-2,1],[-1,-1,1],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,4),(.c18_1673,4),[0,1,2,3,4,5],[1],[1,-2,1],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,4),(.c18_1673,6),[0,5,2,3,4,1],[1,1,-1],[2,-3,1],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,5),(.c18_1673,5),[0,1,2,3,4,5],[0,1],[1],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,5),(.c18_2587,6),[0,2,4,3,1,5],[0,1],[1],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,6),(.c18_1673,6),[0,1,2,3,4,5],[1,-1,2],[0,0,1],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,7),(.c18_1673,7),[0,1,2,3,4,5],[1,3,-2],[4,-4,1],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,8),(.c18_1673,8),[0,1,2,3,4,5,6],[3,14,-9],[17,-15,3],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,9),(.c18_1673,9),[0,1,2,3,4,5,6],[31,23,-23],[54,-85,31],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,10),(.c18_1673,10),[0,1,2,3,4,5,6],[1,-1,1],[0,-1,1],[-1,1,-2,1]⟩,
  ⟨(.c18_1673,11),(.c18_1673,11),[0,1,2,3,4,5,6],[4,-8,3],[-4,-5,4],[-1,1,-2,1]⟩,
  ⟨(.c18_2498,0),(.c18_2498,0),[0,1,2,3,4,5,6],[1169,-3723,-6326],[-216,688,1169],[-1,3,6,1]⟩,
  ⟨(.c18_2498,3),(.c18_2498,3),[0,1,2,3,4,5],[4,-11,-29],[1,-5,4],[-1,3,6,1]⟩,
  ⟨(.c18_2498,6),(.c18_2498,6),[0,1,2,3,4,5],[1,-2,-4],[1,2,1],[-1,3,6,1]⟩,
  ⟨(.c18_2498,9),(.c18_2498,9),[0,1,2,3,4,5,6],[1,-3,-5],[0,1,1],[-1,3,6,1]⟩,
  ⟨(.c18_2527,0),(.c18_2527,0),[0,1,2,3,4,5,6],[3,-1,8,-3,3],[2,-1,6,-3,3],[-1,1,-3,3,-2,1]⟩,
  ⟨(.c18_2527,3),(.c18_2527,3),[0,1,2,3,4,5],[4,-7,7,-18,-2],[-3,-5,-6,-10,4],[-1,1,-3,3,-2,1]⟩,
  ⟨(.c18_2527,6),(.c18_2527,6),[0,1,2,3,4,5],[1,0,-1,3,-2],[1,-4,6,-4,1],[-1,1,-3,3,-2,1]⟩,
  ⟨(.c18_2527,9),(.c18_2527,9),[0,1,2,3,4,5,6],[9,-4,25,-12,12],[5,-2,15,-6,9],[-1,1,-3,3,-2,1]⟩,
  ⟨(.c18_2528,0),(.c18_2528,0),[0,1,2,3,4,5,6],[-5796,-8335,-4645],[1808,2600,1449],[4,7,5,1]⟩,
  ⟨(.c18_2528,3),(.c18_2528,3),[0,1,2,3,4,5],[-356,-511,-285],[112,160,89],[4,7,5,1]⟩,
  ⟨(.c18_2528,6),(.c18_2528,6),[0,1,2,3,4,5],[-8,-10,-5],[4,5,2],[4,7,5,1]⟩,
  ⟨(.c18_2528,9),(.c18_2528,9),[0,1,2,3,4,5,6],[-168,-242,-135],[52,75,42],[4,7,5,1]⟩,
  ⟨(.c18_2587,0),(.c18_2587,0),[0,1,2,3,4,5,6],[22,-9,39],[13,-5,22],[-1,1,-2,1]⟩,
  ⟨(.c18_2587,3),(.c18_2587,3),[0,1,2,3,4,5],[0,1],[1],[-1,1,-2,1]⟩,
  ⟨(.c18_2587,6),(.c18_2587,6),[0,1,2,3,4,5],[1,-1,2],[0,0,1],[-1,1,-2,1]⟩,
  ⟨(.c18_2587,9),(.c18_2587,9),[0,1,2,3,4,5,6],[4,-3,8],[1,0,4],[-1,1,-2,1]⟩,
  ⟨(.c18_2587,9),(.c18_2587,9),[2,1,0,5,6,3,4],[13,-5,22],[8,-4,13],[-1,1,-2,1]⟩,
  ⟨(.c18_2588,0),(.c18_2588,0),[0,1,2,3,4,5,6],[1,-2],[-3,1],[-1,-1,1]⟩,
  ⟨(.c18_2588,3),(.c18_2588,3),[0,1,2,3,4,5],[1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_2588,3),(.c18_5243,5),[0,3,1,4,5,2],[1,-2],[-3,1],[-1,-1,1]⟩,
  ⟨(.c18_2588,6),(.c18_2588,6),[0,1,2,3,4,5],[0,1],[1],[-1,-1,1]⟩,
  ⟨(.c18_2588,6),(.c18_2588,6),[0,5,2,4,3,1],[-1],[0,1],[-1,-1,1]⟩,
  ⟨(.c18_2588,9),(.c18_2588,9),[0,1,2,3,4,5,6],[1,-2],[-3,1],[-1,-1,1]⟩,
  ⟨(.c18_5241,0),(.c18_5241,0),[0,1,2,3,4,5],[0,1],[1],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,1),(.c18_5241,1),[0,1,2,3,4,5,6],[-9195964,-31098687,-41668731,-26190506,6723738],[5685169,22703017,38181242,34311630,9195964],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,2),(.c18_5241,2),[0,1,2,3,4,5],[-551,-1899,-2624,-1755,266],[305,1233,2102,1919,551],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,2),(.c18_5241,5),[0,3,2,4,1,5],[-21,-76,-113,-86,-4],[8,34,61,59,21],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,2),(.c18_5241,7),[0,3,1,4,5,2],[-21,-76,-113,-86,-4],[8,34,61,59,21],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,3),(.c18_5241,3),[0,1,2,3,4,5],[-449,-1354,-1449,-425,956],[442,1694,2718,2303,449],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,4),(.c18_5241,4),[0,1,2,3,4,5],[-7,-12,10,41,50],[16,59,90,71,7],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,5),(.c18_5241,5),[0,1,2,3,4,5],[-3580,-10776,-11468,-3261,7728],[3544,13592,21799,18468,3580],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,5),(.c18_5241,7),[0,5,1,3,4,2],[-43071,-141796,-181373,-102550,46317],[30488,120124,198947,175530,43071],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,6),(.c18_5241,6),[0,1,2,3,4,5],[-4584895,-20085604,-37137454,-36928519,-14238030],[-1746024,-5043189,-4834254,-483345,4584895],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,7),(.c18_5241,7),[0,1,2,3,4,5],[-2,-9,-18,-19,-9],[-1,-4,-5,-3,2],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,8),(.c18_5241,8),[0,1,2,3,4,5,6],[-1134276,-4121768,-6160916,-4720389,-268592],[415336,1779016,3219543,3134236,1134276],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,9),(.c18_5241,9),[0,1,2,3,4,5,6],[-165623,-730362,-1358676,-1358992,-532752],[-67870,-199315,-199631,-35883,165623],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,10),(.c18_5241,10),[0,1,2,3,4,5,6],[-1,-4,-6,-4],[0,1,3,3,1],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5241,11),(.c18_5241,11),[0,1,2,3,4,5,6,7],[-775028735,-2973615394,-4771505964,-4045045992,-787562144],[126499546,653695181,1380155153,1537524061,775028735],[1,4,7,7,3,1]⟩,
  ⟨(.c18_5243,0),(.c18_5243,0),[0,1,2,3,4,5],[0,1],[1],[-1,-1,1]⟩,
  ⟨(.c18_5243,1),(.c18_5243,1),[0,1,2,3,4,5,6],[3,4],[1,3],[-1,-1,1]⟩,
  ⟨(.c18_5243,2),(.c18_5243,2),[0,1,2,3,4,5],[1,3],[2,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,3),(.c18_5243,3),[0,1,2,3,4,5],[0,1],[1],[-1,-1,1]⟩,
  ⟨(.c18_5243,4),(.c18_5243,4),[0,1,2,3,4,5],[2,1],[-1,2],[-1,-1,1]⟩,
  ⟨(.c18_5243,5),(.c18_5243,5),[0,1,2,3,4,5],[1,3],[2,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,6),(.c18_5243,6),[0,1,2,3,4,5],[1,2],[1,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,6),(.c18_5243,6),[0,3,2,5,1,4],[-1],[0,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,6),(.c18_5243,6),[0,4,2,1,5,3],[-1],[0,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,6),(.c18_5243,6),[0,5,2,4,3,1],[1,2],[1,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,6),(.c18_8302,3),[0,1,4,5,3,2],[1,1],[0,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,6),(.c18_8302,3),[0,2,4,3,5,1],[1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,6),(.c18_8302,3),[0,3,4,1,2,5],[-2,1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,6),(.c18_8302,3),[0,5,4,2,1,3],[-2,1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,6),(.c18_9099,3),[0,1,4,5,3,2],[1],[0,1],[-1,1,1]⟩,
  ⟨(.c18_5243,6),(.c18_9099,3),[0,2,4,3,5,1],[1],[0,1],[-1,1,1]⟩,
  ⟨(.c18_5243,6),(.c18_9099,3),[0,3,4,1,2,5],[-1,2],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_5243,6),(.c18_9099,3),[0,5,4,2,1,3],[-1,2],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_5243,7),(.c18_5243,7),[0,1,2,3,4,5],[3,4],[1,3],[-1,-1,1]⟩,
  ⟨(.c18_5243,7),(.c18_5243,7),[0,1,2,5,4,3],[-2,-1],[1,3],[-1,-1,1]⟩,
  ⟨(.c18_5243,8),(.c18_5243,8),[0,1,2,3,4,5,6],[5,8],[3,5],[-1,-1,1]⟩,
  ⟨(.c18_5243,9),(.c18_5243,9),[0,1,2,3,4,5,6],[1,1],[0,1],[-1,-1,1]⟩,
  ⟨(.c18_5243,10),(.c18_5243,10),[0,1,2,3,4,5,6],[0,1],[1],[-1,-1,1]⟩,
  ⟨(.c18_5243,11),(.c18_5243,11),[0,1,2,3,4,5,6,7],[1,2],[1,1],[-1,-1,1]⟩,
  ⟨(.c18_5253,0),(.c18_5253,0),[0,1,2,3,4,5],[4,-32,40],[-24,32,8],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,1),(.c18_5253,1),[0,1,2,3,4,5,6],[824,-2508,1908],[-860,260,1648],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,2),(.c18_5253,2),[0,1,2,3,4,5],[4,-58,80],[-50,72,8],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,3),(.c18_5253,3),[0,1,2,3,4,5],[4,0,-8],[8,-16,8],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,3),(.c18_5253,5),[0,4,5,3,1,2],[1460,-3368,1720],[-448,-1200,2920],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,3),(.c18_5253,7),[0,5,4,3,1,2],[0,2],[2],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,4),(.c18_5253,4),[0,1,2,3,4,5],[0,2],[2],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,5),(.c18_5253,5),[0,1,2,3,4,5],[188,-824,824],[-448,448,376],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,5),(.c18_5253,7),[0,1,2,3,5,4],[36,-40,-24],[32,-96,72],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,6),(.c18_5253,6),[0,1,2,3,4,5],[4,-4,-4],[4,-12,8],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,7),(.c18_5253,7),[0,1,2,3,4,5],[36,-40,-24],[32,-96,72],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,8),(.c18_5253,8),[0,1,2,3,4,5,6],[21380,-54980,33924],[-12220,-8836,42760],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,9),(.c18_5253,9),[0,1,2,3,4,5,6],[64,-78,-32],[50,-160,128],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,10),(.c18_5253,10),[0,1,2,3,4,5,6],[33276,-67200,24440],[-648,-42112,66552],[-4,8,-8,8]⟩,
  ⟨(.c18_5253,11),(.c18_5253,11),[0,1,2,3,4,5,6,7],[2808,-6830,3852],[-1214,-1764,5616],[-4,8,-8,8]⟩,
  ⟨(.c18_6056,0),(.c18_6056,0),[0,1,2,3,4,5,6],[-19,-71],[5,19],[1,4,1]⟩,
  ⟨(.c18_6056,1),(.c18_6056,1),[0,1,2,3,4,5,6],[-11,-41],[3,11],[1,4,1]⟩,
  ⟨(.c18_6056,2),(.c18_6056,2),[0,1,2,3,4,5],[-1,-3],[1,1],[1,4,1]⟩,
  ⟨(.c18_6056,2),(.c18_6056,2),[0,5,3,2,4,1],[-4,-15],[1,4],[1,4,1]⟩,
  ⟨(.c18_6056,3),(.c18_6056,3),[0,1,2,3,4,5],[0,1],[1],[1,4,1]⟩,
  ⟨(.c18_6056,3),(.c18_6056,3),[0,1,3,2,4,5],[0,-1],[1,4],[1,4,1]⟩,
  ⟨(.c18_6056,3),(.c18_6056,7),[0,3,1,2,5,4],[0,-1],[1,4],[1,4,1]⟩,
  ⟨(.c18_6056,3),(.c18_6056,7),[0,3,2,1,5,4],[0,1],[1],[1,4,1]⟩,
  ⟨(.c18_6056,4),(.c18_6056,4),[0,1,2,3,4,5],[-4,-15],[1,4],[1,4,1]⟩,
  ⟨(.c18_6056,5),(.c18_6056,5),[0,1,2,3,4,5],[-1,-4],[0,1],[1,4,1]⟩,
  ⟨(.c18_6056,6),(.c18_6056,6),[0,1,2,3,4,5],[-1,-4],[0,1],[1,4,1]⟩,
  ⟨(.c18_6056,7),(.c18_6056,7),[0,1,2,3,4,5],[0,1],[1],[1,4,1]⟩,
  ⟨(.c18_6056,7),(.c18_6056,7),[0,2,1,3,4,5],[0,-1],[1,4],[1,4,1]⟩,
  ⟨(.c18_6056,8),(.c18_6056,8),[0,1,2,3,4,5],[-1,-4],[0,1],[1,4,1]⟩,
  ⟨(.c18_6056,9),(.c18_6056,9),[0,1,2,3,4,5,6],[-19,-71],[5,19],[1,4,1]⟩,
  ⟨(.c18_6056,10),(.c18_6056,10),[0,1,2,3,4,5,6],[-7,-26],[2,7],[1,4,1]⟩,
  ⟨(.c18_6056,11),(.c18_6056,11),[0,1,2,3,4,5,6,7],[-27,-101],[7,27],[1,4,1]⟩,
  ⟨(.c18_8302,0),(.c18_8302,0),[0,1,2,3,4],[1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_8302,0),(.c18_8302,0),[1,2,3,0,4],[-2,1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_8302,0),(.c18_8302,0),[2,3,0,1,4],[1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_8302,0),(.c18_8302,0),[3,0,1,2,4],[-2,1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_8302,1),(.c18_8302,1),[0,1,2,3,4,5],[0,1],[1],[-1,-1,1]⟩,
  ⟨(.c18_8302,1),(.c18_8302,1),[0,4,5,3,1,2],[-1],[0,1],[-1,-1,1]⟩,
  ⟨(.c18_8302,1),(.c18_9099,1),[0,2,1,4,3,5],[-2,3],[-1,2],[-1,1,1]⟩,
  ⟨(.c18_8302,1),(.c18_9099,1),[0,3,5,4,2,1],[0,-1],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_8302,1),(.c18_9099,8),[0,4,2,3,5,1],[-2,3],[-1,2],[-1,1,1]⟩,
  ⟨(.c18_8302,1),(.c18_9099,8),[0,5,1,3,4,2],[0,-1],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_8302,3),(.c18_8302,3),[0,1,2,3,4,5],[1],[-1,1],[-1,-1,1]⟩,
  ⟨(.c18_8302,3),(.c18_8302,3),[0,2,1,5,4,3],[0,1],[1],[-1,-1,1]⟩,
  ⟨(.c18_8302,3),(.c18_8302,3),[0,3,5,2,4,1],[0,-1],[1,1],[-1,-1,1]⟩,
  ⟨(.c18_8302,3),(.c18_8302,3),[0,5,3,1,4,2],[-1,-1],[1,2],[-1,-1,1]⟩,
  ⟨(.c18_8302,3),(.c18_9099,3),[0,1,2,3,4,5],[0,-1],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_8302,3),(.c18_9099,3),[0,2,1,5,4,3],[0,-1],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_8302,3),(.c18_9099,3),[0,3,5,2,4,1],[0,-1],[1],[-1,1,1]⟩,
  ⟨(.c18_8302,3),(.c18_9099,3),[0,5,3,1,4,2],[0,-1],[1],[-1,1,1]⟩,
  ⟨(.c18_8302,10),(.c18_8302,10),[0,1,2,3,4,5],[1,-1],[-2,1],[-1,-1,1]⟩,
  ⟨(.c18_8302,10),(.c18_8302,10),[1,0,4,3,2,5],[2,-1],[-3,2],[-1,-1,1]⟩,
  ⟨(.c18_9099,0),(.c18_9099,0),[0,1,2,3,4,5,6],[8,-13],[-5,8],[-1,1,1]⟩,
  ⟨(.c18_9099,1),(.c18_9099,1),[0,1,2,3,4,5],[3,-5],[-2,3],[-1,1,1]⟩,
  ⟨(.c18_9099,1),(.c18_9099,1),[0,5,3,2,4,1],[0,1],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,1),(.c18_9099,8),[0,1,5,4,3,2],[-1,-1],[1],[-1,1,1]⟩,
  ⟨(.c18_9099,1),(.c18_9099,8),[0,2,4,5,3,1],[1,-2],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,2),(.c18_9099,2),[0,1,2,3,4,5],[1,-1],[0,1],[-1,1,1]⟩,
  ⟨(.c18_9099,2),(.c18_9099,2),[0,5,2,4,3,1],[0,1],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,3),(.c18_9099,3),[0,1,2,3,4,5],[1,-2],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,3),(.c18_9099,3),[0,2,1,5,4,3],[1,-2],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,3),(.c18_9099,3),[0,3,5,2,4,1],[-1,-1],[1],[-1,1,1]⟩,
  ⟨(.c18_9099,3),(.c18_9099,3),[0,5,3,1,4,2],[-1,-1],[1],[-1,1,1]⟩,
  ⟨(.c18_9099,4),(.c18_9099,4),[0,1,2,3,4,5],[1,-1],[0,1],[-1,1,1]⟩,
  ⟨(.c18_9099,4),(.c18_9099,7),[0,2,4,1,3,5],[2,-3],[-1,2],[-1,1,1]⟩,
  ⟨(.c18_9099,5),(.c18_9099,5),[0,1,2,3,4,5],[1],[1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,6),(.c18_9099,6),[0,1,2,3,4,5],[1],[1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,7),(.c18_9099,7),[0,1,2,3,4,5],[1,-2],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,8),(.c18_9099,8),[0,1,2,3,4,5],[1,-2],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,8),(.c18_9099,8),[0,2,1,3,5,4],[-1,2],[-2,3],[-1,1,1]⟩,
  ⟨(.c18_9099,9),(.c18_9099,9),[0,1,2,3,4,5,6],[8,-13],[-5,8],[-1,1,1]⟩,
  ⟨(.c18_9099,10),(.c18_9099,10),[0,1,2,3,4,5,6],[1,-2],[-1,1],[-1,1,1]⟩,
  ⟨(.c18_9099,11),(.c18_9099,11),[0,1,2,3,4,5,6,7,8],[2,-1],[1,2],[-1,1,1]⟩,
  ⟨(.c19_238,0),(.c19_238,0),[0,1,2,3,4,5],[-34,58],[-10,17],[2,-4,1]⟩,
  ⟨(.c19_238,0),(.c19_238,2),[0,1,2,4,3,5],[-34,58],[-10,17],[2,-4,1]⟩,
  ⟨(.c19_238,0),(.c19_238,3),[0,3,2,4,5,1],[-140,239],[-41,70],[2,-4,1]⟩,
  ⟨(.c19_238,2),(.c19_238,2),[0,1,2,3,4,5],[-14,24],[-4,7],[2,-4,1]⟩,
  ⟨(.c19_238,2),(.c19_238,3),[0,3,2,5,4,1],[-338,577],[-99,169],[2,-4,1]⟩,
  ⟨(.c19_238,3),(.c19_238,3),[0,1,2,3,4,5],[-34,58],[-10,17],[2,-4,1]⟩,
  ⟨(.c19_238,6),(.c19_238,6),[0,1,2,3,4,5],[-4,7],[-1,2],[2,-4,1]⟩,
  ⟨(.c19_238,7),(.c19_238,7),[0,1,2,3,4,5],[-140,239],[-41,70],[2,-4,1]⟩,
  ⟨(.c19_238,9),(.c19_238,9),[0,1,2,3,4,5,6],[-58,99],[-17,29],[2,-4,1]⟩,
  ⟨(.c19_238,11),(.c19_238,11),[0,1,2,3,4,5,6],[-314,536],[-92,157],[2,-4,1]⟩,
  ⟨(.c19_238,11),(.c19_238,11),[0,2,1,4,3,6,5],[-314,536],[-92,157],[2,-4,1]⟩]

end Circles.Space.Retained
end

-- From CirclesBranches.lean
section
namespace Circles.Main
open Lean.Grind
def PairBound (K : Type) [Lean.Grind.Field K] (b : Nat) : Prop :=
  ∀ (P : Fin 13 → Space.Vec K) (i j : Fin 13), Space.noLines P → i ≠ j →
      Space.High P i → Space.High P j → Space.planes P ≤ b
end Circles.Main
/- SPDX-License-Identifier: MIT -/

/- Order the two anchors before splitting the arithmetic into three cases.
   The reversal changes only the order of the last two spatial coordinates.
   It preserves every determinant zero test. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx}

def reverseZW (p : Vec K) : Vec K := (p.1,p.2.1,p.2.2.2,p.2.2.1)

def switched (P : Idx → Vec K) := fun k => reverseZW (P k)

theorem swap_det (x y z w : Vec K) :
    d4 (reverseZW x) (reverseZW y) (reverseZW z) (reverseZW w) = -d4 x y z w := by
  simp only [reverseZW,d4,dot4,normal,dropX,dropY,dropB,dropA,d3,d2]; grind

theorem swap_mask (P : Idx → Vec K) : det_map P (switched P) id := by
  intro u v w z
  simp only [id,switched,swap_det]
  grind

theorem swap_pair (q : NormalizedPair P i j) : NormalizedPair (switched P) j i := by
  have lines : noLines (switched P) := by
    intro x y z hx
    obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp (q.lines _ _ _ hx)
    apply (noThree_iff _ _ _).mpr
    refine ⟨reverseZW w,?_⟩
    unfold switched
    rw [swap_det]
    grind
  have h₁ : switched P j = a := by unfold switched; rw [q.centerB]; rfl
  have h₂ : switched P i = b := by unfold switched; rw [q.centerA]; rfl
  have v := (same_mask (swap_mask P)).2
  refine ⟨lines,q.ne.symm,h₁,h₂,?_,?_,fun u x y => q.pencil u y x,?_,?_⟩
  · unfold High
    rw [← v]
    exact q.highB
  · unfold High
    rw [← v]
    exact q.highA
  · intro e
    exact chart lines (project_a e h₁) (separated_a lines e h₁)
  · intro e
    exact chart lines (project_b e h₂) (separated_b lines e h₂)

def Marked.transfer {f g : Vec K → Space.Triple K} (A : Marked P i j f)
    (e : ∀ p, g (reverseZW p) = f p) : Marked (switched P) i j g where
  m := A.m
  labels := A.labels
  root := A.root
  param := A.param
  mat := A.mat
  scale := A.scale
  opposite := A.opposite
  mem := A.mem
  level := ((same_mask (swap_mask P)).2 i).symm.trans A.level
  allowed := A.allowed
  mat_ne := A.mat_ne
  scale_ne := A.scale_ne
  image u := by unfold switched; rw [e]; exact A.image u

theorem ordered_named (q : NormalizedPair P i j) (T : Twins P i j) :
    ∃ (R : Idx → Vec K) (u v : Idx) (S : Twins R u v),
      planes P = planes R ∧ NormalizedPair R u v ∧ S.ordered ∧
      ((S.left.m = T.left.m ∧ S.right.m = T.right.m) ∨
       (S.left.m = T.right.m ∧ S.right.m = T.left.m)) := by
  by_cases h : T.ordered
  · exact ⟨P,i,j,T,rfl,q,h,.inl ⟨rfl,rfl⟩⟩
  have ex (y : V) := onto_finite T.inj y
  obtain ⟨g,hg⟩ := Classical.skolem.mp ex
  let A : Marked (switched P) j i dropA := T.right.transfer (fun _ => rfl)
  let B : Marked (switched P) i j dropB := T.left.transfer (fun _ => rfl)
  have gn : Function.Injective g := fun x y e =>
    (hg x).symm.trans ((congrArg T.sync e).trans (hg y))
  have ge : g A.root = B.root := T.inj ((hg _).trans T.anchor.symm)
  have ga (y : V) (hy : y ≠ A.root) : B.labels.index (g y) = A.labels.index y := by
    have hx : g y ≠ T.left.root := fun e => hy ((hg _).symm.trans
      ((congrArg T.sync e).trans T.anchor))
    have eq := T.agree (g y) hx
    rw [hg] at eq
    exact eq.symm
  let S : Twins (switched P) j i := ⟨A,B,g,gn,ge,ga⟩
  refine ⟨_,_,_,S,(same_mask (swap_mask P)).1,swap_pair q,?_,.inr ⟨rfl,rfl⟩⟩
  exact Nat.le_of_not_ge h

theorem ordered_twins (q : NormalizedPair P i j) (T : Twins P i j) :
    ∃ (R : Idx → Vec K) (u v : Idx) (S : Twins R u v),
      planes P = planes R ∧ NormalizedPair R u v ∧ S.ordered := by
  obtain ⟨R,u,v,S,e,hR,ho,_⟩ := ordered_named q T
  exact ⟨R,u,v,S,e,hR,ho⟩

theorem Model.free_bound (m : Model) (r : V) : m.free = true ↔ m.key r < 48 := by
  revert r
  cases m <;> decide +kernel

def allMatches : List MatchRow := ff ++ fd ++ dd

def Finished (K : Type) [Lean.Grind.Field K] (n : Nat) : Prop :=
  ∀ (P : Idx → Vec K) (i j : Idx), NormalizedPair P i j → ∀ (T : Twins P i j)
    (H : T.Pairing), Reduction.Compatible H → T.ordered → Validated allMatches H → planes P ≤ n

theorem combine (hff : Branch ff K true true) (hfd : Branch fd K true false)
    (hdd : Branch dd K false false) {T : Twins P i j} (H : T.Pairing)
    (hc : Reduction.Compatible H) (ho : T.ordered) : Validated allMatches H := by
  cases l : T.left.m.free <;> cases r : T.right.m.free
  · obtain ⟨e,he,hv⟩ := hdd H hc ho l r
    exact ⟨e,List.mem_append.mpr (.inr he),hv⟩
  · have hr := (T.right.m.free_bound T.right.root).mp r
    have hl := (T.left.m.free_bound T.left.root).mpr (Nat.lt_of_le_of_lt ho hr)
    rw [l] at hl
    contradiction
  · obtain ⟨e,he,hv⟩ := hfd H hc ho l r
    exact ⟨e,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr he))),hv⟩
  · obtain ⟨e,he,hv⟩ := hff H hc ho l r
    exact ⟨e,List.mem_append.mpr (.inl (List.mem_append.mpr (.inl he))),hv⟩
end Circles.Space.Retained
end

-- From searchOrders.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

def ordersAux (B : List Nat) : List Nat → List Nat → List (List Nat)
  | [], _ => [[]]
  | x::xs, todo => todo.flatMap fun y =>
      if B[y]? = some x then
        (ordersAux B xs (todo.erase y)).map (fun z => y::z)
      else []

/- All size-preserving bijections, in lexicographic order of the images. -/
def orders (A B : List Nat) : List (List Nat) :=
  if A.length = B.length then ordersAux B A (List.range B.length) else []

theorem ordersAux_mem {B : List Nat} {A todo L : List Nat} (h : L.Nodup)
    (hs : L ⊆ todo) (he : L.map (fun i => B[i]?) = A.map some) :
    L ∈ ordersAux B A todo := by
  induction L generalizing A todo with
  | nil =>
    cases A with
    | nil => exact List.mem_cons_self
    | cons => simp at he
  | cons y ys ih =>
    cases A with
    | nil => simp at he
    | cons x xs =>
      simp only [List.map_cons,List.cons.injEq] at he
      have hn := List.nodup_cons.mp h
      have sub : ys ⊆ todo.erase y := by
        intro z hz
        have ne : z ≠ y := fun h => hn.1 (h ▸ hz)
        exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem _ hz))
      rw [ordersAux]
      apply List.mem_flatMap.mpr
      refine ⟨y,hs List.mem_cons_self,?_⟩
      rw [if_pos he.1]
      exact List.mem_map.mpr ⟨ys,ih hn.2 sub he.2,rfl⟩

theorem order_mem {n m : Nat} (A B : List Nat) (ha : A.length=n) (hb : B.length=m)
    (f : Fin n → Fin m) (hi : Function.Injective f) (ho : Function.Surjective f)
    (hs : ∀ s, A[s.val]? = B[(f s).val]?) :
    ((List.finRange n).map fun s => (f s).val) ∈ orders A B := by
  have hn : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun _ e => by grind [Function.Injective])
      (List.nodup_finRange n))
  have hp : ((List.finRange n).map f).Perm (List.finRange m) := by
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange m)).mpr
    intro t
    obtain ⟨s,he⟩ := ho t
    exact ⟨fun _ => List.mem_finRange t, fun _ => List.mem_map.mpr ⟨s,List.mem_finRange _,he⟩⟩
  have eq : n=m := by simpa using hp.length_eq
  rw [orders,if_pos (ha.trans (eq.trans hb.symm))]
  apply ordersAux_mem
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (hi (Fin.ext e))) (List.nodup_finRange n)
  · intro i h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (by rw [hb]; exact (f s).isLt)
  · rw [List.map_map]
    apply List.ext_getElem (by simp [ha])
    intro i h₁ h₂
    have hn : i<n := by simpa using h₁
    have h := hs ⟨i,hn⟩
    simp only [List.getElem_map,List.getElem_finRange,Function.comp_apply]
    exact h.symm.trans (List.getElem?_eq_getElem (by omega))

def Model.sizes (m : Model) (r : V) : List Nat := (m.blocks r).map List.length

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

theorem Twins.Pairing.order_mem (H : T.Pairing) :
    H.sigma ∈ orders (T.left.m.sizes T.left.root) (T.right.m.sizes T.right.root) := by
  apply Retained.order_mem _ _ (List.length_map _) (List.length_map _) H.perm H.inj H.onto
  intro s
  simp only [Model.sizes,List.getElem?_map,List.getElem?_eq_getElem s.isLt,
    List.getElem?_eq_getElem (H.perm s).isLt,Option.map_some]
  exact congrArg some (H.length s)

theorem Twins.Pairing.sigma_at (H : T.Pairing) (s : T.left.Slot) :
    H.sigma[s.val]? = some (H.perm s).val := by
  simp [sigma,List.getElem?_eq_getElem s.isLt]

end Circles.Space.Retained
end

-- From searchMarks.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Classify.Twelve

def ranked : Bool → List Model
  | true => [.c18_4701,.c18_9772,.c19_488,.c19_491]
  | false => [.c18_1673,.c18_2498,.c18_2527,.c18_2528,.c18_2587,.c18_2588,
      .c18_5241,.c18_5243,.c18_5253,.c18_6056,.c18_8302,.c18_9099,.c19_238]

def marks (free : Bool) : List (Model × V) :=
  (ranked free).flatMap fun m => m.roots.map fun r => (m,r)

theorem mark_mem {m : Model} {r : V} {b : Bool} (hf : m.free = b) (hr : r ∈ m.roots) :
    (m,r) ∈ marks b := by
  subst b
  have h : m ∈ ranked m.free := by cases m <;> simp [Model.free,ranked]
  exact List.mem_flatMap.mpr ⟨m,h,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

theorem marks_length : (marks true).length = 10 ∧ (marks false).length = 103 := by decide +kernel

end Circles.Space.Retained
end

-- From PivotCases.lean
section
namespace Circles.Space.Retained
open Classify.Twelve
theorem pivotCases (r : V) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by
  revert r
  decide +kernel
end Circles.Space.Retained
end

-- From DirectionTail.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

def SliceBranch (table : List MatchRow) (K : Type) [Lean.Grind.Field K] (A B : List Nat) : Prop :=
  ∀ {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} (H : T.Pairing),
    Reduction.Compatible H → T.ordered → T.left.m.rank ∈ A → T.right.m.rank ∈ B →
      Validated table H

def FinishedOn (K : Type) [Lean.Grind.Field K] (n : Nat) (A B : List Nat) : Prop :=
  ∀ (P : Idx → Vec K) (i j : Idx), NormalizedPair P i j → ∀ (T : Twins P i j)
    (H : T.Pairing), Reduction.Compatible H → T.ordered →
      T.left.m.rank ∈ A → T.right.m.rank ∈ B → Validated allMatches H → planes P ≤ n

def SortedBound (K : Type) [Lean.Grind.Field K] (m n : Model) : Prop :=
  m.rank ∈ activeSlice ∧ n.rank ∈ activeSlice ∧
  ∀ (P : Idx → Vec K) (i j : Idx), NormalizedPair P i j → ∀ (T : Twins P i j)
    (H : T.Pairing), Reduction.Compatible H → T.ordered →
      ((T.left.m.rank = m.rank ∧ T.right.m.rank = n.rank) ∨
       (T.left.m.rank = n.rank ∧ T.right.m.rank = m.rank)) → planes P ≤ 53

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx}
  {m n : Model} {A B : List Nat} {table : List MatchRow}

theorem Twins.orderedRank {T : Twins P i j} (h : T.ordered) :
    T.left.m.rank ≤ T.right.m.rank := by
  unfold Twins.ordered Model.key at h
  have := T.right.root.isLt
  omega

theorem SortedBound.symm (h : SortedBound K m n) : SortedBound K n m :=
  ⟨h.2.1,h.1, fun P i j q T H hc ho r => h.2.2 P i j q T H hc ho r.symm⟩

theorem SortedBound.of_slice (hm : m.rank ∈ ([10] : List Nat)) (hn : n.rank ∈ ([10, 11] : List Nat)) (ho : m.rank ≤ n.rank)
    (hb : SliceBranch table K ([10] : List Nat) ([10, 11] : List Nat)) (inc : ∀ z ∈ table, z ∈ allMatches)
    (ht : FinishedOn K 53 ([10] : List Nat) ([10, 11] : List Nat)) : SortedBound K m n := by
  have ha : ∀ i ∈ ([10] : List Nat), i ∈ activeSlice := by
    intro i hi
    simp [activeSlice] at hi ⊢ <;> omega
  have hb' : ∀ i ∈ ([10, 11] : List Nat), i ∈ activeSlice := by
    intro i hi
    simp [activeSlice] at hi ⊢ <;> omega
  refine ⟨ha _ hm,hb' _ hn,?_⟩
  intro Q u v q T H hc hs hr
  have e : T.left.m.rank = m.rank ∧ T.right.m.rank = n.rank := by
    have := Twins.orderedRank hs
    rcases hr with h|h
    · exact h
    · omega
  have l : T.left.m.rank ∈ ([10] : List Nat) := e.1.symm ▸ hm
  have r : T.right.m.rank ∈ ([10, 11] : List Nat) := e.2.symm ▸ hn
  obtain ⟨z,hz,hv⟩ := hb H hc hs l r
  exact ht Q u v q T H hc hs l r ⟨z,inc z hz,hv⟩

theorem ff_in_all (z : MatchRow) (h : z ∈ ff) : z ∈ allMatches :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))

theorem fd_in_all (z : MatchRow) (h : z ∈ fd) : z ∈ allMatches :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))

theorem dd_in_all (z : MatchRow) (h : z ∈ dd) : z ∈ allMatches :=
  List.mem_append.mpr (.inr h)

theorem Model.free_rank (m : Model) : m.free = true ↔ m.rank < 4 := by
  cases m <;> decide +kernel

theorem SliceBranch.of_branch {l r : Bool} (h : Branch table K l r)
    (ha : ∀ x ∈ A, decide (x < 4) = l) (hb : ∀ x ∈ B, decide (x < 4) = r) :
    SliceBranch table K A B := by
  intro Q u v T H hc ho hl hr
  have e (m : Model) : m.free = decide (m.rank < 4) := by cases m <;> rfl
  exact h H hc ho ((e _).trans (ha _ hl)) ((e _).trans (hb _ hr))

variable [Lean.Grind.IsCharP K 0]

theorem named_mark (ha : m.rank ∈ activeSlice) (h : noLines P) (hj : j ≠ i) (pr : Vec K → Triple K) (e : Others i)
    (C : Chart P i e (fun u => pr (P (e.index u)))) (hl : valence P i = m.level)
    {f : V → V} (hf : Function.Injective f)
    (hm : ∀ a b c, (a,b,c) ∈ m.table →
      _root_.Orchard.Appears (allLines (fun u => pr (P (e.index u)))) (f a) (f b) (f c)) :
    ∃ A : Marked P i j pr, A.m = m := by
  obtain ⟨r,hr⟩ := e.onto j hj
  obtain ⟨s,hs,g,hg,hg',t,M,ht,⟨hm',hp⟩,_⟩ := m.rooted ha h C hl hf hm r
  obtain ⟨w,hw⟩ := Classical.skolem.mp hp
  exact ⟨⟨m,reindex e hg,s,t,M,w,(congrArg e.index hg').trans hr,hs,hl,ht,hm',
    fun u => (hw u).1,fun u => (hw u).2⟩,rfl⟩

theorem direction_bound (q : NormalizedPair P i j) (em : Others i) (en : Others j)
    (lm : valence P i = m.level) (ln : valence P j = n.level)
    {f g : V → V} (hf : Function.Injective f) (hg : Function.Injective g)
    (hm : ∀ a b c, (a,b,c) ∈ m.table →
      _root_.Orchard.Appears (allLines (firstChart P em)) (f a) (f b) (f c))
    (hn : ∀ a b c, (a,b,c) ∈ n.table →
      _root_.Orchard.Appears (allLines (secondChart P en)) (g a) (g b) (g c))
    (h : SortedBound K m n) : planes P ≤ 53 := by
  obtain ⟨L,hL⟩ := named_mark h.1 q.lines q.ne.symm dropA em (q.chartA em) lm hf hm
  obtain ⟨R,hR⟩ := named_mark h.2.1 q.lines q.ne dropB en (q.chartB en) ln hg hn
  obtain ⟨T,tl,tr⟩ := sync_named L R
  obtain ⟨Q,u,v,S,eq,hQ,ho,hs⟩ := ordered_named q T
  obtain ⟨H⟩ := S.pairing hQ
  rw [eq]
  apply h.2.2 Q u v hQ S H (Reduction.compatible hQ H) ho
  rw [tl,tr,hL,hR] at hs
  rcases hs with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨congrArg Model.rank a,congrArg Model.rank b⟩
  · exact .inr ⟨congrArg Model.rank a,congrArg Model.rank b⟩

end Circles.Space.Retained
end
-- From Saturated.lean
section
/- SPDX-License-Identifier: MIT
  The original full_weighted proof, with arbitrary plane supports. -/
namespace Circles.Space
open Lean.Grind
variable {K : Type} [Lean.Grind.Field K] {P : Fin 13 → Vec K}
variable {m : Nat} {s : Fin 13 → Fin m → Prop}

def PlaneSupport (P : Fin 13 → Vec K) (S : Fin 13 → Prop) : Prop :=
  count S = 4 ∧ ∃ n : Vec K, n ≠ (0,0,0,0) ∧ ∀ u, dot4 n (P u) = 0 ↔ S u

theorem saturated_weight (lines : noLines P)
    (hs : ∀ t, PlaneSupport P (fun u => s u t))
    (sep : ∀ t v, (∀ u, s u t ↔ s u v) → t = v)
    (full : ∀ S, PlaneSupport P S → ∃ t, ∀ u, s u t ↔ S u)
    (w : (Fin 13 → Prop) → Prop) :
    count (fun t => w (fun u => s u t)) =
    count (fun r => w (fun u => member u (row r)) ∧
      Events.single near (fun t => zeroRow P (row t)) r) := by
  let R := fun j r => w (fun i => s i j) ∧ (fun i => s i j) = (fun i => member i (row r))
  have left (j : Fin m) : bit (w (fun i => s i j)) = count (R j) := by
    by_cases h : w (fun i => s i j)
    · obtain ⟨q,hq,eq⟩ := support_four (hs j).1
      obtain ⟨r,hr⟩ := row_census.complete q hq
      have he : (fun i => s i j) = (fun i => member i (row r)) :=
        funext fun i => propext ((eq i).trans (hr i).symm)
      rw [bit_yes h, ← count_one r]
      apply count_eq
      intro k
      constructor
      · intro hk
        subst k
        exact ⟨h,he⟩
      · rintro ⟨_,hk⟩
        exact row_census.unique k r fun u hu => Eq.mp (congrFun (hk.symm.trans he) u) hu
    · rw [bit_no h, count_empty _ (fun _ hj => h hj.1)]
  have right (r : Fin 715) : count (fun j => R j r) =
      bit (w (fun i => member i (row r)) ∧ exactRow P (row r)) := by
    let S := fun i => member i (row r)
    by_cases h : w S ∧ exactRow P (row r)
    · obtain ⟨j,hj⟩ := full S ⟨row_four r,h.2⟩
      have he : (fun i => s i j) = S := funext fun i => propext (hj i)
      rw [bit_yes h, ← count_one j]
      apply count_eq
      intro k
      constructor
      · rintro ⟨a,hk⟩
        exact sep k j fun u => Iff.of_eq (congrFun (hk.trans he.symm) u)
      · intro hk
        subst k
        exact ⟨he.symm ▸ h.1,he⟩
    · rw [bit_no h]
      apply count_empty
      rintro j ⟨hj,he⟩
      exact h ⟨Eq.mp (congrArg w he) hj, (Eq.mp (congrArg (PlaneSupport P) he) (hs j)).2⟩
  have he := exact715 P lines
  have step := sum_eq left
  rw [sum_count_swap R, sum_eq right] at step
  change count _ = count (fun r => _ ∧ Events.single near (fun t => zeroRow P (row t)) r)
  rw [← he]
  exact step

theorem saturated_score (lines : noLines P)
    (hs : ∀ t, PlaneSupport P (fun u => s u t))
    (sep : ∀ t v, (∀ u, s u t ↔ s u v) → t = v)
    (full : ∀ S, PlaneSupport P S → ∃ t, ∀ u, s u t ↔ S u) :
    m = planes P ∧ ∀ i, count (s i) = valence P i := by
  refine ⟨?_,fun i => saturated_weight lines hs sep full (fun u => u i)⟩
  have h := saturated_weight lines hs sep full fun _ => True
  rw [count_all _ (fun _ => trivial)] at h
  exact h.trans (count_eq fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩)
end Circles.Space
end

-- From Separate.lean
section
/- SPDX-License-Identifier: MIT -/
section
namespace Circles.Space.Retained.Projected
variable {K : Type} [Lean.Grind.Field K]
variable {P : Idx → Vec K}

/- Any pair of labels can be separated by a plane from a specified third label. -/
def Separates (P : Idx → Vec K) : Prop :=
  ∀ a b c, distinct3 a b c →
    ∃ n : Vec K, dot4 n (P a) = 0 ∧ dot4 n (P b) = 0 ∧ dot4 n (P c) ≠ 0

theorem separates_of_noLines (h : noLines P) : Separates P := by
  intro i j k hd
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp (h _ _ _ hd)
  obtain ⟨hi,hj,_⟩ := normal_orthogonal (P i) (P j) w
  refine ⟨normal (P i) (P j) w,hi,hj,?_⟩
  change d4 (P i) (P j) w (P k) ≠ 0
  rw [d4_swap34]
  grind

private theorem d4_of_zero {x y z : Vec K} (h : normal x y z = (0,0,0,0)) (w : Vec K) :
    d4 x y z w = 0 := by
  simp only [d4,h,dot4]
  grind

private theorem veczero {p : Vec K}
    (h : p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0) :
    p = (0,0,0,0) :=
  Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))

private theorem erase_last {x y z n : Vec K}
    (h : normal x y z = (0,0,0,0))
    (hx : dot4 n x = 0) (hy : dot4 n y = 0) (hz : dot4 n z ≠ 0)
    (w : Vec K) : normal x y w = (0,0,0,0) := by
  have idn := cofactor_identity n x y z w
  rw [d4_of_zero h w,h,hx,hy] at idn
  simp only [smul4,sub4,Prod.mk.injEq] at idn
  apply veczero
  grind

private theorem erase_middle {x y n : Vec K}
    (h : ∀ z, normal x y z = (0,0,0,0))
    (hx : dot4 n x = 0) (hy : dot4 n y ≠ 0)
    (z w : Vec K) : normal x z w = (0,0,0,0) := by
  have idn := cofactor_identity n x y z w
  rw [d4_of_zero (h z) w,h z,h w,hx] at idn
  simp only [smul4,sub4,Prod.mk.injEq] at idn
  apply veczero
  grind

private theorem erase_first {x n : Vec K}
    (h : ∀ y z, normal x y z = (0,0,0,0)) (hx : dot4 n x ≠ 0)
    (y z w : Vec K) : normal y z w = (0,0,0,0) := by
  have idn := cofactor_identity n x y z w
  rw [d4_of_zero (h y z) w,h y z,h y w,h z w] at idn
  simp only [smul4,sub4,Prod.mk.injEq] at idn
  apply veczero
  grind

theorem noLines_of_separates (h : Separates P) : noLines P := by
  intro i j k hd hzero
  obtain ⟨n,ni,nj,nk⟩ := h i j k hd
  obtain ⟨m,mi,_,mj⟩ := h i k j ⟨hd.2.1,hd.1,Ne.symm hd.2.2⟩
  obtain ⟨l,_,_,li⟩ := h j k i ⟨hd.2.2,Ne.symm hd.1,Ne.symm hd.2.1⟩
  have all := erase_first (erase_middle (erase_last hzero ni nj nk) mi mj) li
  have f := all (1,0,0,0) (0,1,0,0) (0,0,1,0)
  simp only [normal,dropX,dropY,dropA,dropB,d3,d2,Prod.mk.injEq] at f
  grind

end Circles.Space.Retained.Projected
end
end

-- From Packed.lean
section
/- SPDX-License-Identifier: MIT -/
section
namespace Circles.Space.Retained.Projected
open Classify.Twelve

/- Each twelve-bit word stores three labels, most significant nibble first. -/
def digit (r a b : Nat) : V := Fin.ofNat 12 ((r >>> (12*a+b))%16)

def decoded (n r : Nat) : List Tri :=
  (List.range n).map (fun a => (digit r a 8, digit r a 4, digit r a 0))

def codeOf : Model → Nat
  | .c18_1673 => 0x7ab69a56848b46737936b34525723a18915b14a126078059024013
  | .c18_2498 => 0x89b79a6ab67858a46937b34525924723615614813a05704b038012
  | .c18_2527 => 0x78968b67a59a49b4583ab35734626924718a15612307b038025014
  | .c18_2528 => 0x89b79a6ab57846845936735a34b26924718a15612307b038025014
  | .c18_2587 => 0x78a68967b59a49b4563ab35834727923616a14812508b057024013
  | .c18_2588 => 0x89a7ab69b56846745937835a34b27923616a14812508b057024013
  | .c18_4701 => 0x9ab78956b45836834726725924a23b16915714b13a08a046035012
  | .c18_5241 => 0x79a58947b46837835626a25724923b16714513a08a06905b034012
  | .c18_5243 => 0x57856948947b38a36727926a24523b17a14613509a06805b034012
  | .c18_5253 => 0x89a67956847b45937834626a25723b17a13512405b04803a029016
  | .c18_6056 => 0x67a59a56848a46945738937b2ab27823417913512608b036025014
  | .c18_8302 => 0x89a57856a47936835934b28b24623719b16714512a069048025013
  | .c18_9099 => 0x59a57848a46937936828926724523b18b16a14713507a056034012
  | .c18_9772 => 0x58947945636935734827826a23b17a16814b12508a06705b024013
  | .c19_238 => 0x69a67858947b37a35634828b25724617914513b12a08a05b049023016
  | .c19_488 => 0x79a67856949b38934528a25724623b16a15b1481370ab058047036012
  | .c19_491 => 0x9ab67858946937934527a25624823b16a15714b13808a05b047036012

def levelOf (r : Nat) : Nat := if r < 2^216 then 18 else 19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem checked (m : Model) :
    m.level = levelOf (codeOf m) ∧
      m.table = decoded m.level (codeOf m) := by
  cases m <;> decide +kernel

theorem mem_decoded (m : Model) (a b c : V) (h : (a,b,c) ∈ m.table) :
    ∃ j < m.level, digit (codeOf m) j 8 = a ∧ digit (codeOf m) j 4 = b ∧
      digit (codeOf m) j 0 = c := by
  rw [(checked m).2] at h
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
  exact ⟨j,List.mem_range.mp hj,by simpa only [Prod.mk.injEq] using eq⟩

theorem decoded_mem (m : Model) (a : Nat) (ha : a < m.level) :
    (digit (codeOf m) a 8, digit (codeOf m) a 4, digit (codeOf m) a 0) ∈ m.table := by
  rw [(checked m).2]
  exact List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩

end Circles.Space.Retained.Projected
end
end

-- From Anchor.lean
section
/- SPDX-License-Identifier: MIT -/
section
namespace Circles.Space.Retained.Projected
open Classify.Twelve

def ranked : List Nat := [
  0x9ab78956b45836834726725924a23b16915714b13a08a046035012,
  0x58947945636935734827826a23b17a16814b12508a06705b024013,
  0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,
  0x9ab67858946937934527a25624823b16a15714b13808a05b047036012,
  0x7ab69a56848b46737936b34525723a18915b14a126078059024013,
  0x89b79a6ab67858a46937b34525924723615614813a05704b038012,
  0x78968b67a59a49b4583ab35734626924718a15612307b038025014,
  0x89b79a6ab57846845936735a34b26924718a15612307b038025014,
  0x78a68967b59a49b4563ab35834727923616a14812508b057024013,
  0x89a7ab69b56846745937835a34b27923616a14812508b057024013,
  0x79a58947b46837835626a25724923b16714513a08a06905b034012,
  0x57856948947b38a36727926a24523b17a14613509a06805b034012,
  0x89a67956847b45937834626a25723b17a13512405b04803a029016,
  0x67a59a56848a46945738937b2ab27823417913512608b036025014,
  0x89a57856a47936835934b28b24623719b16714512a069048025013,
  0x59a57848a46937936828926724523b18b16a14713507a056034012,
  0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]

theorem model_of_rank (x : Nat) (hx : x < 17) :
    ∃ m : Model, m.rank = x ∧ codeOf m = ranked[x]! := by
  have hs : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨.c18_4701,rfl,rfl⟩
  · exact ⟨.c18_9772,rfl,rfl⟩
  · exact ⟨.c19_488,rfl,rfl⟩
  · exact ⟨.c19_491,rfl,rfl⟩
  · exact ⟨.c18_1673,rfl,rfl⟩
  · exact ⟨.c18_2498,rfl,rfl⟩
  · exact ⟨.c18_2527,rfl,rfl⟩
  · exact ⟨.c18_2528,rfl,rfl⟩
  · exact ⟨.c18_2587,rfl,rfl⟩
  · exact ⟨.c18_2588,rfl,rfl⟩
  · exact ⟨.c18_5241,rfl,rfl⟩
  · exact ⟨.c18_5243,rfl,rfl⟩
  · exact ⟨.c18_5253,rfl,rfl⟩
  · exact ⟨.c18_6056,rfl,rfl⟩
  · exact ⟨.c18_8302,rfl,rfl⟩
  · exact ⟨.c18_9099,rfl,rfl⟩
  · exact ⟨.c19_238,rfl,rfl⟩

theorem level_high (m : Model) : m.level = 18 ∨ m.level = 19 := by
  cases m <;> decide +kernel

variable {K : Type} [Lean.Grind.Field K]
    {P Q : Idx → Vec K} {i : Idx} {e : Others i} {S : V → Space.Triple K}

/- The labels of this chart are linked to the original, unnormalized space. -/
def Anchor (P : Idx → Vec K) (i : Idx) (v r : Nat) : Prop :=
  v = levelOf r ∧ ∃ f : V → Idx, Function.Injective f ∧ (∀ u, f u ≠ i) ∧
    ∀ a : Nat, a < levelOf r →
      PlaneSupport P (fun u => u=i ∨ u=f (digit r a 8) ∨ u=f (digit r a 4) ∨ u=f (digit r a 0))

theorem transfer (h : noLines P) (he : det_map P Q id) (C : Chart Q i e S)
    {a b c : V} (hd : distinct3 a b c)
    (hp : ExactPlane P i (e.index a) (e.index b) (e.index c)) :
    _root_.Orchard.Appears (allLines S) a b c := by
  obtain ⟨n,hn,supp⟩ := hp
  have ht := h (e.index a) (e.index b) i
    ⟨fun eq => hd.1 (e.inj _ _ eq),e.mem _,e.mem _⟩
  have hv := plane_iff ht hn
    ((supp _).mpr (Or.inr (Or.inl rfl)))
    ((supp _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    ((supp _).mpr (Or.inl rfl))
  apply (appears_iff_exact C.distinct hd).mpr
  intro u
  have inj (x y : V) : e.index x = e.index y ↔ x=y := ⟨e.inj _ _,congrArg e.index⟩
  refine (C.projection a b u).symm.trans ((he (e.index a) (e.index b) i (e.index u)).symm.trans
    ((hv _).symm.trans ((supp _).trans ?_)))
  simp only [e.mem u,inj,false_or]

theorem anchor_chart (h : noLines P) (he : det_map P Q id) (C : Chart Q i e S)
    {m : Model} {v : Nat} (hv : v = valence P i)
    (ha : Anchor P i v (codeOf m)) :
    valence Q i = m.level ∧
    ∃ g : V → V, Function.Injective g ∧ ∀ a b c, (a,b,c) ∈ m.table →
      _root_.Orchard.Appears (allLines S) (g a) (g b) (g c) := by
  obtain ⟨hl,f,hf,hi,hp⟩ := ha
  have exists_index : ∀ u, ∃ x, e.index x = f u := fun u => e.onto (f u) (hi u)
  obtain ⟨g,hg⟩ := Classical.skolem.mp exists_index
  have inj : Function.Injective g := by
    intro u w eq
    exact hf ((hg u).symm.trans ((congrArg e.index eq).trans (hg w)))
  have lv : v = m.level := hl.trans (checked m).1.symm
  refine ⟨((same_mask he).2 i).symm.trans (hv.symm.trans lv),g,inj,?_⟩
  intro a b c ht
  obtain ⟨hab,hbc⟩ := (mem_blocks a b c).mp ((m.valid.1).1 ht)
  have hd : distinct3 (g a) (g b) (g c) :=
    ⟨fun eq => Fin.ne_of_lt hab (inj eq),fun eq => Fin.ne_of_lt (Fin.lt_trans hab hbc) (inj eq),
      fun eq => Fin.ne_of_lt hbc (inj eq)⟩
  apply transfer h he C hd
  rw [hg a,hg b,hg c]
  obtain ⟨j,hj,ea,eb,ec⟩ := mem_decoded m a b c ht
  rw [← ea,← eb,← ec]
  exact (hp j ((checked m).1 ▸ hj)).2

end Circles.Space.Retained.Projected
end
end

-- From AnchorBound.lean
section
/- SPDX-License-Identifier: MIT -/
section
namespace Circles.Space.Retained.Projected

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  {P : Idx → Vec K} {i j : Idx} {m : Nat} {s : Idx → Fin m → Prop}
  {x y : Nat} {A B : List Nat} {tbl : List MatchRow}

/- Rank-ordered entry for the two actual projections. The two relabelings
are independent, but both remain tied to the same space by the determinant map. -/
theorem ranked_bound
    (hsplit : Separates P) (hne : i ≠ j)
    (hs : ∀ t, PlaneSupport P (fun u => s u t))
    (sep : ∀ t v, (∀ u, s u t ↔ s u v) → t = v)
    (full : ∀ S, PlaneSupport P S → ∃ t, ∀ u, s u t ↔ S u)
    (hxy : x ≤ y) (hy : y < 17)
    (hi : Anchor P i (count (s i)) ranked[x]!)
    (hj : Anchor P j (count (s j)) ranked[y]!)
    (bound : ∀ a b : Model, a.rank = x → b.rank = y → SortedBound K a b) :
    m ≤ 53 := by
  obtain ⟨a,ha,hka⟩ := model_of_rank x (Nat.lt_of_le_of_lt hxy hy)
  obtain ⟨b,hb,hkb⟩ := model_of_rank y hy
  rw [← hka] at hi
  rw [← hkb] at hj
  have lines := noLines_of_separates hsplit
  obtain ⟨hm,hv⟩ := saturated_score lines hs sep full
  have hl : valence P i = a.level := (hv i).symm.trans (hi.1.trans (checked a).1.symm)
  have hr : valence P j = b.level := (hv j).symm.trans (hj.1.trans (checked b).1.symm)
  have hh : High P i := by unfold High; rw [hl]; exact level_high a
  have hk : High P j := by unfold High; rw [hr]; exact level_high b
  obtain ⟨Q,he,hp,hq⟩ := normalized_pair lines hne hh hk
  obtain ⟨em⟩ := others_exist i
  obtain ⟨en⟩ := others_exist j
  obtain ⟨lm,f,hf,lf⟩ := anchor_chart lines he (hq.chartA em) (hv i) hi
  obtain ⟨ln,g,hg,lg⟩ := anchor_chart lines he (hq.chartB en) (hv j) hj
  rw [hm,hp]
  exact direction_bound hq em en lm ln hf hg lf lg (bound a b ha hb)

/- This form also handles slices in which the same model occurs on both sides. -/
theorem slice_bound
    (hsplit : Separates P) (hne : i ≠ j)
    (hs : ∀ t, PlaneSupport P (fun u => s u t))
    (sep : ∀ t v, (∀ u, s u t ↔ s u v) → t = v)
    (full : ∀ S, PlaneSupport P S → ∃ t, ∀ u, s u t ↔ S u)
    (hxy : x ≤ y) (hy : y < 17)
    (hi : Anchor P i (count (s i)) ranked[x]!)
    (hj : Anchor P j (count (s j)) ranked[y]!)
    (hxA : x ∈ ([10] : List Nat)) (hyB : y ∈ ([10, 11] : List Nat))
    (branch : SliceBranch tbl K ([10] : List Nat) ([10, 11] : List Nat))
    (inc : ∀ z ∈ tbl, z ∈ allMatches) (tail : FinishedOn K 53 ([10] : List Nat) ([10, 11] : List Nat)) :
    m ≤ 53 := by
  apply ranked_bound hsplit hne hs sep full hxy hy hi hj
  intro a b ha hb
  exact SortedBound.of_slice (ha.symm ▸ hxA) (hb.symm ▸ hyB)
    (by rw [ha,hb]; exact hxy) branch inc tail

end Circles.Space.Retained.Projected
end
end

-- compatJData
section
/- SPDX-License-Identifier: MIT
   Generated by compat_jtable.py. -/
namespace Circles.Space.Retained
open Classify.Twelve

abbrev JRow := Nat × Nat × Nat × Nat × Nat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_0 : List JRow := [(0,1,2,3,32),(0,1,2,4,4),(0,1,2,5,0),(0,1,3,4,32),(0,1,3,5,4),(0,1,4,5,2),(0,2,3,4,21),(0,2,3,5,2),(0,2,4,5,6),(0,3,4,5,16),(1,2,3,4,6),(1,2,3,5,31),(1,2,4,5,32),(1,3,4,5,22),(2,3,4,5,0)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_1 : List JRow := [(0,1,2,3,10),(0,1,2,4,24),(0,1,2,5,19),(0,1,2,6,17),(0,1,3,4,4),(0,1,3,5,22),(0,1,3,6,31),(0,1,4,5,32),(0,1,4,6,32),(0,1,5,6,6),(0,2,3,4,13),(0,2,3,5,27),(0,2,3,6,27),(0,2,4,5,14),(0,2,4,6,22),(0,2,5,6,31),(0,3,4,5,2),(0,3,4,6,0),(0,3,5,6,32),(0,4,5,6,4),(1,2,3,4,12),(1,2,3,5,28),(1,2,3,6,29),(1,2,4,5,7),(1,2,4,6,15),(1,2,5,6,15),(1,3,4,5,16),(1,3,4,6,2),(1,3,5,6,0),(1,4,5,6,21),(2,3,4,5,32),(2,3,4,6,4),(2,3,5,6,32),(2,4,5,6,21),(3,4,5,6,6)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_2 : List JRow := [(0,1,2,3,6),(0,1,2,4,0),(0,1,2,5,21),(0,1,3,4,22),(0,1,3,5,32),(0,1,4,5,16),(0,2,3,4,31),(0,2,3,5,32),(0,2,4,5,2),(0,3,4,5,4),(1,2,3,4,32),(1,2,3,5,4),(1,2,4,5,6),(1,3,4,5,2),(2,3,4,5,0)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_3 : List JRow := [(0,1,2,3,16),(0,1,2,4,2),(0,1,2,5,6),(0,1,3,4,4),(0,1,3,5,2),(0,1,4,5,0),(0,2,3,4,22),(0,2,3,5,0),(0,2,4,5,32),(0,3,4,5,31),(1,2,3,4,32),(1,2,3,5,21),(1,2,4,5,4),(1,3,4,5,32),(2,3,4,5,6)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_4 : List JRow := [(0,1,2,3,4),(0,1,2,4,2),(0,1,2,5,32),(0,1,3,4,32),(0,1,3,5,6),(0,1,4,5,22),(0,2,3,4,6),(0,2,3,5,21),(0,2,4,5,16),(0,3,4,5,0),(1,2,3,4,0),(1,2,3,5,32),(1,2,4,5,4),(1,3,4,5,31),(2,3,4,5,2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_5 : List JRow := [(0,1,2,3,0),(0,1,2,4,31),(0,1,2,5,2),(0,1,3,4,22),(0,1,3,5,16),(0,1,4,5,4),(0,2,3,4,6),(0,2,3,5,21),(0,2,4,5,32),(0,3,4,5,32),(1,2,3,4,32),(1,2,3,5,6),(1,2,4,5,0),(1,3,4,5,2),(2,3,4,5,4)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_6 : List JRow := [(0,1,2,3,21),(0,1,2,4,32),(0,1,2,5,21),(0,1,3,4,6),(0,1,3,5,27),(0,1,4,5,4),(0,2,3,4,4),(0,2,3,5,0),(0,2,4,5,32),(0,3,4,5,31),(1,2,3,4,32),(1,2,3,5,0),(1,2,4,5,6),(1,3,4,5,4),(2,3,4,5,2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_7 : List JRow := [(0,1,2,3,21),(0,1,2,4,32),(0,1,2,5,2),(0,1,3,4,6),(0,1,3,5,0),(0,1,4,5,31),(0,2,3,4,32),(0,2,3,5,16),(0,2,4,5,4),(0,3,4,5,22),(1,2,3,4,4),(1,2,3,5,6),(1,2,4,5,0),(1,3,4,5,32),(2,3,4,5,2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_8 : List JRow := [(0,1,2,3,16),(0,1,2,4,13),(0,1,2,5,21),(0,1,2,6,14),(0,1,3,4,21),(0,1,3,5,0),(0,1,3,6,6),(0,1,4,5,16),(0,1,4,6,32),(0,1,5,6,22),(0,2,3,4,31),(0,2,3,5,6),(0,2,3,6,27),(0,2,4,5,31),(0,2,4,6,27),(0,2,5,6,4),(0,3,4,5,2),(0,3,4,6,32),(0,3,5,6,31),(0,4,5,6,4),(1,2,3,4,31),(1,2,3,5,2),(1,2,3,6,0),(1,2,4,5,31),(1,2,4,6,2),(1,2,5,6,31),(1,3,4,5,6),(1,3,4,6,4),(1,3,5,6,32),(1,4,5,6,2),(2,3,4,5,2),(2,3,4,6,32),(2,3,5,6,4),(2,4,5,6,6),(3,4,5,6,0)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_9 : List JRow := [(0,1,2,3,17),(0,1,2,4,12),(0,1,2,5,20),(0,1,2,6,29),(0,1,3,4,16),(0,1,3,5,21),(0,1,3,6,32),(0,1,4,5,2),(0,1,4,6,4),(0,1,5,6,32),(0,2,3,4,11),(0,2,3,5,28),(0,2,3,6,18),(0,2,4,5,20),(0,2,4,6,15),(0,2,5,6,18),(0,3,4,5,6),(0,3,4,6,2),(0,3,5,6,4),(0,4,5,6,0),(1,2,3,4,6),(1,2,3,5,4),(1,2,3,6,27),(1,2,4,5,2),(1,2,4,6,2),(1,2,5,6,31),(1,3,4,5,0),(1,3,4,6,22),(1,3,5,6,6),(1,4,5,6,31),(2,3,4,5,32),(2,3,4,6,21),(2,3,5,6,4),(2,4,5,6,6),(3,4,5,6,32)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_10 : List JRow := [(0,1,2,3,32),(0,1,2,4,27),(0,1,2,5,21),(0,1,2,6,0),(0,1,3,4,31),(0,1,3,5,32),(0,1,3,6,6),(0,1,4,5,2),(0,1,4,6,0),(0,1,5,6,21),(0,2,3,4,27),(0,2,3,5,4),(0,2,3,6,2),(0,2,4,5,6),(0,2,4,6,21),(0,2,5,6,0),(0,3,4,5,4),(0,3,4,6,22),(0,3,5,6,32),(0,4,5,6,16),(1,2,3,4,32),(1,2,3,5,6),(1,2,3,6,4),(1,2,4,5,22),(1,2,4,6,21),(1,2,5,6,27),(1,3,4,5,0),(1,3,4,6,32),(1,3,5,6,4),(1,4,5,6,6),(2,3,4,5,31),(2,3,4,6,6),(2,3,5,6,31),(2,4,5,6,2),(3,4,5,6,2)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5241_11 : List JRow := [(0,1,2,3,20),(0,1,2,4,32),(0,1,2,5,2),(0,1,2,6,0),(0,1,2,7,31),(0,1,3,4,11),(0,1,3,5,29),(0,1,3,6,24),(0,1,3,7,18),(0,1,4,5,14),(0,1,4,6,4),(0,1,4,7,2),(0,1,5,6,21),(0,1,5,7,32),(0,1,6,7,6),(0,2,3,4,28),(0,2,3,5,19),(0,2,3,6,9),(0,2,3,7,29),(0,2,4,5,13),(0,2,4,6,31),(0,2,4,7,0),(0,2,5,6,16),(0,2,5,7,4),(0,2,6,7,22),(0,3,4,5,8),(0,3,4,6,29),(0,3,4,7,15),(0,3,5,6,11),(0,3,5,7,20),(0,3,6,7,28),(0,4,5,6,31),(0,4,5,7,27),(0,4,6,7,32),(0,5,6,7,32),(1,2,3,4,6),(1,2,3,5,4),(1,2,3,6,27),(1,2,3,7,32),(1,2,4,5,27),(1,2,4,6,2),(1,2,4,7,4),(1,2,5,6,6),(1,2,5,7,0),(1,2,6,7,32),(1,3,4,5,31),(1,3,4,6,21),(1,3,4,7,21),(1,3,5,6,4),(1,3,5,7,31),(1,3,6,7,27),(1,4,5,6,22),(1,4,5,7,13),(1,4,6,7,0),(1,5,6,7,4),(2,3,4,5,4),(2,3,4,6,22),(2,3,4,7,32),(2,3,5,6,31),(2,3,5,7,2),(2,3,6,7,31),(2,4,5,6,21),(2,4,5,7,22),(2,4,6,7,6),(2,5,6,7,2),(3,4,5,6,14),(3,4,5,7,16),(3,4,6,7,0),(3,5,6,7,6),(4,5,6,7,27)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_0 : List JRow := [(0,1,2,3,30),(0,1,2,4,34),(0,1,2,5,33),(0,1,3,4,35),(0,1,3,5,33),(0,1,4,5,1),(0,2,3,4,33),(0,2,3,5,25),(0,2,4,5,30),(0,3,4,5,3),(1,2,3,4,1),(1,2,3,5,3),(1,2,4,5,35),(1,3,4,5,34),(2,3,4,5,33)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_1 : List JRow := [(0,1,2,3,34),(0,1,2,4,33),(0,1,2,5,33),(0,1,2,6,35),(0,1,3,4,36),(0,1,3,5,35),(0,1,3,6,33),(0,1,4,5,5),(0,1,4,6,34),(0,1,5,6,34),(0,2,3,4,33),(0,2,3,5,1),(0,2,3,6,3),(0,2,4,5,1),(0,2,4,6,1),(0,2,5,6,1),(0,3,4,5,33),(0,3,4,6,35),(0,3,5,6,30),(0,4,5,6,1),(1,2,3,4,34),(1,2,3,5,30),(1,2,3,6,1),(1,2,4,5,1),(1,2,4,6,30),(1,2,5,6,3),(1,3,4,5,34),(1,3,4,6,5),(1,3,5,6,1),(1,4,5,6,30),(2,3,4,5,5),(2,3,4,6,34),(2,3,5,6,30),(2,4,5,6,1),(3,4,5,6,34)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_2 : List JRow := [(0,1,2,3,3),(0,1,2,4,35),(0,1,2,5,37),(0,1,3,4,33),(0,1,3,5,35),(0,1,4,5,3),(0,2,3,4,34),(0,2,3,5,34),(0,2,4,5,30),(0,3,4,5,1),(1,2,3,4,1),(1,2,3,5,30),(1,2,4,5,34),(1,3,4,5,34),(2,3,4,5,5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_3 : List JRow := [(0,1,2,3,1),(0,1,2,4,33),(0,1,2,5,5),(0,1,3,4,33),(0,1,3,5,34),(0,1,4,5,1),(0,2,3,4,5),(0,2,3,5,34),(0,2,4,5,1),(0,3,4,5,30),(1,2,3,4,1),(1,2,3,5,30),(1,2,4,5,33),(1,3,4,5,35),(2,3,4,5,34)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_4 : List JRow := [(0,1,2,3,35),(0,1,2,4,33),(0,1,2,5,1),(0,1,3,4,36),(0,1,3,5,34),(0,1,4,5,5),(0,2,3,4,34),(0,2,3,5,3),(0,2,4,5,33),(0,3,4,5,35),(1,2,3,4,5),(1,2,3,5,33),(1,2,4,5,1),(1,3,4,5,33),(2,3,4,5,1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_5 : List JRow := [(0,1,2,3,30),(0,1,2,4,5),(0,1,2,5,33),(0,1,3,4,34),(0,1,3,5,35),(0,1,4,5,1),(0,2,3,4,34),(0,2,3,5,34),(0,2,4,5,1),(0,3,4,5,30),(1,2,3,4,1),(1,2,3,5,1),(1,2,4,5,33),(1,3,4,5,33),(2,3,4,5,5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_6 : List JRow := [(0,1,2,3,33),(0,1,2,4,33),(0,1,2,5,5),(0,1,3,4,1),(0,1,3,5,1),(0,1,4,5,1),(0,2,3,4,5),(0,2,3,5,33),(0,2,4,5,33),(0,3,4,5,1),(1,2,3,4,1),(1,2,3,5,1),(1,2,4,5,1),(1,3,4,5,1),(2,3,4,5,1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_7 : List JRow := [(0,1,2,3,1),(0,1,2,4,5),(0,1,2,5,1),(0,1,3,4,34),(0,1,3,5,30),(0,1,4,5,34),(0,2,3,4,30),(0,2,3,5,3),(0,2,4,5,30),(0,3,4,5,1),(1,2,3,4,34),(1,2,3,5,30),(1,2,4,5,34),(1,3,4,5,5),(2,3,4,5,1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_8 : List JRow := [(0,1,2,3,34),(0,1,2,4,33),(0,1,2,5,30),(0,1,2,6,35),(0,1,3,4,30),(0,1,3,5,33),(0,1,3,6,1),(0,1,4,5,25),(0,1,4,6,3),(0,1,5,6,33),(0,2,3,4,35),(0,2,3,5,1),(0,2,3,6,33),(0,2,4,5,3),(0,2,4,6,34),(0,2,5,6,1),(0,3,4,5,33),(0,3,4,6,1),(0,3,5,6,5),(0,4,5,6,33),(1,2,3,4,1),(1,2,3,5,35),(1,2,3,6,3),(1,2,4,5,33),(1,2,4,6,1),(1,2,5,6,34),(1,3,4,5,3),(1,3,4,6,30),(1,3,5,6,1),(1,4,5,6,30),(2,3,4,5,34),(2,3,4,6,30),(2,3,5,6,33),(2,4,5,6,35),(3,4,5,6,1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_9 : List JRow := [(0,1,2,3,35),(0,1,2,4,34),(0,1,2,5,1),(0,1,2,6,33),(0,1,3,4,1),(0,1,3,5,34),(0,1,3,6,3),(0,1,4,5,35),(0,1,4,6,30),(0,1,5,6,33),(0,2,3,4,33),(0,2,3,5,30),(0,2,3,6,34),(0,2,4,5,3),(0,2,4,6,35),(0,2,5,6,1),(0,3,4,5,33),(0,3,4,6,1),(0,3,5,6,35),(0,4,5,6,34),(1,2,3,4,3),(1,2,3,5,33),(1,2,3,6,1),(1,2,4,5,33),(1,2,4,6,1),(1,2,5,6,5),(1,3,4,5,30),(1,3,4,6,30),(1,3,5,6,1),(1,4,5,6,1),(2,3,4,5,25),(2,3,4,6,30),(2,3,5,6,33),(2,4,5,6,33),(3,4,5,6,3)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_10 : List JRow := [(0,1,2,3,36),(0,1,2,4,35),(0,1,2,5,36),(0,1,2,6,23),(0,1,3,4,37),(0,1,3,5,3),(0,1,3,6,30),(0,1,4,5,34),(0,1,4,6,35),(0,1,5,6,30),(0,2,3,4,25),(0,2,3,5,26),(0,2,3,6,36),(0,2,4,5,5),(0,2,4,6,35),(0,2,5,6,36),(0,3,4,5,35),(0,3,4,6,34),(0,3,5,6,1),(0,4,5,6,33),(1,2,3,4,34),(1,2,3,5,1),(1,2,3,6,30),(1,2,4,5,33),(1,2,4,6,35),(1,2,5,6,30),(1,3,4,5,30),(1,3,4,6,3),(1,3,5,6,1),(1,4,5,6,1),(2,3,4,5,35),(2,3,4,6,37),(2,3,5,6,3),(2,4,5,6,34),(3,4,5,6,30)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def j18_5243_11 : List JRow := [(0,1,2,3,33),(0,1,2,4,30),(0,1,2,5,1),(0,1,2,6,3),(0,1,2,7,1),(0,1,3,4,1),(0,1,3,5,1),(0,1,3,6,1),(0,1,3,7,1),(0,1,4,5,1),(0,1,4,6,30),(0,1,4,7,5),(0,1,5,6,33),(0,1,5,7,1),(0,1,6,7,1),(0,2,3,4,34),(0,2,3,5,5),(0,2,3,6,35),(0,2,3,7,33),(0,2,4,5,30),(0,2,4,6,1),(0,2,4,7,34),(0,2,5,6,34),(0,2,5,7,1),(0,2,6,7,30),(0,3,4,5,1),(0,3,4,6,3),(0,3,4,7,33),(0,3,5,6,33),(0,3,5,7,1),(0,3,6,7,1),(0,4,5,6,35),(0,4,5,7,33),(0,4,6,7,34),(0,5,6,7,5),(1,2,3,4,35),(1,2,3,5,33),(1,2,3,6,34),(1,2,3,7,5),(1,2,4,5,3),(1,2,4,6,1),(1,2,4,7,34),(1,2,5,6,35),(1,2,5,7,1),(1,2,6,7,30),(1,3,4,5,1),(1,3,4,6,30),(1,3,4,7,33),(1,3,5,6,5),(1,3,5,7,1),(1,3,6,7,1),(1,4,5,6,34),(1,4,5,7,33),(1,4,6,7,34),(1,5,6,7,33),(2,3,4,5,34),(2,3,4,6,33),(2,3,4,7,36),(2,3,5,6,36),(2,3,5,7,33),(2,3,6,7,34),(2,4,5,6,33),(2,4,5,7,35),(2,4,6,7,5),(2,5,6,7,34),(3,4,5,6,34),(3,4,5,7,5),(3,4,6,7,35),(3,5,6,7,33),(4,5,6,7,36)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.ids (m : Model) (r : V) : List JRow :=
  match m, r.val with
  | .c18_5241, 0 => j18_5241_0
  | .c18_5241, 1 => j18_5241_1
  | .c18_5241, 2 => j18_5241_2
  | .c18_5241, 3 => j18_5241_3
  | .c18_5241, 4 => j18_5241_4
  | .c18_5241, 5 => j18_5241_5
  | .c18_5241, 6 => j18_5241_6
  | .c18_5241, 7 => j18_5241_7
  | .c18_5241, 8 => j18_5241_8
  | .c18_5241, 9 => j18_5241_9
  | .c18_5241, 10 => j18_5241_10
  | .c18_5241, 11 => j18_5241_11
  | .c18_5243, 0 => j18_5243_0
  | .c18_5243, 1 => j18_5243_1
  | .c18_5243, 2 => j18_5243_2
  | .c18_5243, 3 => j18_5243_3
  | .c18_5243, 4 => j18_5243_4
  | .c18_5243, 5 => j18_5243_5
  | .c18_5243, 6 => j18_5243_6
  | .c18_5243, 7 => j18_5243_7
  | .c18_5243, 8 => j18_5243_8
  | .c18_5243, 9 => j18_5243_9
  | .c18_5243, 10 => j18_5243_10
  | .c18_5243, 11 => j18_5243_11
  | _, _ => []
end Circles.Space.Retained
end

-- palette
section
namespace Circles.P5

def tagGroup (i : Nat) : Nat :=
  if i < 7 then i else if i < 38 then 7 else 8
end Circles.P5
end

-- searchJFilter
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Classify.Twelve

def JAgree (a b : Model × V) (sigma : List Nat) : Prop :=
  ∀ q ∈ a.1.ids a.2, ∀ p ∈ b.1.ids b.2,
    List.Perm [sigma[q.1]?.getD 0,sigma[q.2.1]?.getD 0,
      sigma[q.2.2.1]?.getD 0,sigma[q.2.2.2.1]?.getD 0]
      [p.1,p.2.1,p.2.2.1,p.2.2.2.1] → P5.tagGroup q.2.2.2.2 = P5.tagGroup p.2.2.2.2

end Circles.Space.Retained
end

-- searchJCases
section
/- SPDX-License-Identifier: MIT
Generated by search_jcases.py. -/
namespace Circles.Space.Retained
open Classify.Twelve

set_option maxRecDepth 10000 in
def candidates : List ((Model × V) × (Model × V) × List Nat) := [((.c18_5241,0),(.c18_5241,0),[0, 1, 2, 3, 4, 5]),((.c18_5241,1),(.c18_5241,1),[0, 1, 2, 3, 4, 5, 6]),((.c18_5241,2),(.c18_5241,2),[0, 1, 2, 3, 4, 5]),((.c18_5241,2),(.c18_5241,5),[0, 3, 2, 4, 1, 5]),((.c18_5241,2),(.c18_5241,7),[0, 3, 1, 4, 5, 2]),((.c18_5241,3),(.c18_5241,3),[0, 1, 2, 3, 4, 5]),((.c18_5241,4),(.c18_5241,4),[0, 1, 2, 3, 4, 5]),((.c18_5241,5),(.c18_5241,5),[0, 1, 2, 3, 4, 5]),((.c18_5241,5),(.c18_5241,7),[0, 5, 1, 3, 4, 2]),((.c18_5241,6),(.c18_5241,6),[0, 1, 2, 3, 4, 5]),((.c18_5241,7),(.c18_5241,7),[0, 1, 2, 3, 4, 5]),((.c18_5241,8),(.c18_5241,8),[0, 1, 2, 3, 4, 5, 6]),((.c18_5241,9),(.c18_5241,9),[0, 1, 2, 3, 4, 5, 6]),((.c18_5241,10),(.c18_5241,10),[0, 1, 2, 3, 4, 5, 6]),((.c18_5241,11),(.c18_5241,11),[0, 1, 2, 3, 4, 5, 6, 7])]
end Circles.Space.Retained
end

-- CirclesJBase
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

variable {K : Type} [Lean.Grind.Field K]

def jratio (n d : K) := (n^2 - n*d + d^2)^3 / (n*d*(n-d))^2

def Model.jval (m : Model) (r : V) (t : K) (a b c d : Nat) : K :=
  jratio (m.br r t d a * m.br r t c b) (m.br r t d b * m.br r t c a)

end Circles.Space.Retained
end

-- CirclesJ
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Ratios
variable {K : Type} [Lean.Grind.Field K]

theorem jratio_symm (n d : K) : jratio n d = jratio d n := by
  have p : n^2 - n*d + d^2 = d^2 - d*n + n^2 := by grind
  have q : (n*d*(n-d))^2 = (d*n*(d-n))^2 := by grind
  unfold jratio
  rw [p,q]

theorem jratio_flip (n d : K) : jratio n d = jratio (-n) (d-n) := by
  have p : n^2 - n*d + d^2 = (-n)^2 - (-n)*(d-n) + (d-n)^2 := by grind
  have q : (n*d*(n-d))^2 = ((-n)*(d-n)*(-n-(d-n)))^2 := by grind
  unfold jratio
  rw [p,q]

private theorem cancel_div (x y k : K) (h : k ≠ 0) : (k*x)/(k*y) = x/y := by
  by_cases e : y = 0
  · rw [e,Lean.Grind.Semiring.mul_zero,Lean.Grind.Field.div_zero,Lean.Grind.Field.div_zero]
  have u : (k*x)/(k*y)*(k*y) = k*x := Lean.Grind.Field.div_mul_cancel (by grind)
  have v : x/y*y = x := Lean.Grind.Field.div_mul_cancel e
  grind

theorem jratio_scale (n d k : K) (h : k ≠ 0) : jratio (k*n) (k*d) = jratio n d := by
  have p : ((k*n)^2 - k*n*(k*d) + (k*d)^2)^3 = k^6*(n^2 - n*d + d^2)^3 := by grind
  have q : (k*n*(k*d)*(k*n-k*d))^2 = k^6*(n*d*(n-d))^2 := by grind
  unfold jratio
  rw [p,q]
  apply cancel_div
  grind

theorem relation (r a b c d : Space.Triple K) :
    d3 r d a * d3 r c b - d3 r d b * d3 r c a = d3 r d c * d3 r a b := by
  have h := exchange r d r c a b
  have e : d3 r d r = 0 := by simp only [d3,d2]; grind
  rw [e] at h
  grind

variable (m : Model) (r : V) (t : K)

theorem Model.cross (a b c d : Nat) :
    m.br r t d a * m.br r t c b - m.br r t d b * m.br r t c a =
    m.br r t d c * m.br r t a b := relation _ _ _ _ _

theorem Model.neg (a b : Nat) : m.br r t a b = -m.br r t b a := by
  simp only [br,d3,d2]; grind

theorem Model.swap12 (a b c d : Nat) : m.jval r t a b c d = m.jval r t b a c d :=
  jratio_symm _ _

theorem Model.swap34 (a b c d : Nat) : m.jval r t a b c d = m.jval r t a b d c := by
  unfold jval
  rw [jratio_symm]
  congr 1 <;> grind

theorem Model.swap23 (a b c d : Nat) : m.jval r t a b c d = m.jval r t a c b d := by
  unfold jval
  rw [jratio_flip,m.neg r t b c,m.neg r t b a]
  have h := m.cross r t a b c d
  congr 1 <;> grind

private theorem pairPerm (a b c d y z : Nat) (h : [c,d].Perm [y,z]) :
    m.jval r t a b c d = m.jval r t a b y z := by
  have h₁ : y ∈ [c,d] := h.symm.subset List.mem_cons_self
  have h₂ : z ∈ [c,d] := h.symm.subset (by simp)
  have h₃ : c ∈ [y,z] := h.subset List.mem_cons_self
  have h₄ : d ∈ [y,z] := h.subset (by simp)
  simp at h₁ h₂ h₃ h₄
  have s := m.swap34 r t a b c d
  grind

private theorem triPerm (a b c d x y z : Nat) (h : [b,c,d].Perm [x,y,z]) :
    m.jval r t a b c d = m.jval r t a x y z := by
  have hx : x ∈ [b,c,d] := h.symm.subset List.mem_cons_self
  simp at hx
  rcases hx with e|e|e
  · subst x
    exact pairPerm m r t _ _ _ _ _ _ h.cons_inv
  · subst x
    exact (m.swap23 r t a b c d).trans
      (pairPerm m r t _ _ _ _ _ _ ((List.Perm.swap b c [d]).trans h).cons_inv)
  · subst x
    have s := (List.Perm.cons b (List.Perm.swap c d [])).trans h
    exact (m.swap34 r t a b c d).trans ((m.swap23 r t a b d c).trans
      (pairPerm m r t _ _ _ _ _ _ ((List.Perm.swap b d [c]).trans s).cons_inv))

theorem Model.jval_perm {a b c d w x y z : Nat} (h : [a,b,c,d].Perm [w,x,y,z]) :
    m.jval r t a b c d = m.jval r t w x y z := by
  have hw : w ∈ [a,b,c,d] := h.symm.subset List.mem_cons_self
  simp at hw
  rcases hw with e|e|e|e
  · subst w
    exact triPerm m r t _ _ _ _ _ _ _ h.cons_inv
  · subst w
    exact (m.swap12 r t a b c d).trans
      (triPerm m r t _ _ _ _ _ _ _ ((List.Perm.swap a b [c,d]).trans h).cons_inv)
  · subst w
    have s := (List.Perm.cons a (List.Perm.swap b c [d])).trans h
    exact (m.swap23 r t a b c d).trans ((m.swap12 r t a c b d).trans
      (triPerm m r t _ _ _ _ _ _ _ ((List.Perm.swap a c [b,d]).trans s).cons_inv))
  · subst w
    have u := (List.Perm.cons a (List.Perm.cons b (List.Perm.swap c d []))).trans h
    have s := (List.Perm.cons a (List.Perm.swap b d [c])).trans u
    exact (m.swap34 r t a b c d).trans ((m.swap23 r t a b d c).trans
      ((m.swap12 r t a d b c).trans
        (triPerm m r t _ _ _ _ _ _ _ ((List.Perm.swap a d [b,c]).trans s).cons_inv)))

theorem Model.jval_pair (n : Model) (s : V) (u : K) (f : m.Dir r → n.Dir s)
    (hp : Projective (m.rays r t) (fun x y => n.rays s u (f x) (f y)))
    (a b c d : m.Dir r) :
    m.jval r t a.val b.val c.val d.val =
    n.jval s u (f a).val (f b).val (f c).val (f d).val := by
  obtain ⟨k,hk,hx,hy⟩ := hp.sameXY b a c d
  simp only [xCoord,yCoord,Model.rays] at hx hy
  unfold Model.jval
  rw [hx,hy]
  exact jratio_scale _ _ _ hk

theorem Model.jden (ht : m.admissible t) (a b c d : m.Dir r)
    (h : [a,b,c,d].Nodup) :
    let n := m.br r t d.val a.val * m.br r t c.val b.val
    let v := m.br r t d.val b.val * m.br r t c.val a.val
    (n*v*(n-v))^2 ≠ 0 := by
  have f (x y : m.Dir r) (he : x ≠ y) : m.br r t x.val y.val ≠ 0 :=
    Model.pivot_ne ht.2 r _ _ x.isLt y.isLt (fun h => he (Fin.ext h))
  simp at h
  dsimp only
  rw [m.cross]
  have ha := f d a (by grind)
  have hb := f c b (by grind)
  have hc := f d b (by grind)
  have hd := f c a (by grind)
  have he := f d c (by grind)
  have hf := f a b (by grind)
  grind

end Circles.Space.Retained
end

-- CirclesJAgree
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

def IdBounds : Prop :=
  ∀ {m : Model} {r : V} {a b c d i : Nat},
    (a,b,c,d,i) ∈ m.ids r → a < b ∧ b < c ∧ c < d ∧ d < (m.blocks r).length

def IdSound (K : Type) [Lean.Grind.Field K] : Prop :=
  ∀ {m n : Model} {r s : V} {t u : K} {a b c d e f g h i j : Nat},
    m.admissible t → n.admissible u →
    (a,b,c,d,i) ∈ m.ids r → (e,f,g,h,j) ∈ n.ids s →
    m.jval r t a b c d = n.jval s u e f g h → P5.tagGroup i = P5.tagGroup j

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

theorem Twins.Pairing.agree_of_ids (H : T.Pairing) (hc : Reduction.Compatible H)
    (hb : IdBounds) (hs : IdSound K) :
    JAgree (T.left.m,T.left.root) (T.right.m,T.right.root) H.sigma := by
  rintro ⟨a,b,c,d,q⟩ hq ⟨e,f,g,h,p⟩ hp perm
  change (a,b,c,d,q) ∈ T.left.m.ids T.left.root at hq
  change (e,f,g,h,p) ∈ T.right.m.ids T.right.root at hp
  obtain ⟨ha,hb',hc',hd⟩ := hb hq
  let A : T.left.Slot := ⟨a,by omega⟩
  let B : T.left.Slot := ⟨b,by omega⟩
  let C : T.left.Slot := ⟨c,by omega⟩
  let D : T.left.Slot := ⟨d,hd⟩
  change List.Perm [H.sigma[A.val]?.getD 0,H.sigma[B.val]?.getD 0,
    H.sigma[C.val]?.getD 0,H.sigma[D.val]?.getD 0] [e,f,g,h] at perm
  rw [H.sigma_at,H.sigma_at,H.sigma_at,H.sigma_at] at perm
  have eq := T.left.m.jval_pair T.left.root T.left.param T.right.m T.right.root
    T.right.param H.perm hc.projective A B C D
  exact hs T.left.allowed T.right.allowed hq hp
    (eq.trans (T.right.m.jval_perm T.right.root T.right.param perm))

end Circles.Space.Retained
end

-- searchJProof
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained.Discrete
open Lean.Grind Classify.Twelve

abbrev Tag := Model × V
abbrev Pair := Tag × Tag × List Nat

def bits (a b c d : Nat) := ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d) : Nat)

def indexed (R : List JRow) : List (Nat × JRow) :=
  R.map fun p => (bits p.1 p.2.1 p.2.2.1 p.2.2.2.1,p)

/- The four-bit value is a lookup hint. Before rejecting a permutation the
    checker checks the actual four-image list, so correctness is independent
    of any injectivity or completeness property of the hints. -/
def keepRow (R : List (Nat × JRow)) (s : List Nat) (q : JRow) : Bool :=
  let a := s[q.1]?.getD 0
  let b := s[q.2.1]?.getD 0
  let c := s[q.2.2.1]?.getD 0
  let d := s[q.2.2.2.1]?.getD 0
  let k := bits a b c d
  R.all fun t =>
    t.1 != k || P5.tagGroup q.2.2.2.2 == P5.tagGroup t.2.2.2.2.2 ||
      !(decide (List.Perm [a,b,c,d] [t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1]))

def pairs (a b : Tag) : List Pair :=
  if a.1.key a.2 ≤ b.1.key b.2 then
    let R := indexed (b.1.ids b.2)
    let L := a.1.ids a.2
    let O := orders (a.1.sizes a.2) (b.1.sizes b.2)
    (O.filter fun s => L.all (keepRow R s)).map fun s => (a,b,s)
  else []

def allPairs : List Pair :=
  (marks false).flatMap fun a => (marks false).flatMap fun b => pairs a b

theorem checked {a b : Tag} {s : List Nat} (h : JAgree a b s) (q : JRow)
    (hq : q ∈ a.1.ids a.2) :
    keepRow (indexed (b.1.ids b.2)) s q = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  have ha := h q hq p hp
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq]
  by_cases he : P5.tagGroup q.2.2.2.2 = P5.tagGroup p.2.2.2.2
  · exact Or.inl (Or.inr he)
  · exact Or.inr (fun g => he (ha g))

theorem membership {a b : Tag} {s : List Nat}
    (ha : a ∈ marks false) (hb : b ∈ marks false)
    (ho : a.1.key a.2 ≤ b.1.key b.2)
    (hs : s ∈ orders (a.1.sizes a.2) (b.1.sizes b.2)) (hj : JAgree a b s) :
    (a,b,s) ∈ allPairs := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  rw [pairs,if_pos ho]
  exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,List.all_eq_true.mpr (checked hj)⟩,rfl⟩

end Circles.Space.Retained.Discrete
end

-- compatJDecidable
section
/- Kernel-only module generated by compat_extract.py. -/
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

namespace Discrete

deriving instance DecidableEq for Model

end Discrete
end Circles.Space.Retained
end

-- rank
section
namespace Circles.Space.Retained.Signature
open Classify.Twelve

def ranksA : List Nat := [10]
def modelsA : List Model := [.c18_5241]
def slotsA := modelsA.flatMap fun m => m.roots.map fun r => (m,r)
theorem chooseA (m : Model) : m.rank ∈ ranksA → m ∈ modelsA ∧ m.free = false := by
  cases m <;> decide +kernel
theorem memA {m : Model} {r : V} (h : m.rank ∈ ranksA) (hr : r ∈ m.roots) :
    (m,r) ∈ slotsA :=
  List.mem_flatMap.mpr ⟨m,(chooseA _ h).1,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

def ranksB : List Nat := [10,11]
def modelsB : List Model := [.c18_5241,.c18_5243]
def slotsB := modelsB.flatMap fun m => m.roots.map fun r => (m,r)
theorem chooseB (m : Model) : m.rank ∈ ranksB → m ∈ modelsB ∧ m.free = false := by
  cases m <;> decide +kernel
theorem memB {m : Model} {r : V} (h : m.rank ∈ ranksB) (hr : r ∈ m.roots) :
    (m,r) ∈ slotsB :=
  List.mem_flatMap.mpr ⟨m,(chooseB _ h).1,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

end Circles.Space.Retained.Signature
end

-- compatShape
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained.Signature
open Classify.Twelve

abbrev Mark := Model × V
def coords (q : JRow) := [q.1,q.2.1,q.2.2.1,q.2.2.2.1]
def value (q : JRow) := P5.tagGroup q.2.2.2.2
def rows (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (a < ·)).flatMap fun b =>
      ((List.range n).filter (b < ·)).flatMap fun c =>
        ((List.range n).filter (c < ·)).map fun d => [a,b,c,d]

def covers (m : Mark) := (m.1.ids m.2).map coords = rows (m.1.blocks m.2).length
def covered (m : Mark) : Bool := decide ((m.1.ids m.2).map coords =
    rows (m.1.blocks m.2).length ∧ (m.1.blocks m.2).length ≤ 9)

theorem row_full (a b c d n : Nat) (ha : a < b) (hb : b < c) (hc : c < d) (hd : d < n) :
    [a,b,c,d] ∈ rows n := by
  unfold rows
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simpa⟩,List.mem_flatMap.mpr ?_⟩
  refine ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simpa⟩,List.mem_map.mpr ?_⟩
  exact ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr hd, by simpa⟩,rfl⟩

def norm (x : List Nat) := x.mergeSort (fun a b => decide (a ≤ b))

theorem norm_perm (x : List Nat) : (norm x).Perm x := List.mergeSort_perm x _

theorem norm_order (x : List Nat) : (norm x).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) x
  simpa [norm] using h

theorem norm_gives {s : List Nat} {n : Nat} (h : s.length = 4)
    (hn : s.Nodup) (hi : ∀ k ∈ s, k < n) : norm s ∈ rows n := by
  have hlen := (norm_perm s).length_eq.trans h
  have hd := (norm_perm s).symm.nodup hn
  have ho := norm_order s
  have bound : ∀ k ∈ norm s, k < n := fun k hk => hi k ((norm_perm s).mem_iff.mp hk)
  generalize norm s = q at hlen hd ho bound ⊢
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, q = [a,b,c,d] := by
    cases q with
    | nil => simp at hlen
    | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons b l =>
        cases l with
        | nil => simp at hlen
        | cons c l =>
          cases l with
          | nil => simp at hlen
          | cons d l =>
            have el : l = [] := by simpa using hlen
            exact ⟨a,b,c,d,by rw [el]⟩
  have he := bound d (by simp)
  simp at hd ho
  apply row_full <;> omega

def paired (q : JRow) := (coords q,value q)
def moved (f : Nat → Nat) (q : JRow) := (norm ((coords q).map f),value q)

theorem coord_length (q : JRow) : (coords q).length = 4 := rfl


theorem cover_nodup (n : Nat) : (rows n).Nodup := by
  have hf (a : Nat) : ((List.range n).filter (a < ·)).Nodup :=
    List.Nodup.sublist (List.filter_sublist) List.nodup_range
  unfold rows
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => List.pairwise_flatMap.mpr ?_,?_⟩
  · refine ⟨fun b _ => List.pairwise_flatMap.mpr ?_,?_⟩
    · refine ⟨fun c _ => List.pairwise_map.mpr ?_,?_⟩
      · exact List.Pairwise.imp (fun h e => h (by simpa using e)) (hf c)
      · apply List.Pairwise.imp _ (hf b)
        simp only [List.mem_map,Ne]
        grind
    · apply List.Pairwise.imp _ (hf a)
      simp only [List.mem_flatMap,List.mem_map,Ne]
      grind
  · apply List.Pairwise.imp _ List.nodup_range
    simp only [List.mem_flatMap,List.mem_map,Ne]
    grind


def per (m : Model) := (m.roots.map fun r => (m,r)).all covered
theorem ok10 : per .c18_5241 = true := by decide +kernel
theorem ok11 : per .c18_5243 = true := by decide +kernel

theorem coverA {x : Mark} (hx : x ∈ slotsA) : covers x := by
  obtain ⟨m,hm,hmx⟩ := List.mem_flatMap.mp hx
  have h : per m = true := by
    simp only [modelsA,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl
    · exact ok10
  exact (of_decide_eq_true (List.all_eq_true.mp h x hmx)).1

theorem coverB {x : Mark} (hx : x ∈ slotsB) : covers x := by
  obtain ⟨m,hm,hmx⟩ := List.mem_flatMap.mp hx
  have h : per m = true := by
    simp only [modelsB,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact ok10
    · exact ok11
  exact (of_decide_eq_true (List.all_eq_true.mp h x hmx)).1
end Circles.Space.Retained.Signature
end

-- compatSignature
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained.Signature
open Classify.Twelve

variable {n : Nat} {L R : List JRow} {f : Nat → Nat}

theorem good {q : JRow} (hl : L.map coords = rows n) (hq : q ∈ L) :
    (coords q).Pairwise (· < ·) ∧ ∀ i ∈ coords q, i < n := by
  have hm := List.mem_map_of_mem (f:=coords) hq
  rw [hl] at hm
  simp only [rows,List.mem_flatMap,List.mem_range,List.mem_filter,decide_eq_true_eq,
    List.mem_map] at hm
  obtain ⟨a,ha,b,⟨hb,hab⟩,c,⟨hc,hbc⟩,d,⟨hd,hcd⟩,he⟩ := hm
  rw [← he]
  simp
  omega

def Valid (n : Nat) (f : Nat → Nat) := ∀ i, i < n → f i < n
def Inject (n : Nat) (f : Nat → Nat) := ∀ i, i < n → ∀ j, j < n → f i = f j → i=j

theorem mem_norm (hl : L.map coords = rows n) (hi : Inject n f)
    {q : JRow} (hq : q ∈ L) {i : Nat} (h : i < n) :
    f i ∈ norm ((coords q).map f) ↔ i ∈ coords q := by
  rw [(norm_perm _).mem_iff]
  refine ⟨fun hmem => ?_,fun hm => List.mem_map_of_mem hm⟩
  obtain ⟨j,hj,hji⟩ := List.mem_map.mp hmem
  exact hi _ (good hl hq |>.2 _ hj) i h hji ▸ hj

theorem moved_nodup (hl : L.map coords = rows n) (hi : Inject n f) :
    (L.map (moved f)).Nodup := by
  have hd : (L.map coords).Nodup := hl.symm ▸ cover_nodup n
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp hd)
  intro a b ha hb hab he
  have h : norm ((coords a).map f) = norm ((coords b).map f) := congrArg Prod.fst he
  obtain ⟨hoa,hba⟩ := good hl ha
  obtain ⟨hob,hbb⟩ := good hl hb
  apply hab
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ u v => by omega) hoa hob
  apply (List.perm_ext_iff_of_nodup (hoa.imp (fun h => Nat.ne_of_lt h))
    (hob.imp (fun h => Nat.ne_of_lt h))).mpr
  intro i
  by_cases hit : i < n
  · rw [← mem_norm hl hi ha hit,← mem_norm hl hi hb hit,h]
  · exact ⟨fun he => (hit (hba i he)).elim,fun he => (hit (hbb i he)).elim⟩

theorem perm_of_sub {α : Type} {A B : List α} (ha : A.Nodup) (hb : B.Nodup)
    (h : A ⊆ B) (hlen : A.length = B.length) : A.Perm B := by
  apply (List.perm_ext_iff_of_nodup ha hb).mpr
  intro x
  refine ⟨fun hx => h hx,fun hx => ?_⟩
  by_cases hx' : x ∈ A
  · exact hx'
  · have z := (List.nodup_cons.mpr ⟨hx',ha⟩).length_le_of_subset
      (show x::A ⊆ B from fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx) (fun h' => h h'))
    simp only [List.length_cons] at z
    omega

theorem perm (hl : L.map coords = rows n) (hr : R.map coords = rows n)
    (hi : Inject n f) (hv : Valid n f)
    (hj : ∀ q ∈ L, ∀ p ∈ R, ((coords q).map f).Perm (coords p) → value q = value p) :
    (L.map (moved f)).Perm (R.map paired) := by
  apply perm_of_sub (moved_nodup hl hi)
  · have hd : (R.map coords).Nodup := hr.symm ▸ cover_nodup n
    exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun h e => h (congrArg Prod.fst e)) (List.pairwise_map.mp hd))
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ho,hb⟩ := good hl hq
    have hd : ((coords q).map f).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun ha hb' h e =>
        (Nat.ne_of_lt h) (hi _ (hb _ ha) _ (hb _ hb') e)) ho
    have hm := norm_gives (n:=n) (by simp [coord_length]) hd (by
      intro j hj'
      obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hj'
      exact hv i (hb i hi'))
    rw [← hr] at hm
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
    have hs : ((coords q).map f).Perm (coords p) := by rw [he]; exact (norm_perm _).symm
    exact List.mem_map.mpr ⟨p,hp,Prod.ext he (hj q hq p hp hs).symm⟩
  · simpa using congrArg List.length (hl.trans hr.symm)

def localKey (L : List JRow) (i : Nat) := (L.map (fun q => if i ∈ coords q then value q ^ 2 else 0)).sum
def total (L : List JRow) := (L.map (fun q => value q ^ 2)).sum

theorem local_eq (hl : L.map coords = rows n) (hi : Inject n f)
    (hp : (L.map (moved f)).Perm (R.map paired)) {i : Nat} (h : i < n) :
    localKey L i = localKey R (f i) := by
  have hc := (hp.map (fun z => if f i ∈ z.1 then z.2 ^ 2 else 0)).sum_nat
  rw [List.map_map,List.map_map] at hc
  refine Eq.trans ?_ hc
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp_apply,moved,mem_norm hl hi hq h]

theorem total_eq (hp : (L.map (moved f)).Perm (R.map paired)) :
    total L = total R := by
  have hc := (hp.map (fun z => z.2 ^ 2)).sum_nat
  rw [List.map_map,List.map_map] at hc
  exact hc

end Circles.Space.Retained.Signature
end

-- compatRouting
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained.Signature
open Lean.Grind Classify.Twelve

abbrev Entry := Mark × Nat × List Nat
def paint (m : Mark) := (List.range (m.1.blocks m.2).length).map fun i =>
  ((m.1.sizes m.2)[i]?).getD 0 + 10*localKey (m.1.ids m.2) i
def repr (m : Mark) : Entry := (m,total (m.1.ids m.2),paint m)
def allow (a b : Entry) : Bool := a.2.1 == b.2.1 && decide (a.1.1.key a.1.2 ≤ b.1.1.key b.1.2)
def search (U W : List Entry) : List (Entry × Entry) :=
  U.flatMap fun a => (W.filter (allow a)).map fun b => (a,b)
def expand (z : Entry × Entry) : List Discrete.Pair :=
  let a := z.1.1
  let b := z.2.1
  let R := Discrete.indexed (b.1.ids b.2)
  let L := a.1.ids a.2
  ((orders z.1.2.2 z.2.2.2).filter fun s => L.all (Discrete.keepRow R s)).map fun s => (a,b,s)

theorem search_mem {a b : Mark} {s : List Nat} (ha : a ∈ slotsA) (hb : b ∈ slotsB)
    (ho : a.1.key a.2 ≤ b.1.key b.2)
    (ht : total (a.1.ids a.2) = total (b.1.ids b.2))
    (hp : s ∈ orders (paint a) (paint b)) (hj : JAgree a b s) :
    (a,b,s) ∈ (search (slotsA.map repr) (slotsB.map repr)).flatMap expand := by
  have hm : allow (repr a) (repr b) = true := Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr ht,decide_eq_true ho⟩
  apply List.mem_flatMap.mpr
  refine ⟨(repr a,repr b),List.mem_flatMap.mpr ⟨repr a,List.mem_map_of_mem ha,?_⟩,?_⟩
  · exact List.mem_map.mpr ⟨repr b,List.mem_filter.mpr ⟨List.mem_map_of_mem hb,hm⟩,rfl⟩
  · exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hp,List.all_eq_true.mpr
      (Discrete.checked hj)⟩,rfl⟩

theorem length_eq {A B : List Nat} {s : List Nat} (h : s ∈ orders A B) :
    A.length=B.length := by
  by_cases he : A.length=B.length
  · exact he
  · simp [orders,he] at h

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

theorem search_result (H : T.Pairing)
    (hc : Reduction.Compatible H) (ho : T.ordered)
    (ha : T.left.m.rank ∈ ranksA) (hb : T.right.m.rank ∈ ranksB)
    (bound : IdBounds) (sound : IdSound K) :
    ((T.left.m,T.left.root),(T.right.m,T.right.root),H.sigma) ∈
      (search (slotsA.map repr) (slotsB.map repr)).flatMap expand := by
  have hj := H.agree_of_ids hc bound sound
  have left := memA ha T.left.mem
  have right := memB hb T.right.mem
  have hl : (T.left.m.ids T.left.root).map coords = rows (T.left.m.blocks T.left.root).length :=
    coverA left
  have hr : (T.right.m.ids T.right.root).map coords = rows (T.right.m.blocks T.right.root).length :=
    coverB right
  have he : (T.left.m.blocks T.left.root).length = (T.right.m.blocks T.right.root).length := by
    simpa [Model.sizes] using length_eq H.order_mem
  rw [← he] at hr
  let f := fun a : Nat => H.sigma[a]?.getD 0
  have hf (s : T.left.Slot) : f s.val = (H.perm s).val := by simp [f,H.sigma_at]
  have hi : Inject (T.left.m.blocks T.left.root).length f := by
    intro a ha b hb eq
    exact congrArg Fin.val (H.inj (Fin.ext ((hf ⟨a,ha⟩).symm.trans (eq.trans (hf ⟨b,hb⟩)))))
  have hv : Valid (T.left.m.blocks T.left.root).length f := by
    intro a ha
    have e := hf ⟨a,ha⟩
    change f a = _ at e
    rw [he,e]
    exact (H.perm ⟨a,ha⟩).isLt
  have hp := perm hl hr hi hv hj
  refine search_mem left right ho (total_eq hp) ?_ hj
  apply Retained.order_mem _ _ (by simp [paint]) (by simp [paint]) H.perm H.inj H.onto
  intro s
  have eq := local_eq hl hi hp s.isLt
  rw [hf] at eq
  simp only [paint,List.getElem?_map,List.getElem?_eq_getElem (by simpa using s.isLt :
      s.val < (List.range (T.left.m.blocks T.left.root).length).length),
    List.getElem?_eq_getElem (by simpa using (H.perm s).isLt :
      (H.perm s).val < (List.range (T.right.m.blocks T.right.root).length).length),
    List.getElem_range,Option.map_some,eq,Model.sizes,
    List.getElem?_eq_getElem s.isLt,List.getElem?_eq_getElem (H.perm s).isLt]
  exact congrArg (fun n => some (n + 10 * localKey (T.right.m.ids T.right.root) (H.perm s).val)) (H.length s)

end Circles.Space.Retained.Signature
end

-- compatRouteData
section
/- SPDX-License-Identifier: MIT
   Generated by compat_route.py. -/
namespace Circles.Space.Retained.Signature
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def slide {α β : Type} (F : α → List β) (A : List α) (B : List β) (i n j m : Nat) : Prop :=
  ((A.drop i).take n).flatMap F = (B.drop j).take m

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
instance {α β : Type} [DecidableEq β] (F : α → List β)
    (A : List α) (B : List β) (i n j m : Nat) : Decidable (slide F A B i n j m) := by
  unfold slide
  infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem cat {α β : Type} {F : α → List β} {A : List α} {B : List β}
    {i n j m k l : Nat} (h : slide F A B i n j m)
    (h' : slide F A B (i+n) k (j+m) l) : slide F A B i (n+k) j (m+l) := by
  unfold slide at *
  rw [List.take_add,List.take_add,List.drop_drop,List.drop_drop,List.flatMap_append,h,h']

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem last_slide {α β : Type} {F : α → List β} {A : List α} {B : List β}
    {n m : Nat} (h : slide F A B 0 n 0 m) (ha : A.length ≤ n) (hb : B.length ≤ m) :
    A.flatMap F = B := by
  unfold slide at h
  rw [List.drop_zero,List.drop_zero,List.take_of_length_le ha,List.take_of_length_le hb] at h
  exact h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def sing (m : Mark) := [repr m]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem sing_map (l : List Mark) : l.flatMap sing = l.map repr := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih,sing]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e0 : Entry := ((.c18_5241,0),455,[2721,3172,2882,3502,3372,2562])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e1 : Entry := ((.c18_5241,1),1402,[8071,8401,9471,7132,7292,8272,7452])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e2 : Entry := ((.c18_5241,2),455,[3501,3372,2882,3172,2562,2722])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e3 : Entry := ((.c18_5241,3),455,[2561,2722,3372,3502,3172,2882])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e4 : Entry := ((.c18_5241,4),455,[3371,3172,2722,2882,2562,3502])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e5 : Entry := ((.c18_5241,5),455,[3501,2562,2882,3372,3172,2722])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e6 : Entry := ((.c18_5241,6),467,[3621,3492,3012,2682,3202,2682])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e7 : Entry := ((.c18_5241,7),455,[3501,2882,2722,3372,3172,2562])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e8 : Entry := ((.c18_5241,8),1159,[7941,6881,7041,5932,6592,5642,6342])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e9 : Entry := ((.c18_5241,9),1253,[7621,7041,7981,7482,6302,6542,7162])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e10 : Entry := ((.c18_5241,10),1142,[6511,6831,6871,6702,6752,6092,5932])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e11 : Entry := ((.c18_5241,11),2664,[14481,12291,12171,14961,13531,13402,13272,12462])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e12 : Entry := ((.c18_5243,0),559,[4021,3542,4022,3622,3542,3622])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e13 : Entry := ((.c18_5243,1),1131,[6761,7481,5401,7482,6682,5562,5882])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e14 : Entry := ((.c18_5243,2),535,[3621,3622,3782,3302,3302,3782])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e15 : Entry := ((.c18_5243,3),495,[2981,3222,2982,3702,3222,3702])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e16 : Entry := ((.c18_5243,4),503,[3781,3462,2822,3782,3462,2822])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e17 : Entry := ((.c18_5243,5),495,[3701,3222,2982,3702,2982,3222])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e18 : Entry := ((.c18_5243,6),255,[2501,1302,2502,1302,1302,1302])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e19 : Entry := ((.c18_5243,7),455,[2821,3462,2822,2822,3462,2822])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e20 : Entry := ((.c18_5243,8),1147,[6841,6681,7081,5882,6682,6842,5882])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e21 : Entry := ((.c18_5243,9),1147,[7081,5881,6841,6682,6682,6842,5882])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e22 : Entry := ((.c18_5243,10),1379,[8681,7561,8681,7162,8682,6842,7562])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def e23 : Entry := ((.c18_5243,11),2230,[8911,8911,12751,10991,12751,10992,12752,11152])
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def tableA : List Entry := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def tableB : List Entry := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def shortlist : List (Entry × Entry) := [(e0,e0),(e0,e2),(e0,e3),(e0,e4),(e0,e5),(e0,e7),(e0,e19),(e1,e1),(e2,e2),(e2,e3),(e2,e4),(e2,e5),(e2,e7),(e2,e19),(e3,e3),(e3,e4),(e3,e5),(e3,e7),(e3,e19),(e4,e4),(e4,e5),(e4,e7),(e4,e19),(e5,e5),(e5,e7),(e5,e19),(e6,e6),(e7,e7),(e7,e19),(e8,e8),(e9,e9),(e10,e10),(e11,e11)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def select (a : Entry) := (tableB.filter (allow a)).map fun b => (a,b)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem batchA_0 : slide sing slotsA tableA 0 3 0 3 := by decide +kernel
  private theorem batchA_3 : slide sing slotsA tableA 3 3 3 3 := by decide +kernel
  private theorem batchA_6 : slide sing slotsA tableA 6 3 6 3 := by decide +kernel
  private theorem batchA_9 : slide sing slotsA tableA 9 3 9 3 := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem stageA : slotsA.flatMap sing = tableA := by
  have h : slide sing slotsA tableA 0 12 0 12 :=
    (cat (i:=0) (n:=6) (j:=0) (m:=6) (k:=6) (l:=6) (cat (i:=0) (n:=3) (j:=0) (m:=3) (k:=3) (l:=3) batchA_0 batchA_3) (cat (i:=6) (n:=3) (j:=6) (m:=3) (k:=3) (l:=3) batchA_6 batchA_9))
  exact last_slide h (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem batchB_0 : slide sing slotsB tableB 0 3 0 3 := by decide +kernel
  private theorem batchB_3 : slide sing slotsB tableB 3 3 3 3 := by decide +kernel
  private theorem batchB_6 : slide sing slotsB tableB 6 3 6 3 := by decide +kernel
  private theorem batchB_9 : slide sing slotsB tableB 9 3 9 3 := by decide +kernel
  private theorem batchB_12 : slide sing slotsB tableB 12 3 12 3 := by decide +kernel
  private theorem batchB_15 : slide sing slotsB tableB 15 3 15 3 := by decide +kernel
  private theorem batchB_18 : slide sing slotsB tableB 18 3 18 3 := by decide +kernel
  private theorem batchB_21 : slide sing slotsB tableB 21 3 21 3 := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem stageB : slotsB.flatMap sing = tableB := by
  have h : slide sing slotsB tableB 0 24 0 24 :=
    (cat (i:=0) (n:=12) (j:=0) (m:=12) (k:=12) (l:=12) (cat (i:=0) (n:=6) (j:=0) (m:=6) (k:=6) (l:=6) (cat (i:=0) (n:=3) (j:=0) (m:=3) (k:=3) (l:=3) batchB_0 batchB_3) (cat (i:=6) (n:=3) (j:=6) (m:=3) (k:=3) (l:=3) batchB_6 batchB_9)) (cat (i:=12) (n:=6) (j:=12) (m:=6) (k:=6) (l:=6) (cat (i:=12) (n:=3) (j:=12) (m:=3) (k:=3) (l:=3) batchB_12 batchB_15) (cat (i:=18) (n:=3) (j:=18) (m:=3) (k:=3) (l:=3) batchB_18 batchB_21)))
  exact last_slide h (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem batch1_0 : slide select tableA shortlist 0 6 0 26 := by decide +kernel
  private theorem batch1_6 : slide select tableA shortlist 6 6 26 7 := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem stage1 : search tableA tableB = shortlist := by
  have h : slide select tableA shortlist 0 12 0 33 :=
    (cat (i:=0) (n:=6) (j:=0) (m:=26) (k:=6) (l:=7) batch1_0 batch1_6)
  exact last_slide h (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem batch2_0 : slide expand shortlist candidates 0 1 0 1 := by decide +kernel
  private theorem batch2_1 : slide expand shortlist candidates 1 1 1 0 := by decide +kernel
  private theorem batch2_2 : slide expand shortlist candidates 2 1 1 0 := by decide +kernel
  private theorem batch2_3 : slide expand shortlist candidates 3 1 1 0 := by decide +kernel
  private theorem batch2_4 : slide expand shortlist candidates 4 1 1 0 := by decide +kernel
  private theorem batch2_5 : slide expand shortlist candidates 5 1 1 0 := by decide +kernel
  private theorem batch2_6 : slide expand shortlist candidates 6 1 1 0 := by decide +kernel
  private theorem batch2_7 : slide expand shortlist candidates 7 1 1 1 := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem batch2_8 : slide expand shortlist candidates 8 1 2 1 := by decide +kernel
  private theorem batch2_9 : slide expand shortlist candidates 9 1 3 0 := by decide +kernel
  private theorem batch2_10 : slide expand shortlist candidates 10 1 3 0 := by decide +kernel
  private theorem batch2_11 : slide expand shortlist candidates 11 1 3 1 := by decide +kernel
  private theorem batch2_12 : slide expand shortlist candidates 12 1 4 1 := by decide +kernel
  private theorem batch2_13 : slide expand shortlist candidates 13 1 5 0 := by decide +kernel
  private theorem batch2_14 : slide expand shortlist candidates 14 1 5 1 := by decide +kernel
  private theorem batch2_15 : slide expand shortlist candidates 15 1 6 0 := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem batch2_16 : slide expand shortlist candidates 16 1 6 0 := by decide +kernel
  private theorem batch2_17 : slide expand shortlist candidates 17 1 6 0 := by decide +kernel
  private theorem batch2_18 : slide expand shortlist candidates 18 1 6 0 := by decide +kernel
  private theorem batch2_19 : slide expand shortlist candidates 19 1 6 1 := by decide +kernel
  private theorem batch2_20 : slide expand shortlist candidates 20 1 7 0 := by decide +kernel
  private theorem batch2_21 : slide expand shortlist candidates 21 1 7 0 := by decide +kernel
  private theorem batch2_22 : slide expand shortlist candidates 22 1 7 0 := by decide +kernel
  private theorem batch2_23 : slide expand shortlist candidates 23 1 7 1 := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem batch2_24 : slide expand shortlist candidates 24 1 8 1 := by decide +kernel
  private theorem batch2_25 : slide expand shortlist candidates 25 1 9 0 := by decide +kernel
  private theorem batch2_26 : slide expand shortlist candidates 26 1 9 1 := by decide +kernel
  private theorem batch2_27 : slide expand shortlist candidates 27 1 10 1 := by decide +kernel
  private theorem batch2_28 : slide expand shortlist candidates 28 1 11 0 := by decide +kernel
  private theorem batch2_29 : slide expand shortlist candidates 29 1 11 1 := by decide +kernel
  private theorem batch2_30 : slide expand shortlist candidates 30 1 12 1 := by decide +kernel
  private theorem batch2_31 : slide expand shortlist candidates 31 1 13 1 := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem batch2_32 : slide expand shortlist candidates 32 1 14 1 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem stage2 : shortlist.flatMap expand = candidates := by
  have h : slide expand shortlist candidates 0 33 0 15 :=
    (cat (i:=0) (n:=16) (j:=0) (m:=6) (k:=17) (l:=9) (cat (i:=0) (n:=8) (j:=0) (m:=2) (k:=8) (l:=4) (cat (i:=0) (n:=4) (j:=0) (m:=1) (k:=4) (l:=1) (cat (i:=0) (n:=2) (j:=0) (m:=1) (k:=2) (l:=0) (cat (i:=0) (n:=1) (j:=0) (m:=1) (k:=1) (l:=0) batch2_0 batch2_1) (cat (i:=2) (n:=1) (j:=1) (m:=0) (k:=1) (l:=0) batch2_2 batch2_3)) (cat (i:=4) (n:=2) (j:=1) (m:=0) (k:=2) (l:=1) (cat (i:=4) (n:=1) (j:=1) (m:=0) (k:=1) (l:=0) batch2_4 batch2_5) (cat (i:=6) (n:=1) (j:=1) (m:=0) (k:=1) (l:=1) batch2_6 batch2_7))) (cat (i:=8) (n:=4) (j:=2) (m:=2) (k:=4) (l:=2) (cat (i:=8) (n:=2) (j:=2) (m:=1) (k:=2) (l:=1) (cat (i:=8) (n:=1) (j:=2) (m:=1) (k:=1) (l:=0) batch2_8 batch2_9) (cat (i:=10) (n:=1) (j:=3) (m:=0) (k:=1) (l:=1) batch2_10 batch2_11)) (cat (i:=12) (n:=2) (j:=4) (m:=1) (k:=2) (l:=1) (cat (i:=12) (n:=1) (j:=4) (m:=1) (k:=1) (l:=0) batch2_12 batch2_13) (cat (i:=14) (n:=1) (j:=5) (m:=1) (k:=1) (l:=0) batch2_14 batch2_15)))) (cat (i:=16) (n:=8) (j:=6) (m:=2) (k:=9) (l:=7) (cat (i:=16) (n:=4) (j:=6) (m:=1) (k:=4) (l:=1) (cat (i:=16) (n:=2) (j:=6) (m:=0) (k:=2) (l:=1) (cat (i:=16) (n:=1) (j:=6) (m:=0) (k:=1) (l:=0) batch2_16 batch2_17) (cat (i:=18) (n:=1) (j:=6) (m:=0) (k:=1) (l:=1) batch2_18 batch2_19)) (cat (i:=20) (n:=2) (j:=7) (m:=0) (k:=2) (l:=1) (cat (i:=20) (n:=1) (j:=7) (m:=0) (k:=1) (l:=0) batch2_20 batch2_21) (cat (i:=22) (n:=1) (j:=7) (m:=0) (k:=1) (l:=1) batch2_22 batch2_23))) (cat (i:=24) (n:=4) (j:=8) (m:=3) (k:=5) (l:=4) (cat (i:=24) (n:=2) (j:=8) (m:=1) (k:=2) (l:=2) (cat (i:=24) (n:=1) (j:=8) (m:=1) (k:=1) (l:=0) batch2_24 batch2_25) (cat (i:=26) (n:=1) (j:=9) (m:=1) (k:=1) (l:=1) batch2_26 batch2_27)) (cat (i:=28) (n:=2) (j:=11) (m:=1) (k:=3) (l:=3) (cat (i:=28) (n:=1) (j:=11) (m:=0) (k:=1) (l:=1) batch2_28 batch2_29) (cat (i:=30) (n:=1) (j:=12) (m:=1) (k:=2) (l:=2) batch2_30 (cat (i:=31) (n:=1) (j:=13) (m:=1) (k:=1) (l:=1) batch2_31 batch2_32))))))
  exact last_slide h (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem result : (search (slotsA.map repr) (slotsB.map repr)).flatMap expand = candidates := by
  rw [← sing_map slotsA,← sing_map slotsB,stageA,stageB,stage1,stage2]
end Circles.Space.Retained.Signature
end

-- compatRing
section
/- SPDX-License-Identifier: MIT
   Arithmetic on polynomials of degree at most four.
   Multiplication uses the relation T^5 = c(T). -/
namespace Circles.P5
open Lean.Grind
set_option synthInstance.maxSize 4096 in
local instance ddCast_compatRing {A : Type} [Lean.Grind.Ring A] : IntCast A := Lean.Grind.Ring.intCast

abbrev Z := Int × Int × Int × Int × Int

def zero : Z := (0,0,0,0,0)
def one : Z := (1,0,0,0,0)
def x : Z := (0,1,0,0,0)
def add (p q : Z) : Z :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1,
   p.2.2.2.1 + q.2.2.2.1, p.2.2.2.2 + q.2.2.2.2)
def sub (p q : Z) : Z :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2.1 - q.2.2.1,
   p.2.2.2.1 - q.2.2.2.1, p.2.2.2.2 - q.2.2.2.2)
def scale (a : Int) (q : Z) : Z :=
  (a*q.1, a*q.2.1, a*q.2.2.1, a*q.2.2.2.1, a*q.2.2.2.2)
def shift (c p : Z) : Z :=
  add (scale p.2.2.2.2 c) (0,p.1,p.2.1,p.2.2.1,p.2.2.2.1)
def mul (c p q : Z) : Z :=
  add (scale p.1 q) (shift c (
  add (scale p.2.1 q) (shift c (
  add (scale p.2.2.1 q) (shift c (
  add (scale p.2.2.2.1 q) (shift c (scale p.2.2.2.2 q))))))))

def pow (c p : Z) : Nat → Z
  | 0 => one
  | n+1 => mul c (pow c p n) p

variable {K : Type} [Lean.Grind.Field K]

def eval (t : K) (p : Z) : K :=
  (Int.cast p.1 : K) + t * ((Int.cast p.2.1 : K) + t * ((Int.cast p.2.2.1 : K) +
    t * ((Int.cast p.2.2.2.1 : K) + t * (Int.cast p.2.2.2.2 : K))))

def Valid (c : Z) (t : K) : Prop := t^5 = eval t c

theorem eval_zero (t : K) : eval t zero = 0 := by
  simp only [eval,zero]; grind
theorem eval_one (t : K) : eval t one = 1 := by
  simp only [eval,one]; grind
theorem eval_x (t : K) : eval t x = t := by
  simp only [eval,x]; grind
theorem eval_add (t : K) (p q : Z) : eval t (add p q) = eval t p + eval t q := by
  simp only [eval,add]; grind
theorem eval_sub (t : K) (p q : Z) : eval t (sub p q) = eval t p - eval t q := by
  simp only [eval,sub]; grind
theorem eval_scale (t : K) (a : Int) (p : Z) : eval t (scale a p) = (Int.cast a : K)*eval t p := by
  simp only [eval,scale]; grind

variable {c : Z} {t : K}
theorem eval_shift (h : Valid c t) (p : Z) :
    eval t (shift c p) = t * eval t p := by
  rw [shift,eval_add,eval_scale,← h]
  simp only [eval]
  grind

theorem eval_mul (h : Valid c t) (p q : Z) :
    eval t (mul c p q) = eval t p * eval t q := by
  simp only [mul,eval_add,eval_scale,eval_shift h]
  simp only [eval]
  grind

theorem eval_pow (h : Valid c t) (p : Z) (n : Nat) :
    eval t (pow c p n) = (eval t p)^n := by
  induction n with
  | zero => rw [pow,eval_one]; grind
  | succ n ih => rw [pow,eval_mul h,ih]; grind

end Circles.P5
end

-- compatPolys
section
/- SPDX-License-Identifier: MIT
   Generated by compat_polys.py. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Circles.P5 Audit.Rows
set_option synthInstance.maxSize 4096 in
local instance ddCast_compatPolys {A : Type} [Lean.Grind.Ring A] : IntCast A := Lean.Grind.Ring.intCast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.unit : Model → Int
  | .c18_5253 => 2
  | _ => 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.modulus : Model → Z
  | .c18_1673 => (0,0,1,-1,2)
  | .c18_2498 => (0,0,1,-3,-6)
  | .c18_2527 => (1,-1,3,-3,2)
  | .c18_2528 => (0,0,-4,-7,-5)
  | .c18_2587 => (0,0,1,-1,2)
  | .c18_2588 => (0,0,0,1,1)
  | .c18_4701 => (0,0,0,0,0)
  | .c18_5241 => (-1,-4,-7,-7,-3)
  | .c18_5243 => (0,0,0,1,1)
  | .c18_5253 => (0,0,4,-4,2)
  | .c18_6056 => (0,0,0,-1,-4)
  | .c18_8302 => (0,0,0,1,1)
  | .c18_9099 => (0,0,0,1,-1)
  | .c18_9772 => (0,0,0,0,0)
  | .c19_238 => (0,0,0,-2,4)
  | .c19_488 => (0,0,0,0,0)
  | .c19_491 => (0,0,0,0,0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.polys (m : Model) (i : V) : Triple Z :=
  let rows : List (Triple Z) := match m with
    | .c18_1673 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((0,1,-1,0,0),(1,1,-1,0,0),(0,1,-1,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,1,0,0,0)),
      ((0,-1,1,0,0),(-1,-1,1,0,0),(-1,0,1,0,0)),
      ((1,1,-1,0,0),(1,3,-2,0,0),(0,3,-2,0,0)),
      ((-1,1,0,0,0),(-1,4,-2,0,0),(-1,3,-1,0,0)),
      ((0,0,0,0,0),(-1,0,0,0,0),(-1,0,0,0,0)),
      ((0,1,-1,0,0),(-1,2,-1,0,0),(-1,1,-1,0,0))]
    | .c18_2498 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,-11,-2,0,0),(3,0,0,0,0),(3,0,0,0,0)),
      ((-2,7,1,0,0),(0,3,0,0,0),(3,3,0,0,0)),
      ((0,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0)),
      ((1,4,1,0,0),(-1,8,2,0,0),(-3,-3,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((3,-15,-6,0,0),(9,-27,-9,0,0),(6,6,-3,0,0)),
      ((2,-4,-1,0,0),(0,0,0,0,0),(-3,0,0,0,0)),
      ((9,0,0,0,0),(12,-33,-6,0,0),(-6,12,3,0,0))]
    | .c18_2527 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,1,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((-1,0,0,0,0),(0,-1,0,0,0),(0,-1,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(1,-1,0,0,0)),
      ((0,-1,0,0,0),(1,-1,0,0,0),(0,-1,0,0,0)),
      ((0,-1,0,0,0),(0,0,-1,0,0),(-1,1,-2,1,0)),
      ((-1,3,-3,2,-1),(-1,2,-2,2,-1),(0,1,-1,1,-1)),
      ((-1,1,0,0,0),(-1,2,-2,2,-1),(1,0,0,1,-1))]
    | .c18_2528 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(2,3,1,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,1,0,0,0),(0,1,0,0,0),(0,1,0,0,0)),
      ((0,0,0,0,0),(0,1,0,0,0),(2,3,1,0,0)),
      ((2,2,1,0,0),(2,3,1,0,0),(4,5,2,0,0)),
      ((-1,-1,0,0,0),(0,-1,0,0,0),(-1,-1,0,0,0)),
      ((-2,-3,-2,0,0),(0,-1,-1,0,0),(-4,-7,-4,0,0)),
      ((2,3,1,0,0),(-2,-2,-1,0,0),(0,1,1,0,0))]
    | .c18_2587 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,1,0,0,0)),
      ((0,0,0,0,0),(-1,0,0,0,0),(-1,1,0,0,0)),
      ((0,-1,0,0,0),(1,-1,0,0,0),(0,-1,0,0,0)),
      ((1,0,0,0,0),(0,1,0,0,0),(0,1,0,0,0)),
      ((0,-1,0,0,0),(1,-1,0,0,0),(0,-1,-1,0,0)),
      ((1,-1,1,0,0),(0,1,-1,0,0),(1,0,0,0,0)),
      ((-1,0,-1,0,0),(0,-1,-1,0,0),(0,-1,0,0,0))]
    | .c18_2588 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(3,-2,0,0,0)),
      ((0,0,0,0,0),(0,1,0,0,0),(1,0,0,0,0)),
      ((-1,1,0,0,0),(-1,0,0,0,0),(-2,1,0,0,0)),
      ((-1,1,0,0,0),(-2,1,0,0,0),(-2,1,0,0,0)),
      ((1,-1,0,0,0),(1,0,0,0,0),(3,-1,0,0,0)),
      ((1,0,0,0,0),(-2,1,0,0,0),(3,-2,0,0,0)),
      ((2,-1,0,0,0),(3,-1,0,0,0),(2,-1,0,0,0))]
    | .c18_4701 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,3,4,2,0),(0,1,2,2,0),(0,1,2,1,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((0,1,3,3,1),(0,0,1,1,1),(0,0,1,2,1)),
      ((1,1,0,0,0),(0,1,0,0,0),(0,1,0,0,0)),
      ((0,1,3,3,1),(0,0,1,1,1),(0,0,1,1,0)),
      ((0,0,1,2,1),(0,0,1,1,1),(0,0,1,2,1)),
      ((0,1,2,2,0),(0,0,0,0,0),(0,0,1,1,0)),
      ((0,0,0,0,0),(0,1,2,2,0),(0,1,2,1,0))]
    | .c18_5241 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,1,0,0,0),(0,1,0,0,0),(0,1,0,0,0)),
      ((-1,-2,-2,-1,0),(0,-1,-1,-1,0),(0,0,0,-1,0)),
      ((0,-1,-1,0,0),(-1,-1,-1,0,0),(0,0,-1,0,0)),
      ((0,-1,-2,-2,-1),(-1,-2,-3,-2,-1),(-1,-3,-4,-2,-1)),
      ((0,0,0,1,0),(-1,-1,-1,1,0),(0,0,0,1,0)),
      ((1,1,1,0,0),(0,0,0,0,0),(-1,-3,-4,-2,-1)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,-1,0,0,0))]
    | .c18_5243 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,1,0,0,0),(0,1,0,0,0),(0,1,0,0,0)),
      ((-1,-1,0,0,0),(0,-1,0,0,0),(-2,-1,0,0,0)),
      ((-2,-1,0,0,0),(-1,0,0,0,0),(-1,-2,0,0,0)),
      ((0,-1,0,0,0),(1,0,0,0,0),(1,-2,0,0,0)),
      ((5,5,0,0,0),(2,1,0,0,0),(0,5,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(-1,0,0,0,0))]
    | .c18_5253 => [
      ((-16,0,0,0,0),(-16,0,0,0,0),(0,0,0,0,0)),
      ((16,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(16,0,0,0,0)),
      ((16,0,0,0,0),(0,8,0,0,0),(-16,16,0,0,0)),
      ((16,0,0,0,0),(0,0,0,0,0),(-16,16,0,0,0)),
      ((-16,0,8,0,0),(0,-8,8,0,0),(16,-32,16,0,0)),
      ((0,0,0,0,0),(16,0,0,0,0),(0,0,0,0,0)),
      ((-16,0,8,0,0),(0,-8,8,0,0),(-16,0,8,0,0)),
      ((-32,16,8,4,-4),(0,-16,8,8,-4),(32,-64,32,4,-4)),
      ((16,0,0,0,0),(16,0,0,0,0),(16,0,0,0,0)),
      ((-16,16,-8,4,0),(0,8,-16,8,0),(16,-16,-8,8,0)),
      ((16,-8,0,0,0),(0,8,-4,0,0),(-16,40,-32,8,0))]
    | .c18_6056 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((0,0,0,0,0),(-1,0,0,0,0),(-1,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(-1,0,0,0,0)),
      ((0,1,0,0,0),(1,1,0,0,0),(0,1,0,0,0)),
      ((0,-1,0,0,0),(-1,-1,0,0,0),(-2,-1,0,0,0)),
      ((0,-1,0,0,0),(1,1,0,0,0),(0,1,0,0,0)),
      ((-2,-8,0,0,0),(0,-4,0,0,0),(-2,-4,0,0,0)),
      ((2,8,0,0,0),(0,4,0,0,0),(0,6,0,0,0))]
    | .c18_8302 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((-1,1,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0)),
      ((0,0,0,0,0),(0,-1,0,0,0),(-1,-1,0,0,0)),
      ((-1,0,0,0,0),(-2,0,0,0,0),(-1,-1,0,0,0)),
      ((-1,-1,0,0,0),(0,-2,0,0,0),(-1,-1,0,0,0)),
      ((1,-1,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((0,-2,0,0,0),(0,-4,0,0,0),(-2,-2,0,0,0))]
    | .c18_9099 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((-1,1,0,0,0),(-1,0,0,0,0),(0,1,0,0,0)),
      ((-1,1,0,0,0),(0,1,0,0,0),(0,1,0,0,0)),
      ((1,-2,0,0,0),(0,-1,0,0,0),(0,-2,0,0,0)),
      ((-3,5,0,0,0),(-2,3,0,0,0),(-2,4,0,0,0)),
      ((0,-2,0,0,0),(0,-1,0,0,0),(1,-1,0,0,0)),
      ((0,0,0,0,0),(0,-1,0,0,0),(0,-2,0,0,0))]
    | .c18_9772 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((-1,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,-1,0,0,0),(1,0,0,0,0),(1,1,0,0,0)),
      ((1,1,0,0,0),(1,0,0,0,0),(-1,-1,0,0,0)),
      ((-1,-1,0,0,0),(-1,0,0,0,0),(-1,-1,0,0,0)),
      ((2,0,-2,0,0),(2,0,0,0,0),(2,4,2,0,0)),
      ((-1,0,1,0,0),(-1,-1,0,0,0),(1,2,1,0,0)),
      ((0,0,0,0,0),(-1,0,0,0,0),(-1,0,0,0,0))]
    | .c19_238 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,1,0,0,0)),
      ((0,1,0,0,0),(1,0,0,0,0),(0,1,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((-4,7,0,0,0),(-1,2,0,0,0),(2,-3,0,0,0)),
      ((1,-2,0,0,0),(0,-1,0,0,0),(-1,1,0,0,0)),
      ((-6,10,0,0,0),(-4,7,0,0,0),(6,-10,0,0,0)),
      ((1,-1,0,0,0),(0,0,0,0,0),(-1,1,0,0,0)),
      ((-1,2,0,0,0),(0,1,0,0,0),(0,1,0,0,0))]
    | .c19_488 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(1,1,0,0,0),(1,0,0,0,0)),
      ((0,1,0,0,0),(0,1,1,0,0),(-1,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((0,-1,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((-1,-1,-1,0,0),(-1,-1,0,0,0),(-1,0,0,0,0)),
      ((0,0,1,1,1),(0,0,1,1,0),(0,0,2,2,1)),
      ((-1,-1,-1,0,0),(-1,0,0,0,0),(-1,0,0,0,0)),
      ((0,0,0,0,0),(0,-1,-1,0,0),(1,0,0,0,0))]
    | .c19_491 => [
      ((-1,0,0,0,0),(-1,0,0,0,0),(0,0,0,0,0)),
      ((1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,0)),
      ((0,0,0,0,0),(0,0,0,0,0),(1,0,0,0,0)),
      ((0,1,0,0,0),(0,1,1,0,0),(1,1,0,0,0)),
      ((1,0,0,0,0),(1,1,0,0,0),(1,0,0,0,0)),
      ((1,0,0,0,0),(1,0,0,0,0),(1,0,0,0,0)),
      ((1,2,0,0,0),(1,2,1,0,0),(1,1,0,0,0)),
      ((0,1,0,0,0),(0,0,0,0,0),(1,1,0,0,0)),
      ((0,0,-1,-2,0),(0,0,-1,-2,-1),(0,0,-2,-2,0)),
      ((1,2,0,0,0),(1,1,0,0,0),(1,1,0,0,0)),
      ((0,0,0,0,0),(0,-1,0,0,0),(-1,0,0,0,0))]
  rows[i.val]?.getD (zero,zero,zero)
variable {K : Type} [Lean.Grind.Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.arg (m : Model) (t : K) := Int.cast m.unit * t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.factor (m : Model) : K := (Int.cast m.unit : K)^4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem Model.valid_arg [Lean.Grind.IsCharP K 0] {m : Model} {t : K}
    (h : m.condition t) (hf : m.free = false) :
    P5.Valid m.modulus (m.arg t) ∧ m.arg t ≠ 0 := by
  cases m <;> simp [Model.free,Model.condition,P5.Valid,Model.arg,Model.unit,Model.modulus,eval] at * <;> grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem Model.factor_ne [Lean.Grind.IsCharP K 0] (m : Model) : m.factor (K:=K) ≠ 0 := by
  cases m <;> simp [Model.factor,Model.unit] <;> grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.represents (K : Type) [Lean.Grind.Field K] (m : Model) (t : K) (i : V) :=
  let z := m.polys i
  let p := m.points t i
  let a := m.arg t
  (eval a z.1,eval a z.2.1,eval a z.2.2) =
    (m.factor*p.1,m.factor*p.2.1,m.factor*p.2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem rows_c18_5241 (t : K) (i : V) : Model.represents K .c18_5241 t i := by
  rcases pivotCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · change (eval (Int.cast 1 * t) (-1,0,0,0,0),eval (Int.cast 1 * t) (-1,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0)) = ((Int.cast 1 : K)^4*(-1),(Int.cast 1 : K)^4*(-1),(Int.cast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0)) = ((Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0)) = ((Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0)) = ((Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0)) = ((Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (1,1,0,0,0),eval (Int.cast 1 * t) (0,1,0,0,0),eval (Int.cast 1 * t) (0,1,0,0,0)) = ((Int.cast 1 : K)^4*(t+1),(Int.cast 1 : K)^4*(t),(Int.cast 1 : K)^4*(t))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (-1,-2,-2,-1,0),eval (Int.cast 1 * t) (0,-1,-1,-1,0),eval (Int.cast 1 * t) (0,0,0,-1,0)) = ((Int.cast 1 : K)^4*(-t^3-2*t^2-2*t-1),(Int.cast 1 : K)^4*(-t^3-t^2-t),(Int.cast 1 : K)^4*(-t^3))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,-1,-1,0,0),eval (Int.cast 1 * t) (-1,-1,-1,0,0),eval (Int.cast 1 * t) (0,0,-1,0,0)) = ((Int.cast 1 : K)^4*(-t^2-t),(Int.cast 1 : K)^4*(-t^2-t-1),(Int.cast 1 : K)^4*(-t^2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,-1,-2,-2,-1),eval (Int.cast 1 * t) (-1,-2,-3,-2,-1),eval (Int.cast 1 * t) (-1,-3,-4,-2,-1)) = ((Int.cast 1 : K)^4*(-t^4-2*t^3-2*t^2-t),(Int.cast 1 : K)^4*(-t^4-2*t^3-3*t^2-2*t-1),(Int.cast 1 : K)^4*(-t^4-2*t^3-4*t^2-3*t-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,0,0,1,0),eval (Int.cast 1 * t) (-1,-1,-1,1,0),eval (Int.cast 1 * t) (0,0,0,1,0)) = ((Int.cast 1 : K)^4*(t^3),(Int.cast 1 : K)^4*(t^3-t^2-t-1),(Int.cast 1 : K)^4*(t^3))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (1,1,1,0,0),eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (-1,-3,-4,-2,-1)) = ((Int.cast 1 : K)^4*(t^2+t+1),(Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(-t^4-2*t^3-4*t^2-3*t-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (0,-1,0,0,0)) = ((Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(-t))
    simp only [eval,Prod.mk.injEq]
    grind
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem rows_c18_5243 (t : K) (i : V) : Model.represents K .c18_5243 t i := by
  rcases pivotCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · change (eval (Int.cast 1 * t) (-1,0,0,0,0),eval (Int.cast 1 * t) (-1,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0)) = ((Int.cast 1 : K)^4*(-1),(Int.cast 1 : K)^4*(-1),(Int.cast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0)) = ((Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0)) = ((Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0)) = ((Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0)) = ((Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0)) = ((Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (1,1,0,0,0),eval (Int.cast 1 * t) (0,1,0,0,0),eval (Int.cast 1 * t) (0,1,0,0,0)) = ((Int.cast 1 : K)^4*(t+1),(Int.cast 1 : K)^4*(t),(Int.cast 1 : K)^4*(t))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (-1,-1,0,0,0),eval (Int.cast 1 * t) (0,-1,0,0,0),eval (Int.cast 1 * t) (-2,-1,0,0,0)) = ((Int.cast 1 : K)^4*(-t-1),(Int.cast 1 : K)^4*(-t),(Int.cast 1 : K)^4*(-t-2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (-2,-1,0,0,0),eval (Int.cast 1 * t) (-1,0,0,0,0),eval (Int.cast 1 * t) (-1,-2,0,0,0)) = ((Int.cast 1 : K)^4*(-t-2),(Int.cast 1 : K)^4*(-1),(Int.cast 1 : K)^4*(-2*t-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,-1,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (1,-2,0,0,0)) = ((Int.cast 1 : K)^4*(-t),(Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(-2*t+1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (5,5,0,0,0),eval (Int.cast 1 * t) (2,1,0,0,0),eval (Int.cast 1 * t) (0,5,0,0,0)) = ((Int.cast 1 : K)^4*(5*t+5),(Int.cast 1 : K)^4*(t+2),(Int.cast 1 : K)^4*(5*t))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (Int.cast 1 * t) (0,0,0,0,0),eval (Int.cast 1 * t) (1,0,0,0,0),eval (Int.cast 1 * t) (-1,0,0,0,0)) = ((Int.cast 1 : K)^4*(0),(Int.cast 1 : K)^4*(1),(Int.cast 1 : K)^4*(-1))
    simp only [eval,Prod.mk.injEq]
    grind
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem Model.poly_rep (m : Model) (t : K) (i : V) (hact : m.rank ∈ activeSlice) : Model.represents K m t i := by
  cases m
  · exact False.elim ((by decide +kernel : Model.c18_1673.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2498.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2527.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2528.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_4701.rank ∉ activeSlice) hact)
  · exact rows_c18_5241 t i
  · exact rows_c18_5243 t i
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_488.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_491.rank ∉ activeSlice) hact)

end Circles.Space.Retained
end

-- compatOps
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.P5
open Lean.Grind
set_option synthInstance.maxSize 4096 in
local instance ddCast_compatOps {A : Type} [Lean.Grind.Ring A] : IntCast A := Lean.Grind.Ring.intCast

def vanish (c p : Z) : Bool :=
  decide (shift c (shift c (shift c p)) = zero)

def det2 (c x y z w : Z) := sub (mul c x w) (mul c y z)

def det3 (c : Z) (p q r : Z × Z × Z) :=
  add (sub (mul c p.1 (det2 c q.2.1 q.2.2 r.2.1 r.2.2))
           (mul c q.1 (det2 c p.2.1 p.2.2 r.2.1 r.2.2)))
      (mul c r.1 (det2 c p.2.1 p.2.2 q.2.1 q.2.2))

def eval3 {K : Type} [Lean.Grind.Field K] (t : K) (v : Z × Z × Z) :=
  (eval t v.1,eval t v.2.1,eval t v.2.2)

variable {K : Type} [Lean.Grind.Field K] {c : Z} {t : K}

theorem vanish_sound (h : Valid c t) (ht : t ≠ 0) {p : Z} (hp : vanish c p = true) :
    eval t p = 0 := by
  have eq := congrArg (eval t) (of_decide_eq_true hp)
  rw [eval_shift h,eval_shift h,eval_shift h,eval_zero] at eq
  grind

theorem eval_det3 (h : Valid c t) (p q r : Z × Z × Z) :
    eval t (det3 c p q r) = Space.d3 (eval3 t p) (eval3 t q) (eval3 t r) := by
  simp only [det3,det2,eval_add,eval_sub,eval_mul h,Space.d3,Space.d2,eval3]
end Circles.P5

namespace Circles.Space.Retained
open Lean.Grind Circles.P5 Classify.Twelve

def Model.polyBr (m : Model) (r : V) (i j : Nat) :=
  P5.det3 m.modulus (m.polys r) (m.polys (m.pivot r i)) (m.polys (m.pivot r j))

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {m : Model} {t : K}

theorem Model.eval_br (h : m.condition t) (hf : m.free = false) (hact : m.rank ∈ activeSlice) (r : V) (i j : Nat) :
    eval (m.arg t) (m.polyBr r i j) = m.factor^3 * m.br r t i j := by
  have hv := (Model.valid_arg h hf).1
  have link (k : V) :
      eval3 (m.arg t) (m.polys k) =
        (m.factor*(m.points t k).1,m.factor*(m.points t k).2.1,m.factor*(m.points t k).2.2) :=
    m.poly_rep t k hact
  rw [Model.polyBr,eval_det3 hv,link,link,link]
  simp only [Model.br,d3,d2]
  grind

end Circles.Space.Retained
end

-- globalEuclid
section
/- SPDX-License-Identifier: MIT
A bounded integer pseudo-Euclidean test. A success proves nonvanishing at
every nonzero root of the defining quintic, including complex roots.
-/

namespace Circles.P5
open Lean.Grind
set_option synthInstance.maxSize 4096 in
local instance ddCast_globalEuclid {A : Type} [Lean.Grind.Ring A] : IntCast A := Lean.Grind.Ring.intCast

def leading (p : Z) : Nat × Int :=
  if p.2.2.2.2 != 0 then (4,p.2.2.2.2)
  else if p.2.2.2.1 != 0 then (3,p.2.2.2.1)
  else if p.2.2.1 != 0 then (2,p.2.2.1)
  else if p.2.1 != 0 then (1,p.2.1)
  else (0,p.1)

def onlyOne (p : Z) : Bool :=
  (p.1 != 0 && p.2 == (0,0,0,0)) ||
  (p.2.1 != 0 && (p.1,p.2.2) == (0,0,0,0)) ||
  (p.2.2.1 != 0 && (p.1,p.2.1,p.2.2.2) == (0,0,0,0)) ||
  (p.2.2.2.1 != 0 && (p.1,p.2.1,p.2.2.1,p.2.2.2.2) == (0,0,0,0)) ||
  (p.2.2.2.2 != 0 && (p.1,p.2.1,p.2.2.1,p.2.2.2.1) == (0,0,0,0))

def shifts (c p : Z) : Nat → Z
  | 0 => p
  | n+1 => shift c (shifts c p n)

def reduce (c p q : Z) :=
  sub (scale (leading q).2 p)
      (scale (leading p).2 (shifts c q ((leading p).1 - (leading q).1)))

def pseudo (c p q : Z) : Nat → Bool
  | 0 => false
  | n+1 =>
    if onlyOne p || onlyOne q then true
    else if p == zero || q == zero then false
    else if (leading q).1 ≤ (leading p).1 then pseudo c (reduce c p q) q n
    else pseudo c p (reduce c q p) n

def nonzero (c p : Z) : Bool :=
  pseudo c p (shifts c p (5 - (leading p).1)) 10

variable {K : Type} [Lean.Grind.Field K] {c p q : Z} {t : K}

theorem shifted_zero (hc : Valid c t) (hp : eval t p = 0) (k : Nat) :
    eval t (shifts c p k) = 0 := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [shifts,eval_shift hc,ih]; grind

theorem reduced_zero (hc : Valid c t) (hp : eval t p = 0) (hq : eval t q = 0) :
    eval t (reduce c p q) = 0 := by
  rw [reduce,eval_sub,eval_scale,eval_scale,hp,shifted_zero hc hq]
  grind

variable [Lean.Grind.IsCharP K 0]

theorem one_not_zero (ht : t ≠ 0) (h : onlyOne p = true) : eval t p ≠ 0 := by
  obtain ⟨a,b,c,d,e⟩ := p
  simp [onlyOne] at h
  have nz (x : Int) (hx : x ≠ 0) : (Int.cast x : K) ≠ 0 := by
    simpa [Lean.Grind.IsCharP.intCast_eq_zero_iff 0] using hx
  rcases h with ((((h|h)|h)|h)|h) <;>
    obtain ⟨hn,rfl,rfl,rfl,rfl⟩ := h <;> have := nz _ hn <;>
      simp only [eval,Lean.Grind.Ring.intCast_zero] <;> grind

theorem pseudo_sound {n : Nat} (hc : Valid c t) (ht : t ≠ 0)
    (hp : eval t p = 0) (hq : eval t q = 0) : pseudo c p q n = false := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have hn : onlyOne p = false := by
      apply Bool.eq_false_iff.mpr
      exact fun e => one_not_zero ht e hp
    have hm : onlyOne q = false := by
      apply Bool.eq_false_iff.mpr
      exact fun e => one_not_zero ht e hq
    rw [pseudo,hn,hm]
    simp only [Bool.or_self, Bool.false_eq_true,↓reduceIte]
    split
    · rfl
    split
    · exact ih (reduced_zero hc hp hq) hq
    · exact ih hp (reduced_zero hc hq hp)

theorem nonzero_sound (hc : Valid c t) (ht : t ≠ 0)
    (h : nonzero c p = true) : eval t p ≠ 0 := by
  intro hp
  have he := pseudo_sound (n:=10) hc ht hp (shifted_zero hc hp (5 - (leading p).1))
  unfold nonzero at h
  rw [he] at h
  contradiction

end Circles.P5
end

-- compatJSep
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.P5
open Lean.Grind
set_option synthInstance.maxSize 4096 in
local instance ddCast_compatJSep {A : Type} [Lean.Grind.Ring A] : IntCast A := Lean.Grind.Ring.intCast

/- A tag requires the scaled value to be a nonzero root of a monic quintic.
    Multiplication by a power of the variable pads lower degrees. -/
abbrev Tag := Z × Int

def hasTag {K : Type} [Lean.Grind.Field K] (C : Tag) (z : K) : Prop :=
  Valid C.1 (Int.cast C.2 * z) ∧ Int.cast C.2 * z ≠ 0

/- Clear the denominators of a monic quintic evaluated at u/v. -/
def testRoot (m c u v : Z) : Z :=
  let p := mul m
  let a := sub u (scale c.2.2.2.2 v)
  let v₂ := p v v
  let b := sub (p u a) (scale c.2.2.2.1 v₂)
  let v₃ := p v₂ v
  let d := sub (p u b) (scale c.2.2.1 v₃)
  let v₄ := p v₃ v
  let e := sub (p u d) (scale c.2.1 v₄)
  sub (p u e) (scale c.1 (p v₄ v))

variable {K : Type} [Lean.Grind.Field K] {m : Z} {t z : K}

theorem testRoot_eval (ht : Valid m t) (c u v : Z) (hz : eval t u = z * eval t v) :
    eval t (testRoot m c u v) = (z^5 - eval z c) * (eval t v)^5 := by
  simp only [testRoot,eval_sub,eval_mul ht,eval_scale,hz]
  generalize eval t v = y
  simp only [eval]
  grind

def separate (a b : Tag) : Bool :=
  nonzero a.1 (testRoot a.1 b.1 (scale b.2 x) (scale a.2 one))

variable [Lean.Grind.IsCharP K 0]

theorem separate_sound {a b : Tag} (h : separate a b = true)
    (ha : hasTag a z) (hb : hasTag b z) : False := by
  have e : eval (Int.cast a.2 * z) (scale b.2 x) =
      (Int.cast b.2 * z) * eval (Int.cast a.2 * z) (scale a.2 one) := by
    rw [eval_scale,eval_scale,eval_x,eval_one]
    grind
  apply nonzero_sound ha.1 ha.2 h
  rw [testRoot_eval ha.1 _ _ _ e,hb.1]
  grind

def checkTag (m u v : Z) (a : Tag) :=
  let y := scale a.2 u
  nonzero m y && vanish m (testRoot m a.1 y v)

theorem checkTag_sound {a : Tag} {u v : Z}
    (ht : Valid m t) (hne : t ≠ 0) (hv : eval t v ≠ 0)
    (hz : eval t u = z * eval t v) (h : checkTag m u v a = true) :
    hasTag a z := by
  obtain ⟨hne',h0⟩ := Bool.and_eq_true_iff.mp h
  have e : eval t (scale a.2 u) = Int.cast a.2 * z * eval t v := by
    rw [eval_scale,hz]; grind
  have e' := vanish_sound ht hne h0
  rw [testRoot_eval ht _ _ _ e] at e'
  have hn := nonzero_sound ht hne hne'
  rw [e] at hn
  unfold hasTag Valid
  grind

end Circles.P5
end

-- compatRawData
section
/- Kernel-only module generated by compat_extract.py. -/
/- SPDX-License-Identifier: MIT
   Generated by compat_dd.py. A left summand supplies an ordered four-tuple
   and one separating polynomial. A right summand supplies a homogeneous
   formula for the left parameter, for comparison with its row in dd. -/
namespace Circles.Space.Retained.DD
open P5 Classify.Twelve

abbrev Mark := Model × V
abbrev Case := Mark × Mark × List Nat
abbrev Witness := Sum (Nat × Nat × Nat × Nat × Tag) (Z × Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def instructions : List Witness := [.inr ((-1,1,0,0,0),(1,0,0,0,0)),.inr ((1420,-12641,25494,-15685,-382),(541,0,0,0,0)),.inr ((4,-6,-5,-11,5),(3,0,0,0,0)),.inr ((4,-6,-5,-11,5),(3,0,0,0,0)),.inr ((4,-6,-5,-11,5),(3,0,0,0,0)),.inr ((-33,166,-106,-102,-21),(17,0,0,0,0)),.inr ((-1,3,-5,8,-2),(1,0,0,0,0)),.inr ((-29,75,-21,7,-12),(1,0,0,0,0)),.inr ((-29,75,-21,7,-12),(1,0,0,0,0)),.inr ((-4,-4,5,8,2),(1,0,0,0,0)),.inr ((1,3,-8,5,-1),(1,0,0,0,0)),.inr ((-4,-17,-106,115,-16),(17,0,0,0,0)),.inr ((-21,-668,1515,-1116,385),(131,0,0,0,0)),.inr ((0,-1,0,0,0),(1,0,0,0,0)),.inr ((6,-17,17,-7,1),(1,0,0,0,0))]
end Circles.Space.Retained.DD
end

-- globalSound
section
namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve P5
set_option synthInstance.maxSize 4096 in
local instance ddCast_globalSound {A : Type} [Lean.Grind.Ring A] : IntCast A := Lean.Grind.Ring.intCast
variable {K : Type} [Lean.Grind.Field K]
abbrev Mark := Model × V

def hor (p : P5.Z) (x y : K) :=
  (Int.cast p.1 : K)*y^4 + (Int.cast p.2.1 : K)*x*y^3 +
  (Int.cast p.2.2.1 : K)*x^2*y^2 + (Int.cast p.2.2.2.1 : K)*x^3*y +
  (Int.cast p.2.2.2.2 : K)*x^4

theorem hor_scale (p : P5.Z) (n d u : K) :
    hor p (u*n) (u*d) = u^4 * hor p n d := by
  unfold hor
  grind

def quartic (c n d : Z) : Z × Z × Z × Z × Z :=
  let x := mul c n n
  let y := mul c n d
  let z := mul c d d
  (mul c z z,mul c z y,mul c x z,mul c x y,mul c x x)

def combine (p : Z) (a : Z × Z × Z × Z × Z) : Z :=
  add (scale p.1 a.1) (add (scale p.2.1 a.2.1) (add (scale p.2.2.1 a.2.2.1)
    (add (scale p.2.2.2.1 a.2.2.2.1) (scale p.2.2.2.2 a.2.2.2.2))))

variable {t : K} {c : Z}

theorem eval_combine (hv : P5.Valid c t) (f n d : Z) :
    eval t (combine f (quartic c n d)) = hor f (eval t n) (eval t d) := by
  simp only [combine,quartic,eval_add,eval_scale,eval_mul hv,hor]
  grind

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}

abbrev left (T : Twins P i j) : Mark := (T.left.m,T.left.root)
abbrev right (T : Twins P i j) : Mark := (T.right.m,T.right.root)

end Circles.Space.Retained.FD
end

-- compatRawChecks
section
/- Kernel-only module generated by compat_extract.py. -/
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained.DD
open Lean.Grind Classify.Twelve P5
set_option synthInstance.maxSize 4096 in
local instance ddCast_compatRawChecks {A : Type} [Lean.Grind.Ring A] : IntCast A := Lean.Grind.Ring.intCast

def atFour (A : Mark) (a b c d : Nat) : Z × Z :=
  let f := A.1.polyBr A.2
  let p := mul A.1.modulus
  (p (f d a) (f c b),p (f d b) (f c a))

def ix (s : List Nat) (i : Nat) := s[i]?.getD 0

def permFour (B : Mark) (s : List Nat) (a b c d : Nat) :=
  atFour B (ix s a) (ix s b) (ix s c) (ix s d)

def ordered (A : Mark) (u : Z × Z) (p : Tag) : Z :=
  testRoot A.1.modulus p.1 (scale p.2 u.1) u.2

def reject (A B : Mark) (s : List Nat) (a b c d : Nat) (p : Tag) :=
  decide (a < b ∧ b < c ∧ c < d ∧ d < (A.1.blocks A.2).length) &&
  vanish A.1.modulus (ordered A (atFour A a b c d) p) &&
  nonzero B.1.modulus (ordered B (permFour B s a b c d) p)

/- The common scale is L to the length of the coefficient list, with
    L the leading coefficient of the original univariate constraint. -/
def weight (L : Int) : List Int → Int
  | [] => 1
  | _::l => L * weight L l

def rewritePoly (B : Mark) : List Int → Z
  | [] => zero
  | a::l => add (scale (a * weight B.1.unit (a::l)) one)
                  (shift B.1.modulus (rewritePoly B l))

def evaluate (A : Mark) (uv ab : Z × Z) : Z × Z :=
  let w := FD.quartic A.1.modulus uv.1 uv.2
  (FD.combine ab.1 w, FD.combine ab.2 w)

def leftOK (A : Mark) (u : Z × Z) :=
  vanish A.1.modulus (sub (scale A.1.unit u.1) (shift A.1.modulus u.2))

def rightOK (B : Mark) (v : Z × Z) (e : MatchRow) :=
  let m := B.1.modulus
  let U := scale (weight B.1.unit e.V) (rewritePoly B e.U)
  let V := scale (weight B.1.unit e.U) (rewritePoly B e.V)
  nonzero m v.2 && nonzero m V && vanish m (rewritePoly B e.g) &&
    vanish m (P5.det2 m v.1 v.2 U V)

def accept (A B : Mark) (s : List Nat) (ab : Z × Z) :=
  let u := evaluate A (atFour A 0 1 2 3) ab
  let v := evaluate B (permFour B s 0 1 2 3) ab
  leftOK A u && dd.any fun e =>
    decide (e.a = A ∧ e.b = B ∧ e.sigma = s) && rightOK B v e

def check (k : Case) : Witness → Bool
  | .inl (a,b,c,d,p) => reject k.1 k.2.1 k.2.2 a b c d p
  | .inr ab => accept k.1 k.2.1 k.2.2 ab

def allChecked : List Case → List Witness → Bool
  | [], [] => true
  | a::as', b::bs => check a b && allChecked as' bs
  | _, _ => false

theorem obtain_witness {L : List Case} {W : List Witness} {k : Case}
    (h : allChecked L W = true) (hk : k ∈ L) : ∃ w, check k w = true := by
  induction L generalizing W with
  | nil => cases hk
  | cons a L ih =>
    cases W with
    | nil => contradiction
    | cons b W =>
      rw [allChecked,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hk with e|e
      · subst k; exact ⟨b,h.1⟩
      · exact ih h.2 e

end Circles.Space.Retained.DD
end

-- compatRawSound
section
/- Kernel-only module generated by compat_extract.py. -/
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained.DD
open Lean.Grind Classify.Twelve P5
set_option synthInstance.maxSize 4096 in
local instance ddCast_compatRawSound {A : Type} [Lean.Grind.Ring A] : IntCast A := Lean.Grind.Ring.intCast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def rel {K : Type} [Lean.Grind.Field K] (t u : K) (p q : Z × Z) :=
  ∃ k : K, k ≠ 0 ∧ eval t p.1 = k * eval u q.1 ∧ eval t p.2 = k * eval u q.2

variable {K : Type} [Lean.Grind.Field K] {t u : K} {A B : Mark} {s : List Nat}

structure Inputs (K : Type) [Lean.Grind.Field K] (A B : Mark) (s : List Nat) (t u : K) : Prop where
  vA : P5.Valid A.1.modulus (A.1.arg t)
  vB : P5.Valid B.1.modulus (B.1.arg u)
  a : A.1.arg t ≠ 0
  b : B.1.arg u ≠ 0
  agrees : ∀ a b c d, a < b → b < c → c < d → d < (A.1.blocks A.2).length →
    rel (A.1.arg t) (B.1.arg u) (atFour A a b c d) (permFour B s a b c d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def homogeneous (p : Tag) (v w : K) : K :=
  let a := (Int.cast p.2 : K) * v
  a^5 - ((Int.cast p.1.1 : K)*w^5 + (Int.cast p.1.2.1 : K)*a*w^4 +
    (Int.cast p.1.2.2.1 : K)*a^2*w^3 + (Int.cast p.1.2.2.2.1 : K)*a^3*w^2 +
    (Int.cast p.1.2.2.2.2 : K)*a^4*w)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem homogeneous_scale (p : Tag) (k v w : K) :
    homogeneous p (k*v) (k*w) = k^5 * homogeneous p v w := by
  unfold homogeneous
  grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eval_ordered (hv : P5.Valid A.1.modulus t) (u : Z × Z) (p : Tag) :
    eval t (ordered A u p) = homogeneous p (eval t u.1) (eval t u.2) := by
  simp only [ordered,testRoot,eval_sub,eval_mul hv,eval_scale,homogeneous]
  grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eval_rewrite (hv : P5.Valid B.1.modulus (B.1.arg u)) (l : List Int) :
    eval (B.1.arg u) (rewritePoly B l) = (Int.cast (weight B.1.unit l) : K) * ev l u := by
  induction l with
  | nil => rw [rewritePoly,eval_zero,ev]; grind
  | cons a l ih =>
    rw [rewritePoly,eval_add,eval_scale,eval_one,eval_shift hv,ih,ev,weight]
    unfold Model.arg
    grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_ne (k : Int) (hk : (Int.cast k : K) ≠ 0) (l : List Int) :
    (Int.cast (weight k l) : K) ≠ 0 := by
  induction l with
  | nil => rw [weight]; grind
  | cons a l ih => rw [weight]; grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eval_relation {p q : Z × Z} (h : rel (A.1.arg t) (B.1.arg u) p q)
    (ab : Z × Z) (hA : P5.Valid A.1.modulus (A.1.arg t))
    (hB : P5.Valid B.1.modulus (B.1.arg u)) :
    rel (A.1.arg t) (B.1.arg u) (evaluate A p ab) (evaluate B q ab) := by
  obtain ⟨k,hk,f,g⟩ := h
  refine ⟨k^4,by grind,?_⟩
  simp only [evaluate,FD.eval_combine hA,FD.eval_combine hB,f,g,FD.hor_scale,and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem get_param {p q : Z × Z} (h : rel (A.1.arg t) (B.1.arg u) p q)
    (hA : P5.Valid A.1.modulus (A.1.arg t)) (ha : A.1.arg t ≠ 0)
    (chk : leftOK A p = true) :
    eval (B.1.arg u) q.1 = t * eval (B.1.arg u) q.2 := by
  have z := vanish_sound hA ha chk
  obtain ⟨k,hk,f,g⟩ := h
  rw [eval_sub,eval_scale,eval_shift hA,f,g] at z
  unfold Model.arg at z ha ⊢
  grind

variable [Lean.Grind.IsCharP K 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Inputs.pass (h : Inputs K A B s t u) (p : Z × Z) (e : MatchRow)
    (he : eval (B.1.arg u) p.1 = t * eval (B.1.arg u) p.2)
    (chk : rightOK B p e = true) :
    ev e.V u ≠ 0 ∧ t * ev e.V u = ev e.U u ∧ ev e.g u = 0 := by
  simp only [rightOK,Bool.and_eq_true] at chk
  obtain ⟨⟨⟨hn,hv⟩,hg⟩,hz⟩ := chk
  have n := nonzero_sound h.vB h.b hn
  have v := nonzero_sound h.vB h.b hv
  have g := vanish_sound h.vB h.b hg
  have z := vanish_sound h.vB h.b hz
  simp only [P5.det2,eval_sub,eval_mul h.vB,eval_scale,eval_rewrite h.vB,he] at v g z
  have hb : (Int.cast B.1.unit : K) ≠ 0 := by
    have h0 := h.b
    unfold Model.arg at h0
    grind
  have ha := weight_ne _ hb e.g
  grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Inputs.none (h : Inputs K A B s t u)
    {a b c d : Nat} {p : Tag} (chk : reject A B s a b c d p = true) : False := by
  simp only [reject,Bool.and_eq_true,decide_eq_true_eq] at chk
  obtain ⟨⟨⟨ha,hb,hc,hd⟩,hl⟩,hr⟩ := chk
  have L := vanish_sound h.vA h.a hl
  have R := nonzero_sound h.vB h.b hr
  obtain ⟨k,hk,e,f⟩ := h.agrees a b c d ha hb hc hd
  rw [eval_ordered h.vA,e,f,homogeneous_scale] at L
  rw [eval_ordered h.vB] at R
  grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Inputs.some (h : Inputs K A B s t u)
    {ab : Z × Z} (chk : accept A B s ab = true) :
    ∃ e ∈ dd, e.a = A ∧ e.b = B ∧ e.sigma = s ∧
    ev e.V u ≠ 0 ∧ t * ev e.V u = ev e.U u ∧ ev e.g u = 0 := by
  simp only [accept,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at chk
  obtain ⟨hl,e,he,⟨ha,hb,hs⟩,hr⟩ := chk
  have pair := h.agrees 0 1 2 3 (by decide) (by decide) (by decide) (A.1.four A.2)
  have eq := get_param (A:=A) (B:=B) (eval_relation (A:=A) (B:=B) pair ab h.vA h.vB) h.vA h.a hl
  exact ⟨e,he,ha,hb,hs,h.pass _ _ eq hr⟩
end Circles.Space.Retained.DD
end

-- compatRawTags
section
/- Kernel-only module generated by compat_extract.py. -/
/- SPDX-License-Identifier: MIT
   Generated by compat_tags.py. -/
namespace Circles.P5
open Lean.Grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def labels : List Tag := [((6859,-3181,1036,-229,25),1),((0,0,0,0,8),1),((2197,-2179,862,-169,19),1),((0,0,0,0,216),5),((1,3,4,5,11),1),((0,0,0,0,27),4),((729,-945,502,-137,19),1),((142621241426207577,-215575229467917,74019361702,-19637453,1279),121),((119492593396782727,-121289989412757,39030299902,-11574013,5531),121),((84421566240375397,-360147064684869,545804210842,-344201803,79577),121),((26634412288212619,-234116475471967,609956826952,-352176187,227107),121),((3230221779819463,-7991152044117,4876038640,3234209,-43),121),((1271092645379821,1398234635787,6175193134,-1478257,-2515),121),((5000211,456867,-41780,-6029,373),1),((3442951,803765,76684,5363,229),1),((738027123697831,-3635556738297,7590831424,-8210455,4511),121),((1092727,-246057,29182,-1933,71),1),((105687288329359,-1446715174113,8581207228,-14276911,15167),121),((83389248809977,-606268920103,1897883548,-3182905,2797),121),((64471220126203,2340166533243,20890364440,-6643021,7067),121),((48655393168261,-197126907153,1001590810,-2492479,2645),121),((79507,-41823,8668,-895,47),1),((19683,10935,2754,395,25),1),((0,0,0,0,9261),400),((1470287564779,718150083497,90410195458,-75569461,24457),121),((0,0,0,0,6859),20),((0,0,0,0,4913),16),((2197,-4629,3802,-1009,89),1),((470946461557,-34646418477,2363379502,1239887,3089),121),((156267624249,-12005868897,220815562,933273,2787),121),((0,0,0,0,64),5),((1,27,994,-337,35),1),((1,-3,10,11,5),1),((0,0,0,-109744,676),16),((0,0,0,-11916400,7060),400),((0,0,0,-90792400,36040),400),((0,0,0,-37950342400,712240),6400),((0,0,0,-1861694110000,5121700),10000)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def label (i : Nat) := labels[i]?.getD (zero,0)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def indices := List.range labels.length
end Circles.P5
end

-- compatRawIdentity
section
/- Kernel-only module generated by compat_extract.py. -/
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Circles.P5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def Jcheck (c n d : Z) (i : Nat) : Bool :=
  let p := mul c
  let w := p n d
  let u := add (sub (p n n) w) (p d d)
  let v := p w (sub n d)
  checkTag c (pow c u 3) (pow c v 2) (label i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def Model.tagCheck (m : Model) (r : V) (a b c d i : Nat) :=
  let p := mul m.modulus
  let f := m.polyBr r
  Jcheck m.modulus (p (f d a) (f c b)) (p (f d b) (f c a)) i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def Model.idCheck (m : Model) (r : V) (q : JRow) : Bool :=
  let (a,b,c,d,i) := q
  decide (a < b ∧ b < c ∧ c < d ∧ d < (m.blocks r).length ∧
          m.free = false ∧ i < labels.length) && m.tagCheck r a b c d i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def Tables : List Model := [
  .c18_1673,.c18_2498,.c18_2527,.c18_2528,.c18_2587,.c18_2588,
  .c18_4701,.c18_5241,.c18_5243,.c18_5253,.c18_6056,.c18_8302,
  .c18_9099,.c18_9772,.c19_238,.c19_488,.c19_491]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem Model.inTables (m : Model) : m ∈ Tables := by
  cases m <;> simp [Tables]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def idChecks := Tables.all fun m => (List.finRange 12).all fun r =>
  (m.ids r).all (m.idCheck r)

variable {i : Nat}
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {t u : K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem Jcheck_sound {M N D : Z} {X Y L : K}
    (hv : P5.Valid M t) (ht : t ≠ 0) (hl : L ≠ 0)
    (hex : eval t N = L*X) (hey : eval t D = L*Y)
    (hn : (X*Y*(X-Y))^2 ≠ 0) (h : Jcheck M N D i = true) :
    hasTag (label i) (jratio X Y) := by
  have q : (X^2-X*Y+Y^2)^3 = jratio X Y * (X*Y*(X-Y))^2 :=
    (Lean.Grind.Field.div_mul_cancel hn).symm
  unfold Jcheck at h
  apply checkTag_sound hv ht _ _ h
  · simp only [eval_pow hv,eval_mul hv,eval_sub,hex,hey]
    grind
  · simp only [eval_pow hv,eval_mul hv,eval_sub,eval_add,hex,hey]
    grind

end Circles.Space.Retained
end

-- compatRawDD
section
/- Kernel-only module generated by compat_extract.py. -/
/- SPDX-License-Identifier: MIT -/

namespace Circles.Space.Retained.DD
open Lean.Grind Classify.Twelve P5


variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {m : Model} {r : V} {t : K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem numeric (ht : m.admissible t) (hf : m.free = false) (r : V) (a b c d : Nat) :
    let p := atFour (m,r) a b c d
    let v := m.arg t
    let g := m.br r t
    (eval v p.1,eval v p.2) =
      (m.factor^6 * (g d a * g c b),m.factor^6 * (g d b * g c a)) := by
  have hv := (Model.valid_arg ht.1 hf).1
  simp only [atFour,eval_mul hv,Model.eval_br ht.1 hf ht.2.2,Prod.mk.injEq]
  grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem ratioScale {x y p q l r k : K} (hl : l ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0)
    (hx : x = k*p) (hy : y = k*q) :
    ∃ f : K, f ≠ 0 ∧ l^6*x = f*(r^6*p) ∧ l^6*y = f*(r^6*q) := by
  have a : r^6 ≠ 0 := by grind
  have e : (l^6*k/r^6)*r^6 = l^6*k := Lean.Grind.Field.div_mul_cancel a
  exact ⟨l^6*k/r^6, by grind, by grind, by grind⟩

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem inputs (hc : Reduction.Compatible H) (hl : T.left.m.free = false)
    (hr : T.right.m.free = false) :
    Inputs K (FD.left T) (FD.right T) H.sigma T.left.param T.right.param := by
  obtain ⟨vA,ha⟩ := Model.valid_arg T.left.allowed.1 hl
  obtain ⟨vB,hb⟩ := Model.valid_arg T.right.allowed.1 hr
  refine ⟨vA,vB,ha,hb,?_⟩
  intro a b c d ab bc cd hd
  let A : T.left.Slot := ⟨a,by unfold FD.left at hd; dsimp at hd; omega⟩
  let B : T.left.Slot := ⟨b,by unfold FD.left at hd; dsimp at hd; omega⟩
  let C : T.left.Slot := ⟨c,by unfold FD.left at hd; dsimp at hd; omega⟩
  let D : T.left.Slot := ⟨d,hd⟩
  obtain ⟨k,hk,hx,hy⟩ := hc.projective.sameXY B A C D
  have el := numeric T.left.allowed hl T.left.root a b c d
  have er := numeric T.right.allowed hr T.right.root
    (H.perm A).val (H.perm B).val (H.perm C).val (H.perm D).val
  have idx (p : T.left.Slot) : ix H.sigma p.val = (H.perm p).val := by
    rw [ix,H.sigma_at]; rfl
  simp only [Prod.mk.injEq] at el er
  unfold permFour rel
  rw [show ix H.sigma a = _ from idx A, show ix H.sigma b = _ from idx B,
      show ix H.sigma c = _ from idx C, show ix H.sigma d = _ from idx D]
  unfold FD.left FD.right
  dsimp only
  rw [el.1,el.2,er.1,er.2]
  exact ratioScale (T.left.m.factor_ne (K:=K)) (T.right.m.factor_ne (K:=K)) hk hx hy

end Circles.Space.Retained.DD
end

-- compatDDBatch
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained.DD

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
def portion (a k : Nat) : Bool :=
  allChecked ((candidates.drop a).take k) ((instructions.drop a).take k)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem chain {A B : List Case} {C D : List Witness}
    (h : allChecked A C = true) (h' : allChecked B D = true) :
    allChecked (A++B) (C++D) = true := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => exact h'
    | cons x xs => contradiction
  | cons x xs ih =>
    cases C with
    | nil => contradiction
    | cons y ys =>
      rw [allChecked,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,allChecked,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem join {a k n : Nat} (h : portion a k = true) (h' : portion (a+k) n = true) :
    portion a (k+n) = true := by
  unfold portion at *
  rw [List.take_add,List.take_add,List.drop_drop,List.drop_drop]
  exact chain h h'

end Circles.Space.Retained.DD
end

-- compatDDKernel
section
namespace Circles.Space.Retained.DD

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem t0 : portion 0 2 = true := by decide +kernel
  private theorem t2 : portion 2 2 = true := by decide +kernel
  private theorem t4 : portion 4 2 = true := by decide +kernel
  private theorem t6 : portion 6 2 = true := by decide +kernel
  private theorem t8 : portion 8 2 = true := by decide +kernel
  private theorem t10 : portion 10 2 = true := by decide +kernel
  private theorem t12 : portion 12 2 = true := by decide +kernel
  private theorem t14 : portion 14 1 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem rechecked : allChecked candidates instructions = true := by
  have h : portion 0 15 = true :=
    (join (a:=0) (k:=8) (n:=7) (join (a:=0) (k:=4) (n:=4) (join (a:=0) (k:=2) (n:=2) t0 t2) (join (a:=4) (k:=2) (n:=2) t4 t6)) (join (a:=8) (k:=4) (n:=3) (join (a:=8) (k:=2) (n:=2) t8 t10) (join (a:=12) (k:=2) (n:=1) t12 t14)))
  unfold portion at h
  rw [List.drop_zero,List.drop_zero,List.take_of_length_le (by decide +kernel : candidates.length ≤ 15),
      List.take_of_length_le (by decide +kernel : instructions.length ≤ 15)] at h
  exact h
end Circles.Space.Retained.DD
end

-- compatIdBase
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained.KId
open Classify.Twelve

set_option maxRecDepth 24000 in
def part (m : Model) (r : V) (i n : Nat) :=
  (((m.ids r).drop i).take n).all (m.idCheck r)

set_option maxRecDepth 24000 in
def chart (m : Model) := (List.finRange 12).all fun r =>
  (m.ids r).all (m.idCheck r)

set_option maxRecDepth 24000 in
theorem cat {m : Model} {r : V} {i k l : Nat}
    (h : part m r i k = true) (h' : part m r (i+k) l = true) :
    part m r i (k+l) = true := by
  unfold part at *
  rw [List.take_add,List.drop_drop,List.all_append,h,h']
  rfl

set_option maxRecDepth 24000 in
theorem row {m : Model} {r : V} {n : Nat} (h : part m r 0 n = true)
    (hn : (m.ids r).length ≤ n) : (m.ids r).all (m.idCheck r) = true := by
  unfold part at h
  rw [List.drop_zero,List.take_of_length_le hn] at h
  exact h

set_option maxRecDepth 24000 in
theorem slots : List.finRange 12 = [0,1,2,3,4,5,6,7,8,9,10,11] := by decide +kernel

end Circles.Space.Retained.KId
end

-- compatIdRun18_1673
section
namespace Circles.Space.Retained.KId

theorem h18_1673 : chart .c18_1673 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_2498
section
namespace Circles.Space.Retained.KId

theorem h18_2498 : chart .c18_2498 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_2527
section
namespace Circles.Space.Retained.KId

theorem h18_2527 : chart .c18_2527 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_2528
section
namespace Circles.Space.Retained.KId

theorem h18_2528 : chart .c18_2528 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_2587
section
namespace Circles.Space.Retained.KId

theorem h18_2587 : chart .c18_2587 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_2588
section
namespace Circles.Space.Retained.KId

theorem h18_2588 : chart .c18_2588 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_4701
section
namespace Circles.Space.Retained.KId

theorem h18_4701 : chart .c18_4701 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdPiece18_5241_5
section
/- SPDX-License-Identifier: MIT
   Generated by compat_ids.py. -/
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_5_p0_0 : part .c18_5241 0 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p0_4 : part .c18_5241 0 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p0_8 : part .c18_5241 0 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p0_12 : part .c18_5241 0 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_0 : (Model.c18_5241.ids 0).all (Model.c18_5241.idCheck 0) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_5_p0_0 compatIdPiece18_5241_5_p0_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5241_5_p0_8 compatIdPiece18_5241_5_p0_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_5_p1_0 : part .c18_5241 1 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p1_4 : part .c18_5241 1 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p1_8 : part .c18_5241 1 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p1_12 : part .c18_5241 1 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p1_16 : part .c18_5241 1 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p1_20 : part .c18_5241 1 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p1_24 : part .c18_5241 1 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p1_28 : part .c18_5241 1 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem compatIdPiece18_5241_5_p1_32 : part .c18_5241 1 32 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_1 : (Model.c18_5241.ids 1).all (Model.c18_5241.idCheck 1) = true :=
  row (cat (i:=0) (k:=16) (l:=19) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_5_p1_0 compatIdPiece18_5241_5_p1_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5241_5_p1_8 compatIdPiece18_5241_5_p1_12)) (cat (i:=16) (k:=8) (l:=11) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5241_5_p1_16 compatIdPiece18_5241_5_p1_20) (cat (i:=24) (k:=4) (l:=7) compatIdPiece18_5241_5_p1_24 (cat (i:=28) (k:=4) (l:=3) compatIdPiece18_5241_5_p1_28 compatIdPiece18_5241_5_p1_32)))) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_5_p2_0 : part .c18_5241 2 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p2_4 : part .c18_5241 2 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p2_8 : part .c18_5241 2 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p2_12 : part .c18_5241 2 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_2 : (Model.c18_5241.ids 2).all (Model.c18_5241.idCheck 2) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_5_p2_0 compatIdPiece18_5241_5_p2_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5241_5_p2_8 compatIdPiece18_5241_5_p2_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_5_p3_0 : part .c18_5241 3 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p3_4 : part .c18_5241 3 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p3_8 : part .c18_5241 3 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p3_12 : part .c18_5241 3 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_3 : (Model.c18_5241.ids 3).all (Model.c18_5241.idCheck 3) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_5_p3_0 compatIdPiece18_5241_5_p3_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5241_5_p3_8 compatIdPiece18_5241_5_p3_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_5_p4_0 : part .c18_5241 4 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p4_4 : part .c18_5241 4 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p4_8 : part .c18_5241 4 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p4_12 : part .c18_5241 4 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_4 : (Model.c18_5241.ids 4).all (Model.c18_5241.idCheck 4) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_5_p4_0 compatIdPiece18_5241_5_p4_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5241_5_p4_8 compatIdPiece18_5241_5_p4_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_5_p5_0 : part .c18_5241 5 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p5_4 : part .c18_5241 5 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p5_8 : part .c18_5241 5 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_5_p5_12 : part .c18_5241 5 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_5 : (Model.c18_5241.ids 5).all (Model.c18_5241.idCheck 5) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_5_p5_0 compatIdPiece18_5241_5_p5_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5241_5_p5_8 compatIdPiece18_5241_5_p5_12)) (by decide +kernel)

end Circles.Space.Retained.KId
end

-- compatIdPiece18_5241_9
section
/- SPDX-License-Identifier: MIT
   Generated by compat_ids.py. -/
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_9_p6_0 : part .c18_5241 6 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p6_4 : part .c18_5241 6 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p6_8 : part .c18_5241 6 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p6_12 : part .c18_5241 6 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_6 : (Model.c18_5241.ids 6).all (Model.c18_5241.idCheck 6) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_9_p6_0 compatIdPiece18_5241_9_p6_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5241_9_p6_8 compatIdPiece18_5241_9_p6_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_9_p7_0 : part .c18_5241 7 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p7_4 : part .c18_5241 7 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p7_8 : part .c18_5241 7 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p7_12 : part .c18_5241 7 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_7 : (Model.c18_5241.ids 7).all (Model.c18_5241.idCheck 7) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_9_p7_0 compatIdPiece18_5241_9_p7_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5241_9_p7_8 compatIdPiece18_5241_9_p7_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_9_p8_0 : part .c18_5241 8 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p8_4 : part .c18_5241 8 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p8_8 : part .c18_5241 8 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p8_12 : part .c18_5241 8 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p8_16 : part .c18_5241 8 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p8_20 : part .c18_5241 8 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p8_24 : part .c18_5241 8 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p8_28 : part .c18_5241 8 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem compatIdPiece18_5241_9_p8_32 : part .c18_5241 8 32 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_8 : (Model.c18_5241.ids 8).all (Model.c18_5241.idCheck 8) = true :=
  row (cat (i:=0) (k:=16) (l:=19) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_9_p8_0 compatIdPiece18_5241_9_p8_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5241_9_p8_8 compatIdPiece18_5241_9_p8_12)) (cat (i:=16) (k:=8) (l:=11) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5241_9_p8_16 compatIdPiece18_5241_9_p8_20) (cat (i:=24) (k:=4) (l:=7) compatIdPiece18_5241_9_p8_24 (cat (i:=28) (k:=4) (l:=3) compatIdPiece18_5241_9_p8_28 compatIdPiece18_5241_9_p8_32)))) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_9_p9_0 : part .c18_5241 9 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p9_4 : part .c18_5241 9 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p9_8 : part .c18_5241 9 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p9_12 : part .c18_5241 9 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p9_16 : part .c18_5241 9 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p9_20 : part .c18_5241 9 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p9_24 : part .c18_5241 9 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_9_p9_28 : part .c18_5241 9 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem compatIdPiece18_5241_9_p9_32 : part .c18_5241 9 32 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_9 : (Model.c18_5241.ids 9).all (Model.c18_5241.idCheck 9) = true :=
  row (cat (i:=0) (k:=16) (l:=19) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_9_p9_0 compatIdPiece18_5241_9_p9_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5241_9_p9_8 compatIdPiece18_5241_9_p9_12)) (cat (i:=16) (k:=8) (l:=11) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5241_9_p9_16 compatIdPiece18_5241_9_p9_20) (cat (i:=24) (k:=4) (l:=7) compatIdPiece18_5241_9_p9_24 (cat (i:=28) (k:=4) (l:=3) compatIdPiece18_5241_9_p9_28 compatIdPiece18_5241_9_p9_32)))) (by decide +kernel)

end Circles.Space.Retained.KId
end

-- compatIdPiece18_5241_11
section
/- SPDX-License-Identifier: MIT
   Generated by compat_ids.py. -/
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_11_p10_0 : part .c18_5241 10 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p10_4 : part .c18_5241 10 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p10_8 : part .c18_5241 10 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p10_12 : part .c18_5241 10 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p10_16 : part .c18_5241 10 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p10_20 : part .c18_5241 10 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p10_24 : part .c18_5241 10 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p10_28 : part .c18_5241 10 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem compatIdPiece18_5241_11_p10_32 : part .c18_5241 10 32 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_10 : (Model.c18_5241.ids 10).all (Model.c18_5241.idCheck 10) = true :=
  row (cat (i:=0) (k:=16) (l:=19) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_11_p10_0 compatIdPiece18_5241_11_p10_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5241_11_p10_8 compatIdPiece18_5241_11_p10_12)) (cat (i:=16) (k:=8) (l:=11) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5241_11_p10_16 compatIdPiece18_5241_11_p10_20) (cat (i:=24) (k:=4) (l:=7) compatIdPiece18_5241_11_p10_24 (cat (i:=28) (k:=4) (l:=3) compatIdPiece18_5241_11_p10_28 compatIdPiece18_5241_11_p10_32)))) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_11_p11_0 : part .c18_5241 11 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_4 : part .c18_5241 11 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_8 : part .c18_5241 11 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_12 : part .c18_5241 11 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_16 : part .c18_5241 11 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_20 : part .c18_5241 11 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_24 : part .c18_5241 11 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_28 : part .c18_5241 11 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_11_p11_32 : part .c18_5241 11 32 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_36 : part .c18_5241 11 36 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_40 : part .c18_5241 11 40 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_44 : part .c18_5241 11 44 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_48 : part .c18_5241 11 48 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_52 : part .c18_5241 11 52 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_56 : part .c18_5241 11 56 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_60 : part .c18_5241 11 60 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5241_11_p11_64 : part .c18_5241 11 64 4 = true := by decide +kernel
  private theorem compatIdPiece18_5241_11_p11_68 : part .c18_5241 11 68 2 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5241_11 : (Model.c18_5241.ids 11).all (Model.c18_5241.idCheck 11) = true :=
  row (cat (i:=0) (k:=36) (l:=34) (cat (i:=0) (k:=16) (l:=20) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5241_11_p11_0 compatIdPiece18_5241_11_p11_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5241_11_p11_8 compatIdPiece18_5241_11_p11_12)) (cat (i:=16) (k:=8) (l:=12) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5241_11_p11_16 compatIdPiece18_5241_11_p11_20) (cat (i:=24) (k:=4) (l:=8) compatIdPiece18_5241_11_p11_24 (cat (i:=28) (k:=4) (l:=4) compatIdPiece18_5241_11_p11_28 compatIdPiece18_5241_11_p11_32)))) (cat (i:=36) (k:=16) (l:=18) (cat (i:=36) (k:=8) (l:=8) (cat (i:=36) (k:=4) (l:=4) compatIdPiece18_5241_11_p11_36 compatIdPiece18_5241_11_p11_40) (cat (i:=44) (k:=4) (l:=4) compatIdPiece18_5241_11_p11_44 compatIdPiece18_5241_11_p11_48)) (cat (i:=52) (k:=8) (l:=10) (cat (i:=52) (k:=4) (l:=4) compatIdPiece18_5241_11_p11_52 compatIdPiece18_5241_11_p11_56) (cat (i:=60) (k:=4) (l:=6) compatIdPiece18_5241_11_p11_60 (cat (i:=64) (k:=4) (l:=2) compatIdPiece18_5241_11_p11_64 compatIdPiece18_5241_11_p11_68))))) (by decide +kernel)

end Circles.Space.Retained.KId
end

-- compatIdRun18_5241
section
/- SPDX-License-Identifier: MIT
   Generated by compat_ids.py. -/
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem h18_5241 : chart .c18_5241 = true := by
  rw [chart,slots]
  simp only [List.all_cons,Bool.and_eq_true,List.all_nil]
  exact ⟨r18_5241_0,r18_5241_1,r18_5241_2,r18_5241_3,r18_5241_4,r18_5241_5,r18_5241_6,r18_5241_7,r18_5241_8,r18_5241_9,r18_5241_10,r18_5241_11,True.intro⟩

end Circles.Space.Retained.KId
end

-- compatIdPiece18_5243_5
section
/- SPDX-License-Identifier: MIT
   Generated by compat_ids.py. -/
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_5_p0_0 : part .c18_5243 0 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p0_4 : part .c18_5243 0 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p0_8 : part .c18_5243 0 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p0_12 : part .c18_5243 0 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_0 : (Model.c18_5243.ids 0).all (Model.c18_5243.idCheck 0) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_5_p0_0 compatIdPiece18_5243_5_p0_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5243_5_p0_8 compatIdPiece18_5243_5_p0_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_5_p1_0 : part .c18_5243 1 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p1_4 : part .c18_5243 1 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p1_8 : part .c18_5243 1 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p1_12 : part .c18_5243 1 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p1_16 : part .c18_5243 1 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p1_20 : part .c18_5243 1 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p1_24 : part .c18_5243 1 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p1_28 : part .c18_5243 1 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem compatIdPiece18_5243_5_p1_32 : part .c18_5243 1 32 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_1 : (Model.c18_5243.ids 1).all (Model.c18_5243.idCheck 1) = true :=
  row (cat (i:=0) (k:=16) (l:=19) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_5_p1_0 compatIdPiece18_5243_5_p1_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5243_5_p1_8 compatIdPiece18_5243_5_p1_12)) (cat (i:=16) (k:=8) (l:=11) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5243_5_p1_16 compatIdPiece18_5243_5_p1_20) (cat (i:=24) (k:=4) (l:=7) compatIdPiece18_5243_5_p1_24 (cat (i:=28) (k:=4) (l:=3) compatIdPiece18_5243_5_p1_28 compatIdPiece18_5243_5_p1_32)))) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_5_p2_0 : part .c18_5243 2 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p2_4 : part .c18_5243 2 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p2_8 : part .c18_5243 2 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p2_12 : part .c18_5243 2 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_2 : (Model.c18_5243.ids 2).all (Model.c18_5243.idCheck 2) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_5_p2_0 compatIdPiece18_5243_5_p2_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5243_5_p2_8 compatIdPiece18_5243_5_p2_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_5_p3_0 : part .c18_5243 3 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p3_4 : part .c18_5243 3 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p3_8 : part .c18_5243 3 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p3_12 : part .c18_5243 3 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_3 : (Model.c18_5243.ids 3).all (Model.c18_5243.idCheck 3) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_5_p3_0 compatIdPiece18_5243_5_p3_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5243_5_p3_8 compatIdPiece18_5243_5_p3_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_5_p4_0 : part .c18_5243 4 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p4_4 : part .c18_5243 4 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p4_8 : part .c18_5243 4 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p4_12 : part .c18_5243 4 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_4 : (Model.c18_5243.ids 4).all (Model.c18_5243.idCheck 4) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_5_p4_0 compatIdPiece18_5243_5_p4_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5243_5_p4_8 compatIdPiece18_5243_5_p4_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_5_p5_0 : part .c18_5243 5 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p5_4 : part .c18_5243 5 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p5_8 : part .c18_5243 5 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_5_p5_12 : part .c18_5243 5 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_5 : (Model.c18_5243.ids 5).all (Model.c18_5243.idCheck 5) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_5_p5_0 compatIdPiece18_5243_5_p5_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5243_5_p5_8 compatIdPiece18_5243_5_p5_12)) (by decide +kernel)

end Circles.Space.Retained.KId
end

-- compatIdPiece18_5243_9
section
/- SPDX-License-Identifier: MIT
   Generated by compat_ids.py. -/
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_9_p6_0 : part .c18_5243 6 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p6_4 : part .c18_5243 6 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p6_8 : part .c18_5243 6 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p6_12 : part .c18_5243 6 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_6 : (Model.c18_5243.ids 6).all (Model.c18_5243.idCheck 6) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_9_p6_0 compatIdPiece18_5243_9_p6_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5243_9_p6_8 compatIdPiece18_5243_9_p6_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_9_p7_0 : part .c18_5243 7 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p7_4 : part .c18_5243 7 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p7_8 : part .c18_5243 7 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p7_12 : part .c18_5243 7 12 3 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_7 : (Model.c18_5243.ids 7).all (Model.c18_5243.idCheck 7) = true :=
  row (cat (i:=0) (k:=8) (l:=7) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_9_p7_0 compatIdPiece18_5243_9_p7_4) (cat (i:=8) (k:=4) (l:=3) compatIdPiece18_5243_9_p7_8 compatIdPiece18_5243_9_p7_12)) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_9_p8_0 : part .c18_5243 8 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p8_4 : part .c18_5243 8 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p8_8 : part .c18_5243 8 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p8_12 : part .c18_5243 8 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p8_16 : part .c18_5243 8 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p8_20 : part .c18_5243 8 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p8_24 : part .c18_5243 8 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p8_28 : part .c18_5243 8 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem compatIdPiece18_5243_9_p8_32 : part .c18_5243 8 32 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_8 : (Model.c18_5243.ids 8).all (Model.c18_5243.idCheck 8) = true :=
  row (cat (i:=0) (k:=16) (l:=19) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_9_p8_0 compatIdPiece18_5243_9_p8_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5243_9_p8_8 compatIdPiece18_5243_9_p8_12)) (cat (i:=16) (k:=8) (l:=11) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5243_9_p8_16 compatIdPiece18_5243_9_p8_20) (cat (i:=24) (k:=4) (l:=7) compatIdPiece18_5243_9_p8_24 (cat (i:=28) (k:=4) (l:=3) compatIdPiece18_5243_9_p8_28 compatIdPiece18_5243_9_p8_32)))) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_9_p9_0 : part .c18_5243 9 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p9_4 : part .c18_5243 9 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p9_8 : part .c18_5243 9 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p9_12 : part .c18_5243 9 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p9_16 : part .c18_5243 9 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p9_20 : part .c18_5243 9 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p9_24 : part .c18_5243 9 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_9_p9_28 : part .c18_5243 9 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem compatIdPiece18_5243_9_p9_32 : part .c18_5243 9 32 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_9 : (Model.c18_5243.ids 9).all (Model.c18_5243.idCheck 9) = true :=
  row (cat (i:=0) (k:=16) (l:=19) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_9_p9_0 compatIdPiece18_5243_9_p9_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5243_9_p9_8 compatIdPiece18_5243_9_p9_12)) (cat (i:=16) (k:=8) (l:=11) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5243_9_p9_16 compatIdPiece18_5243_9_p9_20) (cat (i:=24) (k:=4) (l:=7) compatIdPiece18_5243_9_p9_24 (cat (i:=28) (k:=4) (l:=3) compatIdPiece18_5243_9_p9_28 compatIdPiece18_5243_9_p9_32)))) (by decide +kernel)

end Circles.Space.Retained.KId
end

-- compatIdPiece18_5243_11
section
/- SPDX-License-Identifier: MIT
   Generated by compat_ids.py. -/
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_11_p10_0 : part .c18_5243 10 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p10_4 : part .c18_5243 10 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p10_8 : part .c18_5243 10 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p10_12 : part .c18_5243 10 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p10_16 : part .c18_5243 10 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p10_20 : part .c18_5243 10 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p10_24 : part .c18_5243 10 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p10_28 : part .c18_5243 10 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem compatIdPiece18_5243_11_p10_32 : part .c18_5243 10 32 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_10 : (Model.c18_5243.ids 10).all (Model.c18_5243.idCheck 10) = true :=
  row (cat (i:=0) (k:=16) (l:=19) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_11_p10_0 compatIdPiece18_5243_11_p10_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5243_11_p10_8 compatIdPiece18_5243_11_p10_12)) (cat (i:=16) (k:=8) (l:=11) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5243_11_p10_16 compatIdPiece18_5243_11_p10_20) (cat (i:=24) (k:=4) (l:=7) compatIdPiece18_5243_11_p10_24 (cat (i:=28) (k:=4) (l:=3) compatIdPiece18_5243_11_p10_28 compatIdPiece18_5243_11_p10_32)))) (by decide +kernel)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_11_p11_0 : part .c18_5243 11 0 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_4 : part .c18_5243 11 4 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_8 : part .c18_5243 11 8 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_12 : part .c18_5243 11 12 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_16 : part .c18_5243 11 16 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_20 : part .c18_5243 11 20 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_24 : part .c18_5243 11 24 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_28 : part .c18_5243 11 28 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_11_p11_32 : part .c18_5243 11 32 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_36 : part .c18_5243 11 36 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_40 : part .c18_5243 11 40 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_44 : part .c18_5243 11 44 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_48 : part .c18_5243 11 48 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_52 : part .c18_5243 11 52 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_56 : part .c18_5243 11 56 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_60 : part .c18_5243 11 60 4 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem compatIdPiece18_5243_11_p11_64 : part .c18_5243 11 64 4 = true := by decide +kernel
  private theorem compatIdPiece18_5243_11_p11_68 : part .c18_5243 11 68 2 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem r18_5243_11 : (Model.c18_5243.ids 11).all (Model.c18_5243.idCheck 11) = true :=
  row (cat (i:=0) (k:=36) (l:=34) (cat (i:=0) (k:=16) (l:=20) (cat (i:=0) (k:=8) (l:=8) (cat (i:=0) (k:=4) (l:=4) compatIdPiece18_5243_11_p11_0 compatIdPiece18_5243_11_p11_4) (cat (i:=8) (k:=4) (l:=4) compatIdPiece18_5243_11_p11_8 compatIdPiece18_5243_11_p11_12)) (cat (i:=16) (k:=8) (l:=12) (cat (i:=16) (k:=4) (l:=4) compatIdPiece18_5243_11_p11_16 compatIdPiece18_5243_11_p11_20) (cat (i:=24) (k:=4) (l:=8) compatIdPiece18_5243_11_p11_24 (cat (i:=28) (k:=4) (l:=4) compatIdPiece18_5243_11_p11_28 compatIdPiece18_5243_11_p11_32)))) (cat (i:=36) (k:=16) (l:=18) (cat (i:=36) (k:=8) (l:=8) (cat (i:=36) (k:=4) (l:=4) compatIdPiece18_5243_11_p11_36 compatIdPiece18_5243_11_p11_40) (cat (i:=44) (k:=4) (l:=4) compatIdPiece18_5243_11_p11_44 compatIdPiece18_5243_11_p11_48)) (cat (i:=52) (k:=8) (l:=10) (cat (i:=52) (k:=4) (l:=4) compatIdPiece18_5243_11_p11_52 compatIdPiece18_5243_11_p11_56) (cat (i:=60) (k:=4) (l:=6) compatIdPiece18_5243_11_p11_60 (cat (i:=64) (k:=4) (l:=2) compatIdPiece18_5243_11_p11_64 compatIdPiece18_5243_11_p11_68))))) (by decide +kernel)

end Circles.Space.Retained.KId
end

-- compatIdRun18_5243
section
/- SPDX-License-Identifier: MIT
   Generated by compat_ids.py. -/
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem h18_5243 : chart .c18_5243 = true := by
  rw [chart,slots]
  simp only [List.all_cons,Bool.and_eq_true,List.all_nil]
  exact ⟨r18_5243_0,r18_5243_1,r18_5243_2,r18_5243_3,r18_5243_4,r18_5243_5,r18_5243_6,r18_5243_7,r18_5243_8,r18_5243_9,r18_5243_10,r18_5243_11,True.intro⟩

end Circles.Space.Retained.KId
end

-- compatIdRun18_5253
section
namespace Circles.Space.Retained.KId

theorem h18_5253 : chart .c18_5253 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_6056
section
namespace Circles.Space.Retained.KId

theorem h18_6056 : chart .c18_6056 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_8302
section
namespace Circles.Space.Retained.KId

theorem h18_8302 : chart .c18_8302 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_9099
section
namespace Circles.Space.Retained.KId

theorem h18_9099 : chart .c18_9099 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun18_9772
section
namespace Circles.Space.Retained.KId

theorem h18_9772 : chart .c18_9772 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun19_238
section
namespace Circles.Space.Retained.KId

theorem h19_238 : chart .c19_238 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun19_488
section
namespace Circles.Space.Retained.KId

theorem h19_488 : chart .c19_488 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdRun19_491
section
namespace Circles.Space.Retained.KId

theorem h19_491 : chart .c19_491 = true := by decide +kernel
end Circles.Space.Retained.KId
end

-- compatIdKernel
section
/- SPDX-License-Identifier: MIT
   Generated by compat_ids.py. -/
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem checked : idChecks = true := by
  change Tables.all chart = true
  simp only [Tables,List.all_cons,Bool.and_eq_true,List.all_nil]
  exact ⟨h18_1673,h18_2498,h18_2527,h18_2528,h18_2587,h18_2588,h18_4701,h18_5241,h18_5243,h18_5253,h18_6056,h18_8302,h18_9099,h18_9772,h19_238,h19_488,h19_491,True.intro⟩

end Circles.Space.Retained.KId
end

-- compatTagBase
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.P5.KTag
open Lean.Grind
set_option synthInstance.maxSize 4096 in
local instance ddCast_compatTagBase {A : Type} [Lean.Grind.Ring A] : IntCast A := Lean.Grind.Ring.intCast

/- At t = A z this evaluates to A^5 times q(B z). -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def translated (A B : Int) (q : Z) : Z :=
  (A^5*q.1,A^4*B*q.2.1,A^3*B^2*q.2.2.1,
   A^2*B^3*q.2.2.2.1,A*B^4*q.2.2.2.2)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def delta (a b : Tag) : Z :=
  sub (scale (b.2^5) a.1) (translated a.2 b.2 b.1)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def clear (a b : Tag) := nonzero a.1 (delta a b)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def part (i j n : Nat) :=
  ((List.range i).drop j |>.take n).all fun k => decide (tagGroup i = tagGroup k) || clear (label i) (label k)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def across (i : Nat) :=
  (List.range i).all fun k => decide (tagGroup i = tagGroup k) || clear (label i) (label k)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def portion (a n : Nat) := ((indices.drop a).take n).all across

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem cat {i j k l : Nat} (h : part i j k = true) (h' : part i (j+k) l = true) :
    part i j (k+l) = true := by
  unfold part at *
  rw [List.take_add,List.drop_drop,List.all_append,h,h']
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem row {i : Nat} (h : part i 0 i = true) : across i = true := by
  unfold part at h
  rw [List.drop_zero,List.take_of_length_le (by simp)] at h
  exact h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem single {i : Nat} (h : across i = true) : portion i 1 = true := by
  unfold portion
  rw [List.all_eq_true]
  intro j hj
  have hm : j = i := by
    unfold indices at hj
    have he := List.mem_iff_getElem.mp hj
    obtain ⟨k,hk,rfl⟩ := he
    have z : k = 0 := by simp at hk; omega
    simp [List.getElem_take,List.getElem_drop,List.getElem_range,z]
  exact hm ▸ h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem join {i k l : Nat} (h : portion i k = true) (h' : portion (i+k) l = true) :
    portion i (k+l) = true := by
  unfold portion at *
  rw [List.take_add,List.drop_drop,List.all_append,h,h']
  rfl

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {z : K}

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
omit [Lean.Grind.IsCharP K 0] in
theorem evaluation (A B : Int) (q : Z) (z : K) :
    eval ((Int.cast A : K)*z) (translated A B q) =
      (Int.cast A : K)^5 * eval ((Int.cast B : K)*z) q := by
  simp only [eval,translated]
  grind

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem impossible {a b : Tag} (h : clear a b = true)
    (ha : hasTag a z) (hb : hasTag b z) : False := by
  apply nonzero_sound ha.1 ha.2 h
  rw [delta,eval_sub,eval_scale,evaluation,← ha.1,← hb.1]
  grind

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem different (h : indices.all across = true) {i j : Nat} (hi : i < labels.length)
    (hj : j < i) (ne : tagGroup i ≠ tagGroup j) (ha : hasTag (label i) z) (hb : hasTag (label j) z) : False := by
  have hi' := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have g := List.all_eq_true.mp hi' j (List.mem_range.mpr hj)
  rcases Bool.or_eq_true_iff.mp g with same|clear
  · exact ne (of_decide_eq_true same)
  · exact impossible clear ha hb

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem unique (h : indices.all across = true) {i j : Nat}
    (hi : i < labels.length) (hj : j < labels.length)
    (ha : hasTag (label i) z) (hb : hasTag (label j) z) : tagGroup i = tagGroup j := by
  by_cases ne : tagGroup i = tagGroup j
  · exact ne
  rcases Nat.lt_trichotomy i j with hlt|eq|hgt
  · exact (different h hj hlt (Ne.symm ne) hb ha).elim
  · exact congrArg tagGroup eq
  · exact (different h hi hgt ne ha hb).elim

end Circles.P5.KTag
end

-- compatTagKernel
section
namespace Circles.P5.KTag

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem r0 : across 0 = true := by decide +kernel
  private theorem p1_0 : part 1 0 1 = true := by decide +kernel
end
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r1 : across 1 = true := row p1_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p2_0 : part 2 0 2 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r2 : across 2 = true := row p2_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p3_0 : part 3 0 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r3 : across 3 = true := row p3_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p4_0 : part 4 0 4 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r4 : across 4 = true := row p4_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p5_0 : part 5 0 5 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r5 : across 5 = true := row p5_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p6_0 : part 6 0 6 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r6 : across 6 = true := row p6_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p7_0 : part 7 0 7 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r7 : across 7 = true := row p7_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p8_0 : part 8 0 8 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r8 : across 8 = true := row p8_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p9_0 : part 9 0 9 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r9 : across 9 = true := row p9_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p10_0 : part 10 0 10 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r10 : across 10 = true := row p10_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p11_0 : part 11 0 11 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r11 : across 11 = true := row p11_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p12_0 : part 12 0 12 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r12 : across 12 = true := row p12_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p13_0 : part 13 0 13 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r13 : across 13 = true := row p13_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p14_0 : part 14 0 14 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r14 : across 14 = true := row p14_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p15_0 : part 15 0 15 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r15 : across 15 = true := row p15_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p16_0 : part 16 0 16 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r16 : across 16 = true := row p16_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p17_0 : part 17 0 17 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r17 : across 17 = true := row p17_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p18_0 : part 18 0 18 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r18 : across 18 = true := row p18_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p19_0 : part 19 0 19 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r19 : across 19 = true := row p19_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p20_0 : part 20 0 20 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r20 : across 20 = true := row p20_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p21_0 : part 21 0 21 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r21 : across 21 = true := row p21_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p22_0 : part 22 0 22 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r22 : across 22 = true := row p22_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p23_0 : part 23 0 23 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r23 : across 23 = true := row p23_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p24_0 : part 24 0 24 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r24 : across 24 = true := row p24_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p25_0 : part 25 0 25 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r25 : across 25 = true := row p25_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p26_0 : part 26 0 26 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r26 : across 26 = true := row p26_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p27_0 : part 27 0 27 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r27 : across 27 = true := row p27_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p28_0 : part 28 0 28 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r28 : across 28 = true := row p28_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p29_0 : part 29 0 29 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r29 : across 29 = true := row p29_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p30_0 : part 30 0 30 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r30 : across 30 = true := row p30_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p31_0 : part 31 0 31 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r31 : across 31 = true := row p31_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p32_0 : part 32 0 32 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r32 : across 32 = true := row p32_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p33_0 : part 33 0 33 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r33 : across 33 = true := row p33_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p34_0 : part 34 0 34 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r34 : across 34 = true := row p34_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p35_0 : part 35 0 35 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r35 : across 35 = true := row p35_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p36_0 : part 36 0 36 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r36 : across 36 = true := row p36_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem p37_0 : part 37 0 37 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem r37 : across 37 = true := row p37_0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem checked : indices.all across = true := by
  have h : portion 0 38 = true :=
    (join (i:=0) (k:=19) (l:=19) (join (i:=0) (k:=9) (l:=10) (join (i:=0) (k:=4) (l:=5) (join (i:=0) (k:=2) (l:=2) (join (i:=0) (k:=1) (l:=1) (single r0) (single r1)) (join (i:=2) (k:=1) (l:=1) (single r2) (single r3))) (join (i:=4) (k:=2) (l:=3) (join (i:=4) (k:=1) (l:=1) (single r4) (single r5)) (join (i:=6) (k:=1) (l:=2) (single r6) (join (i:=7) (k:=1) (l:=1) (single r7) (single r8))))) (join (i:=9) (k:=5) (l:=5) (join (i:=9) (k:=2) (l:=3) (join (i:=9) (k:=1) (l:=1) (single r9) (single r10)) (join (i:=11) (k:=1) (l:=2) (single r11) (join (i:=12) (k:=1) (l:=1) (single r12) (single r13)))) (join (i:=14) (k:=2) (l:=3) (join (i:=14) (k:=1) (l:=1) (single r14) (single r15)) (join (i:=16) (k:=1) (l:=2) (single r16) (join (i:=17) (k:=1) (l:=1) (single r17) (single r18)))))) (join (i:=19) (k:=9) (l:=10) (join (i:=19) (k:=4) (l:=5) (join (i:=19) (k:=2) (l:=2) (join (i:=19) (k:=1) (l:=1) (single r19) (single r20)) (join (i:=21) (k:=1) (l:=1) (single r21) (single r22))) (join (i:=23) (k:=2) (l:=3) (join (i:=23) (k:=1) (l:=1) (single r23) (single r24)) (join (i:=25) (k:=1) (l:=2) (single r25) (join (i:=26) (k:=1) (l:=1) (single r26) (single r27))))) (join (i:=28) (k:=5) (l:=5) (join (i:=28) (k:=2) (l:=3) (join (i:=28) (k:=1) (l:=1) (single r28) (single r29)) (join (i:=30) (k:=1) (l:=2) (single r30) (join (i:=31) (k:=1) (l:=1) (single r31) (single r32)))) (join (i:=33) (k:=2) (l:=3) (join (i:=33) (k:=1) (l:=1) (single r33) (single r34)) (join (i:=35) (k:=1) (l:=2) (single r35) (join (i:=36) (k:=1) (l:=1) (single r36) (single r37)))))))
  unfold portion at h
  rw [List.drop_zero,List.take_of_length_le (by decide +kernel : indices.length ≤ 38)] at h
  exact h
end Circles.P5.KTag
end

-- branch
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained.KDD
open Lean.Grind Classify.Twelve Circles.P5
variable {m n : Model} {r s : V} {a b c d e f g h i j : Nat}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem tagged (ok : idChecks = true) (hq : (a,b,c,d,i) ∈ m.ids r) :
    (a < b ∧ b < c ∧ c < d ∧ d < (m.blocks r).length ∧ m.free = false ∧ i < labels.length) ∧
    m.tagCheck r a b c d i = true := by
  unfold idChecks at ok
  have k := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok m m.inTables)
    r (List.mem_finRange r)) _ hq
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp k
  exact ⟨of_decide_eq_true p,q⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem valid (ok : idChecks = true) : IdBounds := by
  intro m r a b c d i hq
  obtain ⟨⟨ha,hb,hc,hd,_,_⟩,_⟩ := tagged ok hq
  exact ⟨ha,hb,hc,hd⟩

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {t u : K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def Unique (K : Type) [Lean.Grind.Field K] : Prop :=
  ∀ {i j : Nat} {z : K}, i < labels.length → j < labels.length →
    hasTag (label i) z → hasTag (label j) z → tagGroup i = tagGroup j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem tag_sound (ok : idChecks = true)
    (ht : m.admissible t) (hq : (a,b,c,d,i) ∈ m.ids r) :
    i < labels.length ∧ hasTag (label i) (m.jval r t a b c d) := by
  obtain ⟨⟨ha,hb,hc,hd,hf,hi⟩,ck⟩ := tagged ok hq
  let A : m.Dir r := ⟨a,by omega⟩
  let B : m.Dir r := ⟨b,by omega⟩
  let C : m.Dir r := ⟨c,by omega⟩
  let D : m.Dir r := ⟨d,hd⟩
  have distinct : [A,B,C,D].Nodup := by
    simp [A,B,C,D]; omega
  have hne := Model.jden m r t ht A B C D distinct
  obtain ⟨hv,hx⟩ := Model.valid_arg ht.1 hf
  have nf := Model.factor_ne (K:=K) m
  refine ⟨hi, Jcheck_sound (L:=(m.factor (K:=K))^6) hv hx (by grind) ?_ ?_ hne ck⟩
  all_goals
    rw [eval_mul hv, Model.eval_br ht.1 hf ht.2.2, Model.eval_br ht.1 hf ht.2.2]
    try dsimp only [A,B,C,D]
    grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sound (ok : idChecks = true) (apart : Unique K) : IdSound K := by
  intro m n r s t u a b c d e f g h i j hm hn ha hb eq
  obtain ⟨hi,h1⟩ := tag_sound ok hm ha
  obtain ⟨hj,h2⟩ := tag_sound ok hn hb
  rw [eq] at h1
  exact apart hi hj h1 h2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem branch_of (ok : idChecks = true) (apart : Unique K) : ∀ {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} (H : T.Pairing),
    Reduction.Compatible H → T.ordered →
    T.left.m.rank ∈ [10] → T.right.m.rank ∈ [10,11] → Validated dd H := by
  intro P i j T H hc ord hl hr
  have cand := Signature.search_result H hc ord hl hr (valid ok) (sound ok apart)
  rw [Signature.result] at cand
  have h := DD.inputs hc (Signature.chooseA _ hl).2 (Signature.chooseB _ hr).2
  obtain ⟨w,hw⟩ := DD.obtain_witness DD.rechecked cand
  rcases w with ⟨a,b,c,d,p⟩|ab
  · exact (h.none hw).elim
  · obtain ⟨row,mem,hA,hB,eq,u⟩ := h.some hw
    refine ⟨row,mem,hA,hB,?_,u⟩
    intro k
    rw [eq,H.sigma_at]

end Circles.Space.Retained.KDD


/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained.KDD
open Lean.Grind
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem branch {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] : ∀ {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} (H : T.Pairing),
    Reduction.Compatible H → T.ordered →
    T.left.m.rank ∈ [10] → T.right.m.rank ∈ [10,11] → Validated dd H := by
  apply branch_of KId.checked
  intro i j z hi hj ha hb
  exact P5.KTag.unique P5.KTag.checked hi hj ha hb

end Circles.Space.Retained.KDD
end

-- exactFFDefs.lean
section
/- SPDX-License-Identifier: MIT
  Standalone integer checker. No geometric modules are needed to replay its finite inputs. -/
namespace Circles.FreeFree
abbrev Z := List Int
def add : Z → Z → Z
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q
def scale (a : Int) (p : Z) : Z := p.map (fun b => a*b)
def sub (p q : Z) := add p (scale (-1) q)
def mul : Z → Z → Z
  | [],_ => []
  | a::p,q => add (scale a q) (0::mul p q)
def pow (p : Z) : Nat → Z
  | 0 => [1]
  | n+1 => mul (pow p n) p

def hom (u v : Z) : Z → Z
  | [] => []
  | a::p => add (scale a (pow v p.length)) (mul u (hom u v p))

def same (p q : Z) := (sub p q).all (· == 0)

abbrev Mark := Nat
abbrev Ratio := Z × Z

structure Data where
  mark : Mark
  bad : Z
  rays : List (List Z)
  coords : List Ratio

def Data.br (B : Data) (i j : Nat) := ((B.rays[i]?).getD [])[j]?.getD []
def Data.cr (A : Data) (i : Nat) := A.coords[i]?.getD ([],[])

def sample (B : Data) (s : List Nat) (i : Nat) : Ratio :=
  let j := fun k : Nat => s[k]?.getD 0
  (mul (B.br (j i) (j 0)) (B.br (j 2) (j 1)),
   mul (B.br (j i) (j 1)) (B.br (j 2) (j 0)))

structure Guess where
  r : Ratio
  factor : Z

def Guess.ok (q : Guess) (R : Ratio) :=
  same (mul q.factor q.r.1) R.1 && same (mul q.factor q.r.2) R.2

/- The pivot constraint is linear in the first parameter. -/
def checkPivot (L : Ratio) (q : Ratio) (c : Int) (U V : Z) : Bool :=
  match L with
  | ([a,b],[d,e]) =>
    c != 0 && a*e != b*d &&
    same (scale c U) (sub (scale d q.1) (scale a q.2)) &&
    same (scale c V) (sub (scale b q.2) (scale e q.1))
  | _ => false

structure Term where
  i : Nat
  data : Guess
  weight : Z

def Term.ok (A B : Data) (s : List Nat) (p : Term) : Bool :=
  3 ≤ p.i && p.i < s.length && p.data.ok (sample B s p.i) &&
    (A.cr p.i).1.length == (A.cr p.i).2.length

def Term.test (A : Data) (U V : Z) (p : Term) : Z :=
  let r := A.cr p.i
  sub (mul (hom U V r.1) p.data.r.2) (mul (hom U V r.2) p.data.r.1)

def combination (A : Data) (U V : Z) : List Term → Z
  | [] => []
  | p::ps => add (mul p.weight (p.test A U V)) (combination A U V ps)

structure Cert where
  U : Z
  V : Z
  g : Z
  pivot : Guess
  c : Int
  scalar : Int
  leftPow : Nat
  rightPow : Nat
  terms : List Term

def Cert.goal (e : Cert) (A B : Data) : Z :=
  mul (scale e.scalar e.g) (mul (pow B.bad e.rightPow)
    (pow (hom e.U e.V A.bad) e.leftPow))

def Cert.ok (A B : Data) (s : List Nat) (e : Cert) : Bool :=
  3 < s.length && e.pivot.ok (sample B s 3) &&
    checkPivot (A.cr 3) e.pivot.r e.c e.U e.V &&
    e.scalar != 0 && e.terms.all (Term.ok A B s) &&
    same (e.goal A B) (combination A e.U e.V e.terms)

end Circles.FreeFree
end

-- exactFFPoly.lean
section
/- SPDX-License-Identifier: MIT
  Univariate arithmetic for verifying the pairs of free models. -/
namespace Circles.FreeFree
open Lean.Grind Space Space.Retained


variable {K : Type} [Lean.Grind.Field K]

theorem eval_add (p q : Z) (t : K) :
    ev (add p q) t = ev p t + ev q t := by
  induction p generalizing q with
  | nil => rw [add,ev]; grind
  | cons a p ih =>
    cases q with
    | nil => simp only [add,ev]; grind
    | cons b q =>
      rw [add,ev,ev,ev,ih]
      grind

theorem eval_scale (a : Int) (q : Z) (t : K) :
    ev (scale a q) t = (@Int.cast K Lean.Grind.Ring.intCast a) * ev q t := by
  induction q with
  | nil => simp only [scale,List.map_nil,ev]; grind
  | cons b q ih =>
    change ev ((a*b)::scale a q) t = _
    rw [ev,ev,ih]
    grind

theorem eval_sub (p q : Z) (t : K) : ev (sub p q) t = ev p t - ev q t := by
  rw [sub,eval_add,eval_scale]
  grind

theorem eval_mul (p q : Z) (t : K) : ev (mul p q) t = ev p t * ev q t := by
  induction p with
  | nil => rw [mul,ev]; grind
  | cons a p ih =>
    rw [mul,eval_add,eval_scale,ev,ev,ih]
    grind

theorem eval_pow (p : Z) (n : Nat) (t : K) : ev (pow p n) t = (ev p t)^n := by
  induction n with
  | zero => simp only [pow,ev]; grind
  | succ n ih => rw [pow,eval_mul,ih,Lean.Grind.Semiring.pow_succ]

theorem eval_hom {u v : Z} {x y : K} (h : x * ev v y = ev u y) (p : Z) :
    ev v y * ev (hom u v p) y = (ev v y)^p.length * ev p x := by
  induction p with
  | nil => rw [hom,ev,ev]; grind
  | cons a p ih =>
    rw [hom,eval_add,eval_scale,eval_mul,eval_pow,List.length_cons,Lean.Grind.Semiring.pow_succ, ev]
    grind

theorem eval_zero {p : Z} (h : p.all (· == 0) = true) (t : K) : ev p t = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff,beq_iff_eq] at h
    rw [ev,h.1,ih h.2]; grind

theorem eval_same {p q : Z} (h : same p q = true) (t : K) : ev p t = ev q t := by
  have e := eval_zero (p:=sub p q) h t
  rw [eval_sub] at e
  grind

theorem pow_ne {x : K} (h : x ≠ 0) (k : Nat) : x^k ≠ 0 := by
  induction k with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; grind
  | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; grind

end Circles.FreeFree
end

-- searchRemain.lean
section
/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained
open Classify.Twelve

def hits (r : V) (q : Tri) : Bool := r == q.1 || r == q.2.1 || r == q.2.2

/- Number of exact projected triples on the opposite root. -/
def Model.joint (m : Model) (r : V) : Nat := (m.table.filter (hits r)).length

def Model.occupied (m : Model) (u v w : V) : Bool :=
  m.table.contains (sort3 u v w) ||
  (m.extra.contains u && m.extra.contains v && m.extra.contains w)

def forbidden (m n : Model) (sync : V → V) (u v w : V) : Bool :=
  m.occupied u v w || n.occupied (sync u) (sync v) (sync w)

def down (x : Idx) : V := Fin.ofNat 12 x.val

def avoid (z : Idx) (q : Block Idx) : Bool :=
  z != q.1 && z != q.2.1 && z != q.2.2.1 && z != q.2.2.2

/- Labels 0 through 11 are the first model's labels. The first center
    is 12 and the second center is the label r. -/
def remain (m n : Model) (r : V) (sync : V → V) (q : Block Idx) : Bool :=
  let a := down q.1
  let b := down q.2.1
  let c := down q.2.2.1
  let d := down q.2.2.2
  avoid 12 q && avoid r.castSucc q &&
    !(forbidden m n sync a b c) && !(forbidden m n sync a b d) &&
    !(forbidden m n sync a c d) && !(forbidden m n sync b c d)

end Circles.Space.Retained
end

-- TwoCentersData.lean
section
/- SPDX-License-Identifier: MIT
   Coordinates for checking determinants away from both centers.
   Polynomials are stored in increasing order, including the empty zero. -/

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained Classify.Twelve


abbrev Poly := List Int

structure Reduced where
  L : List (Space.Triple Poly)
  W : List Poly
  k : Int
  modulus : Poly

namespace Reduced
variable (D : Reduced)

def point (u v : V) : Vec Poly :=
  let p := D.L[u.val]?.getD ([],[],[])
  (p.1,p.2.1,p.2.2,D.W[v.val]?.getD [])

def rows (f : V → V) (u : Idx) : Vec Poly :=
  if h : u.val < 12 then
    let v : V := ⟨u.val,h⟩
    D.point v (f v)
  else ([],[],[],[])

def vect {A B : Type} (g : A → B) (p : Vec A) : Vec B :=
  (g p.1,g p.2.1,g p.2.2.1,g p.2.2.2)

def take5 (p : Poly) : P5.Z :=
  (p[0]?.getD 0,p[1]?.getD 0,p[2]?.getD 0,p[3]?.getD 0,p[4]?.getD 0)

def fixed : Bool := !D.modulus.isEmpty
def red : P5.Z := take5 (List.replicate (6 - D.modulus.length) 0 ++ D.modulus.map (fun n => -n))
def five (f : V → V) (u : Idx) : Vec P5.Z := vect take5 (D.rows f u)

variable {K : Type} [Lean.Grind.Field K]

def arg (y : K) : K := (@Int.cast K Lean.Grind.Ring.intCast D.k) * y
def out (y : K) (f : V → V) (u : Idx) : Vec K :=
  vect (fun p => ev p (D.arg y)) (D.rows f u)

end Reduced
end Circles.TwoCenters
end

namespace Circles.TwoCenters
open Classify.Twelve
open Space.Retained
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def positions : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,111,112,113,114,115,35,36,116,117,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,142,143,144,145,146,147,91,92,148,149,150,151,152,153,154,155,156,157,158,159,93,94,95,96,160,161,162,163,97,98,99,100,101,102,103,104,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,105,106,107,108,109,110,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def atPair (n : Nat) : MatchRow :=
  allMatches[positions[n]?.getD 0]?.getD ⟨(.c18_4701,0),(.c18_4701,0),[],[],[],[]⟩

end Circles.TwoCenters

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def MatchRow.Structure (e : MatchRow) : Prop :=
  e.a.2 ∈ e.a.1.roots ∧ e.b.2 ∈ e.b.1.roots ∧
  e.a.1.key e.a.2 ≤ e.b.1.key e.b.2 ∧
  e.sigma.length = (e.a.1.blocks e.a.2).length ∧
  e.sigma.length = (e.b.1.blocks e.b.2).length ∧
  e.sigma.Nodup ∧ (∀ x ∈ e.sigma, x < (e.b.1.blocks e.b.2).length) ∧
  e.sigma.map (fun x => (e.b.1.sizes e.b.2)[x]?.getD 0) = e.a.1.sizes e.a.2

set_option synthInstance.maxSize 4096 in
local instance (e : MatchRow) : Decidable e.Structure := by
  unfold MatchRow.Structure
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def MatchRow.check (e : MatchRow) : Bool := decide e.Structure

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
mutual
  private theorem ff_ok : ff.all MatchRow.check = true := by decide +kernel
  private theorem fd_ok : fd.all MatchRow.check = true := by decide +kernel
  private theorem dd_ok : dd.all MatchRow.check = true := by decide +kernel
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lengths : ff.length = 111 ∧ fd.length = 85 ∧ dd.length = 160 ∧ allMatches.length = 356 :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem MatchRow.structure_ok {e : MatchRow} (h : e ∈ allMatches) : e.Structure := by
  have t : allMatches.all MatchRow.check = true := by
    rw [allMatches,List.all_append,List.all_append,ff_ok,fd_ok,dd_ok]
    rfl
  exact of_decide_eq_true (List.all_eq_true.mp t e h)

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem MatchRow.same_sigma (he : e ∈ allMatches) (hv : e.Valid H) : e.sigma = H.sigma := by
  have eq := (MatchRow.structure_ok he).2.2.2.1
  rw [hv.1] at eq
  change e.sigma.length = (T.left.m.blocks T.left.root).length at eq
  have heq : H.sigma.length = (T.left.m.blocks T.left.root).length := by
    simp only [Twins.Pairing.sigma,List.length_map,List.length_finRange]
  apply List.ext_getElem?
  intro n
  by_cases h : n < (T.left.m.blocks T.left.root).length
  · exact (hv.2.2.1 ⟨n,h⟩).trans (H.sigma_at ⟨n,h⟩).symm
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
end Circles.Space.Retained
namespace Circles.Space.Retained.Sync
open Lean.Grind Classify.Twelve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def perms : Nat → List V → List (List V)
  | 0, _ => [[]]
  | n+1, L => L.flatMap fun x => (perms n (L.erase x)).map (x :: ·)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem perm_mem {X Y : List V} (h : X.Perm Y) : X ∈ perms Y.length Y := by
  rw [← h.length_eq]
  induction X generalizing Y with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [List.length_cons,perms]
    have e := h.erase x
    rw [List.erase_cons_head] at e
    exact List.mem_flatMap.mpr ⟨x,h.subset List.mem_cons_self,List.mem_map.mpr ⟨xs,ih e,rfl⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def choices : List (List V) → List (List V)
  | [] => [[]]
  | b :: bs => (perms b.length b).flatMap (fun x => (choices bs).map (x ++ ·))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem choices_mem {L R : List (List V)} (he : L.length = R.length)
    (h : ∀ k (hl : k < L.length) (hr : k < R.length), L[k].Perm R[k]) :
    L.flatten ∈ choices R := by
  induction L generalizing R with
  | nil =>
    have er : R=[] := List.eq_nil_of_length_eq_zero he.symm
    rw [er]
    exact List.mem_cons_self
  | cons a as ih =>
    cases R with
    | nil => simp at he
    | cons b bs =>
      have e : as.length = bs.length := Nat.succ.inj he
      have tail := ih e (fun k hl hr => h (k+1) (Nat.succ_lt_succ hl) (Nat.succ_lt_succ hr))
      exact List.mem_flatMap.mpr ⟨a,perm_mem (h 0 (by simp) (by simp)),
        List.mem_map.mpr ⟨as.flatten,tail,rfl⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def original (e : MatchRow) := (e.a.1.blocks e.a.2).flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def aligned (e : MatchRow) :=
  e.sigma.map (fun n => (e.b.1.blocks e.b.2)[n]?.getD [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def expansion (e : MatchRow) (ys : List V) : List V :=
  (List.finRange 12).map (fun x => if x = e.a.2 then e.b.2
    else ys[(original e).idxOf x]?.getD 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def all (e : MatchRow) := (choices (aligned e)).map (expansion e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def value (xs : List V) (x : V) := xs[x.val]?.getD 0

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem realized (he : e ∈ allMatches) (hv : e.Valid H) :
    (List.finRange 12).map T.sync ∈ all e := by
  have eq := MatchRow.same_sigma he hv
  have sep := hv.1
  have right := hv.2.1
  have mem : (original e).map T.sync ∈ choices (aligned e) := by
    unfold original aligned
    rw [List.map_flatten,sep,right,eq]
    refine choices_mem (by simp [Twins.Pairing.sigma]) ?_
    intro k hl hr
    have hk : k < (T.left.m.blocks T.left.root).length := by simpa using hl
    have hs : H.sigma[k]? = some (H.perm ⟨k,hk⟩).val := H.sigma_at ⟨k,hk⟩
    have hk' : k < H.sigma.length := by simpa using hr
    rw [List.getElem?_eq_getElem hk'] at hs
    simp only [List.getElem_map,Option.some.inj hs,List.getElem?_eq_getElem (H.perm ⟨k,hk⟩).isLt]
    exact H.permutation ⟨k,hk⟩
  refine List.mem_map.mpr ⟨_,mem,?_⟩
  unfold expansion
  apply List.map_congr_left
  intro x _
  rw [sep,right]
  by_cases hx : x=T.left.root
  · subst x
    simp only [ite_true,T.anchor]
  · have h : x ∈ original e := by
      unfold original
      rw [sep]
      exact (T.left.m.enumerated T.left.allowed.2.2 T.left.root).2.1 x (Ne.symm hx)
    have k := List.idxOf_lt_length_of_mem h
    simp only [if_neg hx,List.getElem?_map,List.getElem?_eq_getElem k,
               Option.map_some,List.getElem_idxOf k,Option.getD_some]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem coordinate (T : Twins P i j) (x : V) :
    value ((List.finRange 12).map T.sync) x = T.sync x := by
  simp [value]
end Circles.Space.Retained.Sync
namespace Circles.Space.Retained.Sync
open Lean.Grind Classify.Twelve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def reorder (k : Fin 6) (x y z : V) : Tri :=
  match k.val with
  | 0 => (x,y,z)
  | 1 => (y,x,z)
  | 2 => (x,z,y)
  | 3 => (z,x,y)
  | 4 => (y,z,x)
  | _ => (z,y,x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def present (m : Model) (x y z : V) : Nat → Prop
  | 0 => x ∈ m.extra ∧ y ∈ m.extra ∧ z ∈ m.extra
  | n+1 => m.table[n/6]? = some (reorder (Fin.ofNat 6 n) x y z)

set_option synthInstance.maxSize 4096 in
local instance (m : Model) (x y z : V) (k : Nat) : Decidable (present m x y z k) := by
  cases k <;> unfold present <;> infer_instance

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem collinear {m : Model} {S : V → Space.Triple K} (h : m.fits S)
    {x y z : V} (hd : distinct3 x y z) {k : Nat} (hp : present m x y z k) :
    d3 (S x) (S y) (S z) = 0 := by
  apply (h x y z hd).mpr
  cases k with
  | zero => exact .inr hp
  | succ n =>
    left
    unfold present at hp
    have hh := List.mem_of_getElem? hp
    unfold _root_.Orchard.Appears
    unfold reorder at hh
    split at hh <;> grind

/- x,y,z lie on each of the two projected lines. The direction block
    with index g contains x and omits y. This rules out the common axis. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def clash (e : MatchRow) (L : List V) (x y z : V) (g u v : Nat) :=
  distinct3 x y z ∧ x ≠ e.a.2 ∧ y ≠ e.a.2 ∧ z ≠ e.a.2 ∧
  x ∈ ((e.a.1.blocks e.a.2)[g]?.getD []) ∧
  y ∉ ((e.a.1.blocks e.a.2)[g]?.getD []) ∧
  present e.a.1 x y z u ∧ present e.b.1 (value L x) (value L y) (value L z) v

set_option synthInstance.maxSize 4096 in
local instance (E : MatchRow) (L : List V) (x y z : V) (g u v : Nat) :
    Decidable (clash E L x y z g u v) := by
  unfold clash distinct3
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem avoids (q : NormalizedPair P i j) (hv : e.Valid H) (x y z : V) (g u v : Nat) :
    ¬ clash e ((List.finRange 12).map T.sync) x y z g u v := by
  unfold clash
  rw [hv.1,hv.2.1,coordinate,coordinate,coordinate]
  dsimp only
  rintro ⟨hd,hx,hy,hz,hb,hn,ha,hc⟩
  have hg : g < (T.left.m.blocks T.left.root).length := by
    apply Classical.byContradiction
    intro h
    rw [List.getElem?_eq_none (by omega)] at hb
    exact List.not_mem_nil hb
  rw [List.getElem?_eq_getElem hg] at hb hn
  have f := collinear T.left.allowed.2.1 hd ha
  have hd' : distinct3 (T.sync x) (T.sync y) (T.sync z) :=
    ⟨fun e => hd.1 (T.inj e),fun e => hd.2.1 (T.inj e),fun e => hd.2.2 (T.inj e)⟩
  have b := collinear T.right.allowed.2.1 hd' hc
  have la : change (fun k => dropA (P (T.left.labels.index k))) T.left.pt T.left.mat :=
    ⟨T.left.mat_ne,fun k => ⟨_,T.left.scale_ne k,T.left.image k⟩⟩
  have rb : change (fun k => dropB (P (T.right.labels.index k))) T.right.pt T.right.mat :=
    ⟨T.right.mat_ne,fun k => ⟨_,T.right.scale_ne k,T.right.image k⟩⟩
  have hl := (la.same_lines _ _ _).mp f
  have hr := (rb.same_lines _ _ _).mp b
  rw [T.agree x hx,T.agree y hy,T.agree z hz] at hr
  have hd'' : distinct3 (T.left.labels.index x) (T.left.labels.index y) (T.left.labels.index z) :=
    ⟨fun e => hd.1 (T.left.labels.inj _ _ e),fun e => hd.2.1 (T.left.labels.inj _ _ e),
      fun e => hd.2.2 (T.left.labels.inj _ _ e)⟩
  have ax := (double_projection (q.lines _ _ _ hd'') hl hr).1
  apply hn
  apply (T.left.has_iff (s := ⟨g,hg⟩) hb y).mpr
  apply And.intro hy
  rw [T.left_axis q,q.centerB,q.centerA,d4_ba]
  exact ax

/- Rejection witnesses use three labels, a block index and two line
    certificates. All fields are rechecked against the actual model. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def denied (E : MatchRow) (L : List V) (n : Nat) : Bool :=
  decide (clash E L (Fin.ofNat 12 n) (Fin.ofNat 12 (n/12))
    (Fin.ofNat 12 (n/144)) (n/1728%12) (n/20736%128) (n/2654208))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def verify (E : MatchRow) : List (List V) → List Nat → List (List V) → Bool
  | [], [], [] => true
  | x::xs, 0::cs, y::ys => x == y && verify E xs cs ys
  | x::xs, (n+1)::cs, ys => denied E x n && verify E xs cs ys
  | _, _, _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem survivor (q : NormalizedPair P i j) (hv : e.Valid H)
    {L : List (List V)} {C : List Nat} {Y : List (List V)}
    (ok : verify e L C Y = true) (h : (List.finRange 12).map T.sync ∈ L) :
    (List.finRange 12).map T.sync ∈ Y := by
  induction L generalizing C Y with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    cases C with
    | nil => cases Y <;> simp [verify] at ok
    | cons n ns =>
      cases n with
      | zero =>
        cases Y with
        | nil => simp [verify] at ok
        | cons y ys =>
          rw [verify,Bool.and_eq_true,beq_iff_eq] at ok
          rcases List.mem_cons.mp h with eq|m
          · exact List.mem_cons.mpr (.inl (eq.trans ok.1))
          · exact List.mem_cons_of_mem _ (ih ok.2 m)
      | succ n =>
        rw [verify,Bool.and_eq_true] at ok
        rcases List.mem_cons.mp h with eq|m
        · subst x
          exact False.elim (avoids q hv _ _ _ _ _ _ (of_decide_eq_true ok.1))
        · exact ih ok.2 m
end Circles.Space.Retained.Sync
namespace Circles.Space.Retained.Sync
open Lean.Grind Classify.Twelve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
structure Group where
  idx : Nat
  pos : Nat
  codes : List Nat
  kept : List (List V)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def Group.row (g : Group) : MatchRow :=
  allMatches[g.pos]?.getD ⟨(.c18_4701,0),(.c18_4701,0),[],[],[],[]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def Group.rows (g : Group) : List (Nat × MatchRow × List V) :=
  g.kept.map (fun L => (g.idx,g.row,L))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def Group.check (g : Group) := verify g.row (all g.row) g.codes g.kept

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def group0 : List Group := [
  ⟨233,233,[82926470,98975426,82926470,98975426,82926470,115025402,82926470,0,115025402,115025402,163174383,163174383,115025402,115025402,0,0,195275296,195275296,211325272,243425033,211325272,0,211325272,0,259476150,0,0,0,130825922,130825922,130825922,130825922],[[0,1,2,3,4,11,9,7,10,6,8,5],[0,1,2,4,3,11,9,7,8,6,10,5],[0,1,2,4,3,11,9,7,10,6,8,5],[0,2,1,3,4,11,6,7,10,9,8,5],[0,2,1,3,4,11,9,7,10,6,8,5],[0,2,1,4,3,5,6,7,10,9,8,11],[0,2,1,4,3,5,9,7,8,6,10,11],[0,2,1,4,3,5,9,7,10,6,8,11]]⟩,
  ⟨234,234,[18730405,18730405,50830489,66880321,34781101,34781101,50830489,0,195278752,259479606,211328728,0,227380109,259479606,0,0],[[0,1,2,10,5,4,7,6,8,9,3,11],[2,1,0,3,5,4,7,6,8,9,10,11],[2,1,0,10,5,4,6,7,8,9,3,11],[2,1,0,10,5,4,7,6,8,9,3,11]]⟩,
  ⟨235,235,[18726949,18726949,18726949,18726949,34777645,34777645,66876865,0,50827033,98975426,50827033,0,66876865,0,66876865,0,195275296,211325272,227376653,0,195275296,211325272,0,0,227376653,259477878,227376653,0,0,0,0,0],[[0,1,2,3,9,7,10,5,8,4,6,11],[0,1,2,11,4,7,10,5,8,9,6,3],[0,1,2,11,9,5,10,7,8,4,6,3],[0,1,2,11,9,7,10,5,8,4,6,3],[1,0,2,3,4,7,10,5,8,9,6,11],[1,0,2,3,9,7,6,5,8,4,10,11],[1,0,2,3,9,7,10,5,8,4,6,11],[1,0,2,11,4,7,10,5,8,9,6,3],[1,0,2,11,9,5,6,7,8,4,10,3],[1,0,2,11,9,5,10,7,8,4,6,3],[1,0,2,11,9,7,6,5,8,4,10,3],[1,0,2,11,9,7,10,5,8,4,6,3]]⟩,
  ⟨236,236,[0,0,23127497,23127497,0,0,0,0,13543981,13543981,52574228,0,13543981,13543981,0,0,279213505,0,249768493,249768493,124895269,124895269,124895269,124895269,279213505,0,279213505,130825922,218042137,0,218042137,0],[[2,7,5,1,3,0,8,11,10,6,9,4],[2,7,5,1,3,0,9,11,10,6,8,4],[2,7,5,1,6,0,8,11,10,3,9,4],[2,7,5,1,6,0,9,11,10,3,8,4],[2,7,5,1,6,11,8,0,10,3,9,4],[2,7,5,1,6,11,9,0,10,3,8,4],[2,7,5,4,3,11,9,0,10,6,8,1],[2,7,5,4,6,11,8,0,10,3,9,1],[2,7,5,4,6,11,9,0,10,3,8,1],[7,2,5,1,3,0,9,11,10,6,8,4],[7,2,5,4,3,0,9,11,10,6,8,1],[7,2,5,4,6,0,9,11,10,3,8,1],[7,2,5,4,6,11,9,0,10,3,8,1]]⟩,
  ⟨237,237,[133107481,0,133107481,261006842,0,49544717,0,261006842,133107481,0,90516013,90516013,0,49544717,90516013,90516013,0,0,0,0,0,49544717,0,49544717,239026213,239026213,239026213,239026213,199711622,49544717,199711622,60035416],[[3,8,7,1,4,9,5,10,0,11,2,6],[3,8,7,1,11,9,2,10,0,4,5,6],[3,8,7,1,11,10,2,9,0,4,5,6],[3,8,7,6,4,9,5,10,0,11,2,1],[3,8,7,6,11,9,2,10,0,4,5,1],[8,3,7,1,4,9,2,10,0,11,5,6],[8,3,7,1,4,9,5,10,0,11,2,6],[8,3,7,1,4,10,2,9,0,11,5,6],[8,3,7,1,4,10,5,9,0,11,2,6],[8,3,7,1,11,9,2,10,0,4,5,6],[8,3,7,1,11,10,2,9,0,4,5,6]]⟩,
  ⟨238,238,[2676973,2676973,2676973,2676973,50827033,50827033,66876865,0,34777645,34777645,147128451,147128451,50827033,50827033,0,0,115027130,179227947,275529428,0,115027130,0,275529428,0,163177839,0,0,0,259477878,0,0,0],[[0,1,11,3,4,6,5,8,7,9,10,2],[0,10,11,3,4,6,5,7,8,9,1,2],[0,10,11,3,4,6,5,8,7,9,1,2],[4,1,2,3,0,6,5,8,7,9,10,11],[4,1,11,3,0,5,6,8,7,9,10,2],[4,1,11,3,0,6,5,8,7,9,10,2],[4,10,2,3,0,5,6,8,7,9,1,11],[4,10,2,3,0,6,5,7,8,9,1,11],[4,10,2,3,0,6,5,8,7,9,1,11],[4,10,11,3,0,5,6,8,7,9,1,2],[4,10,11,3,0,6,5,7,8,9,1,2],[4,10,11,3,0,6,5,8,7,9,1,2]]⟩,
  ⟨239,239,[2676973,2676973,2676973,2676973,34777645,66876865,34777645,82928198,50827033,50827033,131079063,0,66876865,66876865,0,0,115027130,179227947,163177839,0,115027130,0,0,0,179227947,179227947,275529428,0,0,0,0,0],[[0,5,2,3,4,1,8,11,6,9,10,7],[0,5,9,3,4,1,8,7,6,2,10,11],[0,5,9,3,4,1,8,11,6,2,10,7],[3,1,2,0,4,5,8,11,6,9,10,7],[3,1,9,0,4,5,6,11,8,2,10,7],[3,1,9,0,4,5,8,7,6,2,10,11],[3,1,9,0,4,5,8,11,6,2,10,7],[3,5,2,0,4,1,8,11,6,9,10,7],[3,5,9,0,4,1,6,7,8,2,10,11],[3,5,9,0,4,1,6,11,8,2,10,7],[3,5,9,0,4,1,8,7,6,2,10,11],[3,5,9,0,4,1,8,11,6,2,10,7]]⟩,
  ⟨240,240,[2676973,2676973,2676973,2676973,18726949,18726949,66876865,0,50827033,131079063,66876865,0,50827033,0,66876865,0,82928198,82928198,147128451,0,82928198,82928198,0,0,179227947,179227947,275525972,0,252172525,252172525,252172525,252172525],[[0,1,7,6,4,5,3,2,9,8,10,11],[0,4,2,6,1,5,3,7,9,8,10,11],[0,4,7,3,1,5,6,2,9,8,10,11],[0,4,7,6,1,5,3,2,9,8,10,11],[11,1,2,6,4,5,3,7,9,8,10,0],[11,1,7,6,4,5,3,2,8,9,10,0],[11,1,7,6,4,5,3,2,9,8,10,0],[11,4,2,6,1,5,3,7,9,8,10,0]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem group0_ok : group0.all Group.check = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def group1 : List Group := [
  ⟨241,241,[200212611,0,200212611,159649561,0,0,144973528,159649561,0,0,229158074,159649561,84172553,84172553,144973528,159649561,92920045,92920045,92920045,92920045,0,0,144973528,0,0,0,229158074,229158074,0,0,144973528,99972941],[[9,1,3,4,6,7,11,8,5,2,0,10],[9,1,8,4,6,7,11,3,2,5,0,10],[9,1,8,4,6,7,11,3,5,2,0,10],[9,6,3,4,1,7,11,8,2,5,0,10],[9,6,3,4,1,7,11,8,5,2,0,10],[10,1,8,4,6,7,11,3,2,5,0,9],[10,1,8,4,6,7,11,3,5,2,0,9],[10,1,8,11,6,7,4,3,5,2,0,9],[10,6,3,4,1,7,11,8,2,5,0,9],[10,6,3,4,1,7,11,8,5,2,0,9],[10,6,8,4,1,7,11,3,2,5,0,9],[10,6,8,4,1,7,11,3,5,2,0,9]]⟩,
  ⟨242,242,[2676973,2676973,2676973,2676973,18726949,34777645,243430217,0,18726949,34777645,66876865,218416514,18726949,34777645,175825478,175825478,82928198,82928198,243430217,268222501,98977154,159774145,243430217,268222501,131079063,131079063,0,268222501,276060397,276060397,276060397,276060397],[[0,1,10,5,8,3,6,7,4,9,2,11],[9,7,2,5,4,3,6,1,8,0,10,11]]⟩,
  ⟨243,243,[2675245,2675245,2675245,2675245,2675245,2675245,2675245,2675245,18725221,18725221,50825305,0,50825305,0,50825305,0,18725221,18725221,66875137,0,34775917,34775917,0,0,18725221,18725221,66875137,0,0,0,0,0],[[0,1,5,3,11,2,6,7,8,10,9,4],[0,1,5,8,4,2,6,7,3,10,9,11],[0,1,5,8,11,2,6,7,3,10,9,4],[0,6,2,3,11,5,1,7,8,10,9,4],[0,6,2,8,11,5,1,7,3,9,10,4],[0,6,2,8,11,5,1,7,3,10,9,4],[0,6,5,3,11,2,1,7,8,10,9,4],[0,6,5,8,4,2,1,7,3,9,10,11],[0,6,5,8,4,2,1,7,3,10,9,11],[0,6,5,8,11,2,1,7,3,9,10,4],[0,6,5,8,11,2,1,7,3,10,9,4]]⟩,
  ⟨244,244,[2680429,2680429,2680429,2680429,2680429,2680429,2680429,2680429,98973698,115023674,131075607,131075607,98973698,0,0,0],[[10,1,2,7,4,9,6,3,8,5,0,11],[10,1,2,7,6,5,4,3,8,9,0,11],[10,1,2,7,6,9,4,3,8,5,0,11]]⟩,
  ⟨245,245,[2680429,2680429,2680429,2680429,34781101,34781101,82924742,0,82924742,98973698,82924742,131080791,82924742,0,82924742,0],[[0,1,4,3,2,8,6,10,5,9,7,11],[6,1,4,3,2,5,0,10,8,9,7,11],[6,1,4,3,2,8,0,10,5,9,7,11]]⟩,
  ⟨246,246,[2680429,2680429,18730405,18730405,34781101,34781101,34781101,34781101,98980610,98980610,98980610,98980610,147131907,0,243421577,0],[[8,3,2,1,4,5,6,9,0,7,10,11],[8,3,6,1,4,5,2,9,0,7,10,11]]⟩,
  ⟨247,247,[2683885,2683885,50833945,50833945,82924742,82924742,115023674,164715301],[]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem group1_ok : group1.all Group.check = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def groups : List Group := [group0,group1].flatten
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def selectedIds : List Nat := [233,234,235,236,237,238,239,240,241,242,243,244,245,246]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def retained : List (Nat × MatchRow × List V) := groups.flatMap Group.rows
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem all_ok : groups.all Group.check = true := by
  unfold groups
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    Bool.true_and,group0_ok,group1_ok]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def leftRanks : List Nat := [10]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def rightRanks : List Nat := [10,11]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def indexed (g : Group) :=
  decide (g.idx < 356 ∧ TwoCenters.positions[g.idx]?.getD 0 = g.pos)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem indices : groups.all indexed = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem row_eq {g : Group} (hg : g ∈ groups) :
    g.idx < 356 ∧ g.row = TwoCenters.atPair g.idx := by
  have ck : g.idx < 356 ∧ TwoCenters.positions[g.idx]?.getD 0 = g.pos :=
    of_decide_eq_true (List.all_eq_true.mp indices g hg)
  refine ⟨ck.1,?_⟩
  unfold Group.row TwoCenters.atPair
  rw [ck.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem retained_eq {n : Nat} {e : MatchRow} {ys : List V} (h : (n,e,ys) ∈ retained) :
    n < 356 ∧ e = TwoCenters.atPair n := by
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp h
  obtain ⟨l,hl,e'⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl,rfl,rfl⟩ := e'
  exact row_eq hg


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem active :
    ∀ g ∈ groups, g.idx ∈ selectedIds ∨ g.kept = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem retained_id {n : Nat} {e : MatchRow} {ys : List V} (h : (n,e,ys) ∈ retained) :
    n ∈ selectedIds := by
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp h
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rcases active g hg with hit|empty
  · exact hit
  · rw [empty] at hl
    exact False.elim (List.not_mem_nil hl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def entry (k : Nat) : MatchRow :=
  allMatches[k]?.getD ⟨(.c18_4701,0),(.c18_4701,0),[],[],[],[]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem full : ∀ k ∈ List.range allMatches.length,
    (entry k).a.1.rank ∈ leftRanks → (entry k).b.1.rank ∈ rightRanks →
    k ∈ groups.map Group.pos := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem group_for {e : MatchRow} (he : e ∈ allMatches)
    (ha : e.a.1.rank ∈ leftRanks) (hb : e.b.1.rank ∈ rightRanks) :
    ∃ g ∈ groups, g.row = e := by
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem he
  have eq : entry k = allMatches[k] := by
    unfold entry
    rw [List.getElem?_eq_getElem hk]
    rfl
  rw [← eq] at ha hb
  obtain ⟨g,hg,eg⟩ := List.mem_map.mp (full k (List.mem_range.mpr hk) ha hb)
  exact ⟨g,hg,(congrArg entry eg).trans eq⟩


variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem inclusion (q : NormalizedPair P i j) (he : e ∈ allMatches) (hv : e.Valid H)
    (ha : T.left.m.rank ∈ leftRanks) (hb : T.right.m.rank ∈ rightRanks) :
    ∃ n, (n,e,(List.finRange 12).map T.sync) ∈ retained := by
  have hea : e.a.1.rank ∈ leftRanks := by rw [hv.1]; exact ha
  have heb : e.b.1.rank ∈ rightRanks := by rw [hv.2.1]; exact hb
  obtain ⟨g,hg,rfl⟩ := group_for he hea heb
  have ok := List.all_eq_true.mp all_ok g hg
  have hy := survivor q hv ok (realized he hv)
  exact ⟨g.idx,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨_,hy,rfl⟩⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def Remaining (K : Type) [Lean.Grind.Field K] (n : Nat) : Prop :=
  ∀ {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}
    {e : MatchRow} {index : Nat}, NormalizedPair P i j → e.Valid H →
    (index,e,(List.finRange 12).map T.sync) ∈ retained → planes P ≤ n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem finish {n : Nat} (h : Remaining K n) : FinishedOn K n leftRanks rightRanks := by
  rintro Q x y q t F _ _ ha hb ⟨z,hz,hv⟩
  obtain ⟨u,hu⟩ := inclusion q hz hv ha hb
  exact h q hv hu

end Circles.Space.Retained.Sync

namespace Circles.TwoCenters
def D233 : Reduced := ⟨[([],[],[]),([],[-1],[]),([],[-1],[0,0,1]),([-1],[-1],[0,0,1,1,1]),([-1],[-1],[0,0,1,1]),([0,0,1],[0,0,1,1],[1,4,7,7,2]),([-8,-34,-61,-59,-21],[3,3,-12,-29,-30],[]),([1],[],[]),([-16,-59,-90,-71,-7],[21,76,113,86,4],[-122,-547,-1033,-1048,-427]),([-8,-34,-61,-59,-21],[3,3,-12,-29,-30],[135,514,817,684,122]),([-16,-59,-90,-71,-7],[21,76,113,86,4],[72,340,671,708,318]),([0,0,1],[0,0,1,1],[-1,-3,-3,0,3])],[[],[],[0,0,1],[0,0,1,1,1],[0,0,1,1],[1,4,7,7,2],[],[],[-122,-547,-1033,-1048,-427],[135,514,817,684,122],[72,340,671,708,318],[-1,-3,-3,0,3]],1,[1,4,7,7,3,1]⟩
def D234 : Reduced := ⟨[([254530904561622674336608466056432498084029341821404209201458671125526640,958154535986570104420211654363190930689747041890848288191649560597385581,1501216788415973062195723852000193186425480752422687607952322377997738094,1232435662526587782060617246178078388627087050758198889364538534247826729,187891391450271769011667696561912767721386777911999251425771844273662969],[140254979696504284049413856878528624922222129020368345013104962612541471,568084287954002235491303170624466170507624817281760461003992950935432019,970497622370346122322472327904568799218672336107580763961489408185119618,888135447316098801046473306907855971973785782757518937944795918952418528,257564201486072920535844114750316599041587901015277578400663442214884034],[606926026984163285051902651414919224546212699344209555828284990227540706,2979855835261783926642537446016108507111540567776702817103105486234452963,6062818635239886376823135435418549844703352326295313731016543768343853285,6561362980898746313792832818195496139697734034661483701322641712559674114,3117563872651381471346228468079372638439096693067891022303331363837907873]),([],[],[]),([254530904561622674336608466056432498084029341821404209201458671125526640,958154535986570104420211654363190930689747041890848288191649560597385581,1501216788415973062195723852000193186425480752422687607952322377997738094,1232435662526587782060617246178078388627087050758198889364538534247826729,187891391450271769011667696561912767721386777911999251425771844273662969],[140254979696504284049413856878528624922222129020368345013104962612541471,568084287954002235491303170624466170507624817281760461003992950935432019,970497622370346122322472327904568799218672336107580763961489408185119618,888135447316098801046473306907855971973785782757518937944795918952418528,257564201486072920535844114750316599041587901015277578400663442214884034],[2871474153936480578560332177378135577559709576798663231580918440222733086,11731986334460823207027225000213779371118225423463880717046086684506107131,20231662206715903443228111462335741001009915687054116437405382862177115257,18711748144137346979475275609850708003870187634235060522681260280012918493,5662802790991878678806184763420757353179265621340852597168270819176782591]),([11306450410749178420844841393485211078360722947615143999483360161093316612,44600094102662436314666223219345323245130524342219492602799964226815657516,73965822186356994972785588458607740601722353627018293811532626698154175885,65367219283870718174608982701969663326124355082274710385874573031884415952,16173329311861264879009523184683021245876160092372555479112487448277949076],[9127133813477867069170774597212872896679734961941561148993937682730775801,35570773613852236048843500456760264416348521935934290870747007198204638496,58163389230928466374355562601809024756141692587376846925028125834389806694,50512973049467072706604359574173905342528222375612411504278143497368834734,11394403611960369610601077383103094020944290680630965751418066925741931632],[14295816741748720910703781751255067819552340643632442145623259464092102807,100651246170912713534203805264232916458508206942831096116469073748272417908,251623101422601205092200568643843786450666357824264598276652847110469401275,313298355410217542826696115761349008336984371975025553394142053706702294062,190415529855204859633967929834941705813664328610842472150993574017287146080]),([-11095441411519952388059837526819240679914043206700792703941429881174876,-45578238728414974279399711750190008971852432780111017341610094145049558,-79052844848602479337270836888754358678452021827386065857793594758238337,-73582399287543597407385859059892443104487107667181691244080955683277351,-22824274915143240351780945461761692725964599582948764142367511356346453],[-16855793341342668764768302494266626139164639005186728000961032774849748,-58177444886639430290447569943224574955769191289004575000259392150728553,-80573994890912487409263029439686493148975510840182188558057992568182635,-54128987347499072747031303642040195928070675571987505502334533069379633,7812274833898247569799798540959980776963415815336082992001799391809668],[-60959888161022605310686787062628671065188352210300366990113757869966703,-309899583466499605527156695908032616473562782331328636895841151590048381,-646822937468648731736127265287901007342661830447790962886546136097213387,-714274681926697309810642442146373410561554449436109146165167212052069746,-353842489027380706887189182524974534003539297510427040757556021508352479]),([-11095441411519952388059837526819240679914043206700792703941429881174876,-45578238728414974279399711750190008971852432780111017341610094145049558,-79052844848602479337270836888754358678452021827386065857793594758238337,-73582399287543597407385859059892443104487107667181691244080955683277351,-22824274915143240351780945461761692725964599582948764142367511356346453],[-16855793341342668764768302494266626139164639005186728000961032774849748,-58177444886639430290447569943224574955769191289004575000259392150728553,-80573994890912487409263029439686493148975510840182188558057992568182635,-54128987347499072747031303642040195928070675571987505502334533069379633,7812274833898247569799798540959980776963415815336082992001799391809668],[]),([72676884436777977691550124888652070281684766307736306823708444359864414814,299892479433922366895358073654507444023759927859474340586070546311364443290,522623320932136999162952546099374711199967089465513743725780777489652535514,489000377937069949588702300919722096108812158134383867312459577195955727967,154678685895822198204750498637824719570498442514370323752871082509353665189],[64624447597821839847836410118526975670882300757142221749384402554382301089,244873639649754949783123439165879215721733209052048336841252643551950660100,386875159872235466515454071951969318005453138799757348082930388564892223785,321258182762015095074666477264289690158460488235048694930850683861803303914,53856141475305459468114789459660792939637094628769202541188610777710997862],[-160715870248973633503885858570451142752908981349109773035087955102144426331,-358269605627626107893269306719809998786082072208743595142732609626636677543,-66543012398297059308965104428203926490226910393256356309482837119737097734,507594962287744713406423500411296155358165806336646252508663402950051224691,828859461359940980967583847375596549619359397477440307358223739147979144771]),([72676884436777977691550124888652070281684766307736306823708444359864414814,299892479433922366895358073654507444023759927859474340586070546311364443290,522623320932136999162952546099374711199967089465513743725780777489652535514,489000377937069949588702300919722096108812158134383867312459577195955727967,154678685895822198204750498637824719570498442514370323752871082509353665189],[64624447597821839847836410118526975670882300757142221749384402554382301089,244873639649754949783123439165879215721733209052048336841252643551950660100,386875159872235466515454071951969318005453138799757348082930388564892223785,321258182762015095074666477264289690158460488235048694930850683861803303914,53856141475305459468114789459660792939637094628769202541188610777710997862],[252706234188094505707616887698597796342574754031683062747970329865499469763,1258413705565216608620632718600876153070964388246478207696328256815230149370,2587568169926090681085998621481555466733563911875347534506969263181941034222,2824142264345977698352069384223922598720017410518785532699893360347833395480,1365992329490552913350863492459587026942863633139393375883197705789058709733]),([1],[],[]),([],[1],[]),([11306450410749178420844841393485211078360722947615143999483360161093316612,44600094102662436314666223219345323245130524342219492602799964226815657516,73965822186356994972785588458607740601722353627018293811532626698154175885,65367219283870718174608982701969663326124355082274710385874573031884415952,16173329311861264879009523184683021245876160092372555479112487448277949076],[9127133813477867069170774597212872896679734961941561148993937682730775801,35570773613852236048843500456760264416348521935934290870747007198204638496,58163389230928466374355562601809024756141692587376846925028125834389806694,50512973049467072706604359574173905342528222375612411504278143497368834734,11394403611960369610601077383103094020944290680630965751418066925741931632],[57763795945666550802092460010467712999851185011933769679599295355996109487,252203630401272872251477901649291228172308180261668599373759104610097099534,464850739640577701543970212146407320050784345293863056651432084568526975688,460826435040176239728552700342525510691991678654970699108265849331713131721,176119713113456138723264148083686637994111987967210030005370314553195043273]),([300734982113470609634519775683830908,951072029520872914335372664592169421,1127118603631167592454858205009597458,512839628087259394083742753251677537,-473135815086547063484558331477120831],[300734982113470609634519775683830908,951072029520872914335372664592169421,1127118603631167592454858205009597458,512839628087259394083742753251677537,-473135815086547063484558331477120831],[2694536692660999373838422052368374728,10180885175559670659009216531659435678,16026580183555522857644797044058158870,13242799238039317610979077144616479331,2133419874214856003415201743513656491])],[[606926026984163285051902651414919224546212699344209555828284990227540706,2979855835261783926642537446016108507111540567776702817103105486234452963,6062818635239886376823135435418549844703352326295313731016543768343853285,6561362980898746313792832818195496139697734034661483701322641712559674114,3117563872651381471346228468079372638439096693067891022303331363837907873],[],[2871474153936480578560332177378135577559709576798663231580918440222733086,11731986334460823207027225000213779371118225423463880717046086684506107131,20231662206715903443228111462335741001009915687054116437405382862177115257,18711748144137346979475275609850708003870187634235060522681260280012918493,5662802790991878678806184763420757353179265621340852597168270819176782591],[14295816741748720910703781751255067819552340643632442145623259464092102807,100651246170912713534203805264232916458508206942831096116469073748272417908,251623101422601205092200568643843786450666357824264598276652847110469401275,313298355410217542826696115761349008336984371975025553394142053706702294062,190415529855204859633967929834941705813664328610842472150993574017287146080],[-60959888161022605310686787062628671065188352210300366990113757869966703,-309899583466499605527156695908032616473562782331328636895841151590048381,-646822937468648731736127265287901007342661830447790962886546136097213387,-714274681926697309810642442146373410561554449436109146165167212052069746,-353842489027380706887189182524974534003539297510427040757556021508352479],[],[-160715870248973633503885858570451142752908981349109773035087955102144426331,-358269605627626107893269306719809998786082072208743595142732609626636677543,-66543012398297059308965104428203926490226910393256356309482837119737097734,507594962287744713406423500411296155358165806336646252508663402950051224691,828859461359940980967583847375596549619359397477440307358223739147979144771],[252706234188094505707616887698597796342574754031683062747970329865499469763,1258413705565216608620632718600876153070964388246478207696328256815230149370,2587568169926090681085998621481555466733563911875347534506969263181941034222,2824142264345977698352069384223922598720017410518785532699893360347833395480,1365992329490552913350863492459587026942863633139393375883197705789058709733],[],[],[57763795945666550802092460010467712999851185011933769679599295355996109487,252203630401272872251477901649291228172308180261668599373759104610097099534,464850739640577701543970212146407320050784345293863056651432084568526975688,460826435040176239728552700342525510691991678654970699108265849331713131721,176119713113456138723264148083686637994111987967210030005370314553195043273],[2694536692660999373838422052368374728,10180885175559670659009216531659435678,16026580183555522857644797044058158870,13242799238039317610979077144616479331,2133419874214856003415201743513656491]],1,[1,4,7,7,3,1]⟩
def D235 : Reduced := ⟨[([],[-1784693907601787,-6958424783761106,-11383879601974878,-9892883223888675,-2239613190814560],[]),([],[-1784693907601787,-6958424783761106,-11383879601974878,-9892883223888675,-2239613190814560],[-508690846628121,1647971111560632,9726980758637061,16104247730737510,13306852841433906]),([],[],[]),([-45615695980905936959679572805,-60089132239024607780411251941,129707932398413175514076970150,360849600616605302066859364198,394999935561263611766500626908],[-45615695980905936959679572805,-60089132239024607780411251941,129707932398413175514076970150,360849600616605302066859364198,394999935561263611766500626908],[281960826627519031570639871291,1024214183483747250746369525869,1530122409693362375311138881961,1171403627362150140641871544196,65292594667445575838589156379]),([-76703775944664040793866586595430598,-296560507473109760934873168231518745,-480321625375450201296482448331981911,-412137206263233974875304968511396530,-86642091044989673749069218798592087],[-50862758624105163255062463210009264,-186948650025322181676680619790294343,-283845337375858257666343016739090077,-222727982446206692170687375378877166,-20192911405872035195795810353365136],[30669847218233128059266652856644128,157039763025939204148559841586843063,329443607560076192972452964055828468,365222939980960703466459719644411291,182342159634462621779095754672146894]),([-76703775944664040793866586595430598,-296560507473109760934873168231518745,-480321625375450201296482448331981911,-412137206263233974875304968511396530,-86642091044989673749069218798592087],[-44614970458553094152086408310470198,-171359483269642380818170051895351847,-275323234802743117733354287304520051,-233801854768765686233826337089914217,-46033928726430912734599933738786470],[-46033928726430912734599933738786470,-139520744447170556786313326644675682,-150878017815374008324029484276153443,-46914266282273271408845248866985239,95700068589472948030026535873554807]),([202395788110093467539567492230598,747157721041909891913960020851935,1141072448389299959310437167985535,903184708435172066166651086047391,92801765855529040814678103860825],[151646995723695512171618394751911,568915001095217625320817243069051,887465833084972179427784540344014,724142198349210644379805295000333,104478404867595063691038954452595],[-47168590856100448480579440299316,-302648377348532882728279820010582,-725032000107024358911329102244900,-880259197361017377970317154176182,-515185388614020516997727386095143]),([-76703775944664040793866586595430598,-296560507473109760934873168231518745,-480321625375450201296482448331981911,-412137206263233974875304968511396530,-86642091044989673749069218798592087],[-44614970458553094152086408310470198,-171359483269642380818170051895351847,-275323234802743117733354287304520051,-233801854768765686233826337089914217,-46033928726430912734599933738786470],[20415250912686725818673474706440481,100434956788741119887976183750810788,204654382210661882290691826399210812,221753703191958254833929178656711584,105638383689798580985229168076716296]),([1],[],[]),([-76703775944664040793866586595430598,-296560507473109760934873168231518745,-480321625375450201296482448331981911,-412137206263233974875304968511396530,-86642091044989673749069218798592087],[-50862758624105163255062463210009264,-186948650025322181676680619790294343,-283845337375858257666343016739090077,-222727982446206692170687375378877166,-20192911405872035195795810353365136],[-20192911405872035195795810353365136,-29908886999382977528120778203451280,45598270184217935306109947316738391,142494957534754011295772344265534125,162149248228590586583299944318781758]),([202395788110093467539567492230598,747157721041909891913960020851935,1141072448389299959310437167985535,903184708435172066166651086047391,92801765855529040814678103860825],[151646995723695512171618394751911,568915001095217625320817243069051,887465833084972179427784540344014,724142198349210644379805295000333,104478404867595063691038954452595],[]),([-45615695980905936959679572805,-60089132239024607780411251941,129707932398413175514076970150,360849600616605302066859364198,394999935561263611766500626908],[-45615695980905936959679572805,-60089132239024607780411251941,129707932398413175514076970150,360849600616605302066859364198,394999935561263611766500626908],[236345130646613094610960298486,964125051244722642965958273928,1659830342091775550825215852111,1532253227978755442708730908394,460292530228709187605089783287])],[[],[-508690846628121,1647971111560632,9726980758637061,16104247730737510,13306852841433906],[],[281960826627519031570639871291,1024214183483747250746369525869,1530122409693362375311138881961,1171403627362150140641871544196,65292594667445575838589156379],[30669847218233128059266652856644128,157039763025939204148559841586843063,329443607560076192972452964055828468,365222939980960703466459719644411291,182342159634462621779095754672146894],[-46033928726430912734599933738786470,-139520744447170556786313326644675682,-150878017815374008324029484276153443,-46914266282273271408845248866985239,95700068589472948030026535873554807],[-47168590856100448480579440299316,-302648377348532882728279820010582,-725032000107024358911329102244900,-880259197361017377970317154176182,-515185388614020516997727386095143],[20415250912686725818673474706440481,100434956788741119887976183750810788,204654382210661882290691826399210812,221753703191958254833929178656711584,105638383689798580985229168076716296],[],[-20192911405872035195795810353365136,-29908886999382977528120778203451280,45598270184217935306109947316738391,142494957534754011295772344265534125,162149248228590586583299944318781758],[],[236345130646613094610960298486,964125051244722642965958273928,1659830342091775550825215852111,1532253227978755442708730908394,460292530228709187605089783287]],1,[1,4,7,7,3,1]⟩
def D236 : Reduced := ⟨[([],[4710346261,19584247792,34399482814,32462190985,10591753840],[]),([],[4710346261,19584247792,34399482814,32462190985,10591753840],[12249680237,36062111246,36346178713,6936407592,-29553902224]),([],[],[]),([-6923528476000758715,-32035701345919093517,-62170702607579126929,-64649883147593685575,-28047954328005139392],[-6923528476000758715,-32035701345919093517,-62170702607579126929,-64649883147593685575,-28047954328005139392],[-9178068984261923352,-27990807870858016000,-30701949297191426581,-10258764395012685857,18413284425670970096]),([-61795051354473442793094,-229574428481308210731769,-353583114608528501324174,-283334768115051075692641,-33917080234810514117033],[-35630137291444525887431,-124602030798358511729517,-176124887969754586287157,-122888973741724499959119,10272194183077368235454],[45902331474521894122885,201320944822112510558764,372632278049654675664852,370919220993020663894454,143433362107879236430027]),([-45902331474521894122885,-201320944822112510558764,-372632278049654675664852,-370919220993020663894454,-143433362107879236430027],[-28296554537936333682278,-122338699949326912331280,-223401686683391651805835,-219451147164410849632205,-81638310753405793636933],[-81638310753405793636933,-298256688475686840865454,-449129475324513643127251,-348066488590448903652696,-25463785095806531278594]),([8559137126443356465056,25990152810164100774768,28227635272510891178000,8977720544716761471273,-17605776936585560440607],[7540482196902849958136,24233446191387277518440,29642287913382710699961,14874064950411042163289,-10378036170516741862071],[-17918518367419591820207,-73286073070357094924860,-126521987298387181252898,-117162606057410945897747,-35630137291444525887431]),([-45902331474521894122885,-201320944822112510558764,-372632278049654675664852,-370919220993020663894454,-143433362107879236430027],[-28296554537936333682278,-122338699949326912331280,-223401686683391651805835,-219451147164410849632205,-81638310753405793636933],[-18024360354858965446824,-45619785925572913502033,-26894296603491562428140,28579100086885314303130,72067245537550811028548]),([1],[],[]),([-61795051354473442793094,-229574428481308210731769,-353583114608528501324174,-283334768115051075692641,-33917080234810514117033],[-35630137291444525887431,-124602030798358511729517,-176124887969754586287157,-122888973741724499959119,10272194183077368235454],[10272194183077368235454,76718914023753998829247,196507390079900089377695,248030247251296163935335,153705556290956604665481]),([8559137126443356465056,25990152810164100774768,28227635272510891178000,8977720544716761471273,-17605776936585560440607],[7540482196902849958136,24233446191387277518440,29642287913382710699961,14874064950411042163289,-10378036170516741862071],[]),([-6923528476000758715,-32035701345919093517,-62170702607579126929,-64649883147593685575,-28047954328005139392],[-6923528476000758715,-32035701345919093517,-62170702607579126929,-64649883147593685575,-28047954328005139392],[-16101597460262682067,-60026509216777109517,-92872651904770553510,-74908647542606371432,-9634669902334169296])],[[63613950398546828190109,252636902550113927363421,422235178721022080699111,376645588677334217955826,97531030633357342307142],[11265115917916817372,45741704621492909441,78355886423167501499,71927252047596548822,21124425852004380677],[],[17711618924024934067224,51315957728001416804657,49602900671367405034259,5726367684313554061372,-45902331474521894122885],[20667824933932134733,78786313211884726219,125415045540167106324,105203821524307217535,19037378918349486657],[],[],[-10591753840,-37656669099,-54558029088,-39742794066,686929465],[-3796842121316705537489,-5774785198560025677963,8034149616708829225155,26005870029858982162204,29908554138615061326310],[10378036170516741862071,49052626878969817406420,96879699385004470552937,102288541106999903734458,46008173461961267749502],[],[46008173461961267749502,173654657677328329135937,273004587354759056840094,225177514848724403693577,35735979278883899514048]],1,[1,4,7,7,3,1]⟩
def D237 : Reduced := ⟨[([],[1229727827,1344327619,-4481146677,-11164083513,-11706881875],[]),([],[1229727827,1344327619,-4481146677,-11164083513,-11706881875],[-30524899156,-115531259580,-182262401085,-151050572464,-24927559044]),([],[],[]),([-18413284425670970096,-82831206686945803736,-156883798850554806672,-159594940276888217253,-65498617672025596145],[-18413284425670970096,-82831206686945803736,-156883798850554806672,-159594940276888217253,-65498617672025596145],[-19037378918349486657,-55481690739465811895,-54475339216561680380,-7846606888279300275,48091684769258757564]),([8246395695609325085456,31686324612592604077392,50936239340386733784119,43283188315915629835775,8559137126443356465056],[5355639676264872064679,19551019719277290351926,29409415015565343081414,22754517169455774752303,1611999600678727644032],[-3743640075586144420647,-18458660992827251840477,-37676437530091539925116,-40879934980270024325493,-19530517968098319464239]),([-117863735024633331524816,-535280574471958901542607,-1022350473432978885191479,-1048025942503664163723307,-438753381462641692128520],[-73886144581624196425563,-329355816573867926192668,-618742568800922170076806,-624675835928630381891161,-251236586924313946972623],[-251236586924313946972623,-931060203115631591464929,-1429300291896329702615693,-1139913539669275458731555,-129033924844311459026708]),([-277777596845320490191,-1252041276547267347349,-2375539053221551137311,-2420492407081859394140,-997591074339787012166],[-162556848388453488406,-773751349817032501628,-1536816745756435227245,-1630411534990834127209,-741439436716934623796],[-578882588328481135390,-2029449548662252505150,-2879507961445074637699,-2022847776271273012118,147532661556964879617]),([-117863735024633331524816,-535280574471958901542607,-1022350473432978885191479,-1048025942503664163723307,-438753381462641692128520],[-73886144581624196425563,-329355816573867926192668,-618742568800922170076806,-624675835928630381891161,-251236586924313946972623],[-69547217526255040004464,-198475300383127125404555,-183970021132119974374619,-6725420776869597454176,191855721593696901576996]),([1],[],[]),([8246395695609325085456,31686324612592604077392,50936239340386733784119,43283188315915629835775,8559137126443356465056],[5355639676264872064679,19551019719277290351926,29409415015565343081414,22754517169455774752303,1611999600678727644032],[1611999600678727644032,1092358726450038511449,-8267022514526196843702,-18125417810814249573190,-17918518367419591820207]),([-277777596845320490191,-1252041276547267347349,-2375539053221551137311,-2420492407081859394140,-997591074339787012166],[-162556848388453488406,-773751349817032501628,-1536816745756435227245,-1630411534990834127209,-741439436716934623796],[]),([-18413284425670970096,-82831206686945803736,-156883798850554806672,-159594940276888217253,-65498617672025596145],[-18413284425670970096,-82831206686945803736,-156883798850554806672,-159594940276888217253,-65498617672025596145],[-37450663344020456753,-138312897426411615631,-211359138067116487052,-167441547165167517528,-17406932902766838581])],[[],[3224888801552779917,11697246026600652453,17439608550525551110,13308838767393737231,681240949825639953],[37450663344020456753,138312897426411615631,211359138067116487052,167441547165167517528,17406932902766838581],[],[],[39537710277675350773,156063794177046509072,259013075193092561970,229110034817751380493,56944643180442189354],[2603084261619307215,10267290097337873134,17025614951477405091,15044335229791570578,3719782901982585955],[],[1130857644,4547904641,7708953969,6991630686,1951956038],[10117934681391522992246,39766387330881365448731,65671199904785063484569,57738107744031518385780,13914776802708228529735],[21715360488736297357696,79060858268917120602823,118487837681678352027743,91156736027551963735543,5721583152829464561121],[-292801783676809098980,-856779391807959195119,-850177619416979702087,-138667349728864726331,726415249885446015007]],1,[1,4,7,7,3,1]⟩
def D238 : Reduced := ⟨[([],[3639767,13331615,20145906,15696041,1266321],[]),([27973446304244049763393072372398436,140553520517324719759405186395547676,290907292196277761217532335397392139,319148458501738706541534509965966524,156020169077959278958352111273210032],[27973446304244049763393072372398436,140553520517324719759405186395547676,290907292196277761217532335397392139,319148458501738706541534509965966524,156020169077959278958352111273210032],[12774517744826386125055249690912029,122930181143315778607784790723486891,342691652171687776660193158694595751,451878890806682806848041263295750202,296841409596500894278366399864933657]),([11483643791683154821671544683934736,45088320526452936927398041332860089,74372203003791686284176447096778099,65293407806748340685785847018875460,15617497554305239020168545018865954],[9345590665602477587661769860044713,35875464957717089083773652256194508,57602650304949709449514484222221710,48873014698490692488509462906055189,9567698128891931296004398404959490],[20392027775104352308838896236091496,83297116268399684210571640673265105,143610415672246258338572349954330492,132786086026033837325737852123198486,40143379092031675527504441589888668]),([],[],[]),([],[3639767,13331615,20145906,15696041,1266321],[9523632,36948535,60091789,51834478,11246176]),([27973446304244049763393072372398436,140553520517324719759405186395547676,290907292196277761217532335397392139,319148458501738706541534509965966524,156020169077959278958352111273210032],[-6084966393893812882055684608745116,186015962151184979113158136042250,46600377410227858367786442470718284,90877610264881618093787884395538170,84188058913949044850788319313371257],[-37773697465872371462115034978695223,-112902523402729539004514382598706122,-118150351806848201122908622532692144,-30247008125164647455454025221769216,84606627908836620232619041650750804]),([27973446304244049763393072372398436,140553520517324719759405186395547676,290907292196277761217532335397392139,319148458501738706541534509965966524,156020169077959278958352111273210032],[-6084966393893812882055684608745116,186015962151184979113158136042250,46600377410227858367786442470718284,90877610264881618093787884395538170,84188058913949044850788319313371257],[]),([27973446304244049763393072372398436,140553520517324719759405186395547676,290907292196277761217532335397392139,319148458501738706541534509965966524,156020169077959278958352111273210032],[-5666397399006237500224962271365569,33549023013680045086495397855510545,162618899739321610024229039567123485,258558322446170705257298005760605427,206568384288658036545522395942817284],[-199460263942837887920692108523270824,-675460730396642559988034357463637269,-907119115095916824047739175482491207,-572922577028431133689088462976241874,142262963465355526444619613739904516]),([27973446304244049763393072372398436,140553520517324719759405186395547676,290907292196277761217532335397392139,319148458501738706541534509965966524,156020169077959278958352111273210032],[-5666397399006237500224962271365569,33549023013680045086495397855510545,162618899739321610024229039567123485,258558322446170705257298005760605427,206568384288658036545522395942817284],[-77498507563016471607788754231204344,-219721004944223028698311013002701003,-199838366853576493948425475892242514,40466084148969354097354968407857,219342902033484422670577645633729313]),([1],[],[]),([27973446304244049763393072372398436,140553520517324719759405186395547676,290907292196277761217532335397392139,319148458501738706541534509965966524,156020169077959278958352111273210032],[27973446304244049763393072372398436,140553520517324719759405186395547676,290907292196277761217532335397392139,319148458501738706541534509965966524,156020169077959278958352111273210032],[-77498507563016471607788754231204344,-219721004944223028698311013002701003,-199838366853576493948425475892242514,40466084148969354097354968407857,219342902033484422670577645633729313]),([11483643791683154821671544683934736,45088320526452936927398041332860089,74372203003791686284176447096778099,65293407806748340685785847018875460,15617497554305239020168545018865954],[9345590665602477587661769860044713,35875464957717089083773652256194508,57602650304949709449514484222221710,48873014698490692488509462906055189,9567698128891931296004398404959490],[4320794257431032748948090885007343,21194923329056761485946735330045813,43093848808853935061659058750121653,46611747512332558633499310541174679,22121032943086627284054951964990617])],[[],[12774517744826386125055249690912029,122930181143315778607784790723486891,342691652171687776660193158694595751,451878890806682806848041263295750202,296841409596500894278366399864933657],[20392027775104352308838896236091496,83297116268399684210571640673265105,143610415672246258338572349954330492,132786086026033837325737852123198486,40143379092031675527504441589888668],[],[9523632,36948535,60091789,51834478,11246176],[-37773697465872371462115034978695223,-112902523402729539004514382598706122,-118150351806848201122908622532692144,-30247008125164647455454025221769216,84606627908836620232619041650750804],[],[-199460263942837887920692108523270824,-675460730396642559988034357463637269,-907119115095916824047739175482491207,-572922577028431133689088462976241874,142262963465355526444619613739904516],[-77498507563016471607788754231204344,-219721004944223028698311013002701003,-199838366853576493948425475892242514,40466084148969354097354968407857,219342902033484422670577645633729313],[],[-77498507563016471607788754231204344,-219721004944223028698311013002701003,-199838366853576493948425475892242514,40466084148969354097354968407857,219342902033484422670577645633729313],[4320794257431032748948090885007343,21194923329056761485946735330045813,43093848808853935061659058750121653,46611747512332558633499310541174679,22121032943086627284054951964990617]],1,[1,4,7,7,3,1]⟩
def D239 : Reduced := ⟨[([],[3173,10139,12265,5955,-4591],[]),([-1327464618818448178824,-5386711056709082451854,-9221111348847977546179,-8457958377956536914021,-2476122715890937931363],[-1327464618818448178824,-5386711056709082451854,-9221111348847977546179,-8457958377956536914021,-2476122715890937931363],[2178248327356212872471,9784798825062051505865,18509194462410870907660,18807068850945595966552,7694805407065096281863]),([-1239209709459190530355,-9401590401908445514831,-24229186271139073661238,-30684781968744979412746,-19104943239480321025444],[4235132084896215982988,12747611540042124845013,13565285588122937425175,3855811708871314928844,-9143634595699754222641],[-8764314219674853168497,-21636274912749965572310,-11125944996095064071642,16743312463060110122299,37140377666350885164254]),([],[3173,10139,12265,5955,-4591],[-11964,-42645,-62018,-45463,355]),([],[],[]),([-1327464618818448178824,-5386711056709082451854,-9221111348847977546179,-8457958377956536914021,-2476122715890937931363],[-1327464618818448178824,-5386711056709082451854,-9221111348847977546179,-8457958377956536914021,-2476122715890937931363],[4398711940065902640991,16236570184015653401002,24793561627542482288423,19620918560374104690343,2010844133534222358097]),([67449571291006271521,259113899105655364121,416416703413723668337,353726191404503260887,69787175081032505832],[100537619075431754658,363137101740717677603,538220955178967802164,406932892109136798680,15359593638422190585],[-291035679395282853437,-1017440447629699436046,-1437418686112856106977,-1002018340556167510149,85209282154564431729]),([-1327464618818448178824,-5386711056709082451854,-9221111348847977546179,-8457958377956536914021,-2476122715890937931363],[-507493867710192469315,-1599334184565867144503,-1881981906524320435113,-836181213674426512345,819970751108255709509],[-3505712946174661051295,-15171509881771133957719,-27730305811258848453839,-27265027228902132880573,-10170928122956034213226]),([67449571291006271521,259113899105655364121,416416703413723668337,353726191404503260887,69787175081032505832],[100537619075431754658,363137101740717677603,538220955178967802164,406932892109136798680,15359593638422190585],[]),([-1239209709459190530355,-9401590401908445514831,-24229186271139073661238,-30684781968744979412746,-19104943239480321025444],[4235132084896215982988,12747611540042124845013,13565285588122937425175,3855811708871314928844,-9143634595699754222641],[37140377666350885164254,157325824885078393825513,281618918577206161722088,271108588660551260221420,94677820535992545370463]),([1],[],[]),([-1327464618818448178824,-5386711056709082451854,-9221111348847977546179,-8457958377956536914021,-2476122715890937931363],[-507493867710192469315,-1599334184565867144503,-1881981906524320435113,-836181213674426512345,819970751108255709509],[4398711940065902640991,16236570184015653401002,24793561627542482288423,19620918560374104690343,2010844133534222358097])],[[],[2178248327356212872471,9784798825062051505865,18509194462410870907660,18807068850945595966552,7694805407065096281863],[-8764314219674853168497,-21636274912749965572310,-11125944996095064071642,16743312463060110122299,37140377666350885164254],[-11964,-42645,-62018,-45463,355],[],[4398711940065902640991,16236570184015653401002,24793561627542482288423,19620918560374104690343,2010844133534222358097],[-291035679395282853437,-1017440447629699436046,-1437418686112856106977,-1002018340556167510149,85209282154564431729],[-3505712946174661051295,-15171509881771133957719,-27730305811258848453839,-27265027228902132880573,-10170928122956034213226],[],[37140377666350885164254,157325824885078393825513,281618918577206161722088,271108588660551260221420,94677820535992545370463],[],[4398711940065902640991,16236570184015653401002,24793561627542482288423,19620918560374104690343,2010844133534222358097]],1,[1,4,7,7,3,1]⟩
def D240 : Reduced := ⟨[([],[-1287237459,-5327960213,-9314921386,-8746164087,-2802341948],[]),([-7857016711495509275527165082524,-31934811161962920489753066891809,-54763328554651582222233567938878,-50331387368539082910520092560461,-14854897431788210831935941995773],[-7857016711495509275527165082524,-31934811161962920489753066891809,-54763328554651582222233567938878,-50331387368539082910520092560461,-14854897431788210831935941995773],[11282092236878519239340854786631,42093434488707008756176742035358,65195489698566670626266861706596,52664120403909401905180606157749,6881277470887759931391382944477]),([-5348262419625649787170467806985666841308946,-20395904288596632708218666608281831330777535,-32483177830684203277919993808944008021819634,-27266482392833707844147165216900979337917000,-4957768359586623296911023299115055347001369],[-2256327110967083082425956991409040885476144,-8681791077551701086295346283731215316566528,-13979640304850356801599622419247823054045329,-11905293367985422144437496314250479429805642,-2387894092742237435823596206351679042882456],[5479829401400804140568107021928304998715258,19009362471046798282791748158548291300264687,26537005097477807440790198550426722951384969,18096807369193590948875219927864430154243221,-2171736822914323975879280602432065997039361]),([966077547071479470420462361312315729509992,3191336815204075582803677094372836310037879,4107001169948560981357947784216092935717726,2356826249907750465780853948003158737934199,-997145389905966440463204619660836034458249],[1619705570660814667475185299068203538630193,6331346449980196039694881413713033033093188,10389359305710242214859854590601974718435982,9062757909039064718926959301969660301313692,2094789918752600264281306195915789921374553],[-1912809744650451839017475309504092660138096,-6867141605632476310913269763115752172278849,-10090643896066197369055419793635016285517963,-7524206127826410332983221546375035816259666,-131566981775154353397639214942638157406312]),([-7857016711495509275527165082524,-31934811161962920489753066891809,-54763328554651582222233567938878,-50331387368539082910520092560461,-14854897431788210831935941995773],[-7857016711495509275527165082524,-31934811161962920489753066891809,-54763328554651582222233567938878,-50331387368539082910520092560461,-14854897431788210831935941995773],[7973619960900450900544559051296,35319555368984813565991925909291,65973963053047244570235588502621,66247500870218244707845207126790,26253592918071671696294190751176]),([],[],[]),([966077547071479470420462361312315729509992,3191336815204075582803677094372836310037879,4107001169948560981357947784216092935717726,2356826249907750465780853948003158737934199,-997145389905966440463204619660836034458249],[1619705570660814667475185299068203538630193,6331346449980196039694881413713033033093188,10389359305710242214859854590601974718435982,9062757909039064718926959301969660301313692,2094789918752600264281306195915789921374553],[-4351117029719683346707263187324830806850697,-15441245181901287475945385768326171463434547,-22311823286138362611873884376945319470574012,-16179463493543381779546785095059034160991531,390494060039026490259444507870611494307577]),([-5348262419625649787170467806985666841308946,-20395904288596632708218666608281831330777535,-32483177830684203277919993808944008021819634,-27266482392833707844147165216900979337917000,-4957768359586623296911023299115055347001369],[-2256327110967083082425956991409040885476144,-8681791077551701086295346283731215316566528,-13979640304850356801599622419247823054045329,-11905293367985422144437496314250479429805642,-2387894092742237435823596206351679042882456],[2960368326883412351346871600633987798426490,13100655028594766047350238774284156044723855,24449710259040242313450166648213470038208970,24530864048488402594981614191687049091785137,9699379449345333133877730994310497648159643]),([-29179292137484159683164640526405071998055096,-104846052277676981622901550508877724347021380,-154251118798833097553903201876570932205300888,-115248523614119485778411893123373423214451812,-2352767668197314153854808499804017564596261],[-32096890655931613357594022438030699505423416,-103775544785789890553863028016962169876332360,-128401900062689365972985190728004449953558057,-66560886419023453411651954351747068507307486,41781932666314033948862652456459545221718666],[]),([-29179292137484159683164640526405071998055096,-104846052277676981622901550508877724347021380,-154251118798833097553903201876570932205300888,-115248523614119485778411893123373423214451812,-2352767668197314153854808499804017564596261],[-32096890655931613357594022438030699505423416,-103775544785789890553863028016962169876332360,-128401900062689365972985190728004449953558057,-66560886419023453411651954351747068507307486,41781932666314033948862652456459545221718666],[110542988277724857470702276123765388085259290,415345428641612584353499272468460497907578325,649186644201702117604268975830290990510123598,531173120544945122195094839979537182996666589,78598696097603188156775392869979931788198997]),([1],[],[]),([],[-1287237459,-5327960213,-9314921386,-8746164087,-2802341948],[1903099385,7715015774,13192698848,12086223792,3520822108])],[[],[11282092236878519239340854786631,42093434488707008756176742035358,65195489698566670626266861706596,52664120403909401905180606157749,6881277470887759931391382944477],[5479829401400804140568107021928304998715258,19009362471046798282791748158548291300264687,26537005097477807440790198550426722951384969,18096807369193590948875219927864430154243221,-2171736822914323975879280602432065997039361],[-1912809744650451839017475309504092660138096,-6867141605632476310913269763115752172278849,-10090643896066197369055419793635016285517963,-7524206127826410332983221546375035816259666,-131566981775154353397639214942638157406312],[7973619960900450900544559051296,35319555368984813565991925909291,65973963053047244570235588502621,66247500870218244707845207126790,26253592918071671696294190751176],[],[-4351117029719683346707263187324830806850697,-15441245181901287475945385768326171463434547,-22311823286138362611873884376945319470574012,-16179463493543381779546785095059034160991531,390494060039026490259444507870611494307577],[2960368326883412351346871600633987798426490,13100655028594766047350238774284156044723855,24449710259040242313450166648213470038208970,24530864048488402594981614191687049091785137,9699379449345333133877730994310497648159643],[],[110542988277724857470702276123765388085259290,415345428641612584353499272468460497907578325,649186644201702117604268975830290990510123598,531173120544945122195094839979537182996666589,78598696097603188156775392869979931788198997],[],[1903099385,7715015774,13192698848,12086223792,3520822108]],1,[1,4,7,7,3,1]⟩
def D241 : Reduced := ⟨[([],[-6795878013987,-25738126344524,-40638337605298,-33717307599661,-5614808329795],[]),([3566062993614268167977761908337613006,18109104264490785983164802115486548017,37768305029103549056623949016939758647,41682067805413442320767204681747260995,20624139547010458130331966300922762497],[3566062993614268167977761908337613006,18109104264490785983164802115486548017,37768305029103549056623949016939758647,41682067805413442320767204681747260995,20624139547010458130331966300922762497],[-11045888763538429600098779481482728360,-45079583350275233504378436142729058952,-77645639956945636338792500141932695321,-71715910687143451996965827354754242580,-21589078329408153187204785700392314364]),([-3747420603440708791313059041365506634099406881062529,-15252535474358193440435153360894994776150534392552684,-26195072614449787921503742974771954835115816009432055,-24115933841101392615517470572188399822866662513785799,-7166335305578208823553804456672100396426772832995699],[-1516561042522505137932767696931026929163307601035472,-6246746188732505765326815845414385437779278091343832,-10865799061916956464931965740315700399329287497730425,-10145887579743022904033893828630816764565630756787162,-3184842872614818623259554335712978551013560986451745],[5415702433533022276639845680147458255949660266478802,20228599733562457030213787161401496613262192645980360,31376427472104056054061841739032718855102177325520013,25398147307745143609368491353232732516066671164430427,3390133471064823166039019299467240733888264049112027]),([242162208085178160467135278540853786454735220665930,1025489248481272353115826216347908113132121948990270,1835120105165781705930847335228507752098545386902926,1766091583165386028729680044924906201193950337570171,616147541706086363438950727555865573273603172890265],[-105519309247314882338349989400612688075096021970089,-218406951052332495006477048254250861726099559808947,16386924475142935130881160833577439152728144988214,420908857948195689183651530959536880995740453950783,608779209148383633109173658102840087697695657021496],[-193483314978422989376070391324734065692820265022391,-947066945998474440770249553536188498321421231422739,-1922463156210063546521461591201014887262077324799801,-2076661358564133599950876467817747296099088302413429,-982764542769291836080989107117851874516563609245831]),([3566062993614268167977761908337613006,18109104264490785983164802115486548017,37768305029103549056623949016939758647,41682067805413442320767204681747260995,20624139547010458130331966300922762497],[3566062993614268167977761908337613006,18109104264490785983164802115486548017,37768305029103549056623949016939758647,41682067805413442320767204681747260995,20624139547010458130331966300922762497],[964938782397695056872819399469551867,-3620070640333381204629739975266907886,-20215907609000582123103898230955647866,-33122763451058221884058815328706073605,-27139026534536924505580164474598325984]),([],[],[]),([242162208085178160467135278540853786454735220665930,1025489248481272353115826216347908113132121948990270,1835120105165781705930847335228507752098545386902926,1766091583165386028729680044924906201193950337570171,616147541706086363438950727555865573273603172890265],[-105519309247314882338349989400612688075096021970089,-218406951052332495006477048254250861726099559808947,16386924475142935130881160833577439152728144988214,420908857948195689183651530959536880995740453950783,608779209148383633109173658102840087697695657021496],[-533796499753213301851778589813175054646743991789641,-2509171332633761410378929808267712005405843919382899,-4933514208530388053135291544026925776034763464432347,-5188998936568043597988431670006868530211762816866146,-2313210602871076714967463482177170223562958461127681]),([-3747420603440708791313059041365506634099406881062529,-15252535474358193440435153360894994776150534392552684,-26195072614449787921503742974771954835115816009432055,-24115933841101392615517470572188399822866662513785799,-7166335305578208823553804456672100396426772832995699],[-1516561042522505137932767696931026929163307601035472,-6246746188732505765326815845414385437779278091343832,-10865799061916956464931965740315700399329287497730425,-10145887579743022904033893828630816764565630756787162,-3184842872614818623259554335712978551013560986451745],[562577730825890168053504705652528083085845894610784,4029725026421424085329703714974107501259598047781176,10147918694878563324013678470195490415800167195613672,12687832794714618717632555962513250365101023106354009,7757694267476775857809035278163981507951720630427626]),([-760499996718191980503192599953764780384641441402297,-1269954216312607239226862576904089438198258812139917,1204582789171670405603174321080804903732957022683048,4618606573535729413549538601700180896634480651980276,5555615937631249070630470049568854831454723253221712],[1462991231642308942547321675027689438975550322755991,8054043256414762557367851928705884432399198668229878,17726174213334187597988815333968039915346354432102512,20355807687680818783524642033481515868849977039812242,10860186098138721419481417476134269540338422435778747],[]),([-760499996718191980503192599953764780384641441402297,-1269954216312607239226862576904089438198258812139917,1204582789171670405603174321080804903732957022683048,4618606573535729413549538601700180896634480651980276,5555615937631249070630470049568854831454723253221712],[1462991231642308942547321675027689438975550322755991,8054043256414762557367851928705884432399198668229878,17726174213334187597988815333968039915346354432102512,20355807687680818783524642033481515868849977039812242,10860186098138721419481417476134269540338422435778747],[6492625301726768727711401497437528766274965854463148,19654385272557633859711943340227495453260498723228583,21195459148531585591727875106929427819522967714812974,6493694121527700765942831879257433009276396419233183,-13588246295531037492126372931888411720990727534499216]),([1],[],[]),([],[-6795878013987,-25738126344524,-40638337605298,-33717307599661,-5614808329795],[9160250939329,34151478840324,52843423187561,42627254555690,5489656338145])],[[],[9578250783472028530233186819440034137,33850911844152330848971667152624378030,48614232607636784590366461849040094141,34884761112826205858733987734765336252,-1398727493790221116976091479371287868],[5304570160507472348850947426565414708883699182557035,18994789413669388472353275431280204616174604966069852,27807993650824936645361917480347929091588436797529450,20610399699389789249570990973070667950572496868479781,176509367377327676577738847914909154435601159839139],[2230859560918203653380291344434479704936099280027057,9005789285625687675108337515480609338371256301208852,15329273552532831456571777234456254435786528511701630,13970046261358369711483576743557583058301031756998637,3981492432963390200294250120959121845413211846543954],[74982709395170331257395068289665033050951665231855,31464813207088004396114813544261033460034730673174,-453652793439370126364598889052794300424794305472928,-943931397004501101355097224120565355480621362703888,-907781833374121504823594038828186841465611944013976],[2223491228360500923050514274981454219360191764158288,9323997472727369796594714505609973870597457480369795,16521591424162517192385641012887235011613397409419464,15737201114145089369975103431781334972215496387831966,5304570160507472348850947426565414708883699182557035],[],[],[-3184842872614818623259554335712978551013560986451745,-11222810447936769355105449645920887274890936344771508,-16047153919571224597490064504576464419315648813818383,-11428101046386773897884914609675149457765639407431790,591358961898567034255230821491881111524947797431927],[],[-5614808329795,-15663355305193,-13565531964041,1334679296733,16872882610276],[67614376837467600927617998836639547475044149363086,349673000308770125882491803673625565686235909834117,738665078190315609449264889378186275402074592244906,823223455782218557136429464103186558433843268129441,415295894169960643733103266778106022004875391999105]],1,[1,4,7,7,3,1]⟩
def D242 : Reduced := ⟨[([],[-7913956192089790067014858356338987,-47090862666265771101215187454014416,-108473480450481464248472570773648427,-128473095526599563929509887222304533,-72276816557030684893971789194030086],[]),([-5856071321975338890158856625358027788462435772289526197534793057805453,-24752130384425576670340033155205384714661589693821656313642094697303672,-44210868107948973517001372175613020466890085647045624921749756493515541,-42465051369518843359015122949235689596895493794116965867328615383909099,-14720628201246160607741713619623651261103612984215488361580672232340298],[-5856071321975338890158856625358027788462435772289526197534793057805453,-24752130384425576670340033155205384714661589693821656313642094697303672,-44210868107948973517001372175613020466890085647045624921749756493515541,-42465051369518843359015122949235689596895493794116965867328615383909099,-14720628201246160607741713619623651261103612984215488361580672232340298],[544081997221168358615097792509542197397632960383752621165648299776144,1942095003448859428933213210522544293975049095354238692644990849837089,2830175113916907130793567626438707345600411222593340491903559491208060,2081810390571507926785079875482046021683773366429809717163689738005982,-5600570701887613071985470752111136955288905602727418920897518722044]),([-15685085730776851976012894488287045333267249940615819610094013370114267,-67962958735648831674391431105950810411919107579502464115576611403867917,-124367279097514396851433199317096214472087259461306590538578099048284841,-122422171265004637368400213385268484264711535224949313267146179110272640,-45826332291061366794453910379504333843629283464062734753344942685204163],[-9729048693842277191231493459134330106496957755505818155906293333948135,-43776063356755845258030753306369045555424309633011570320131225059211097,-82930175679642066918255049810249736121080043033391750424793625195375565,-84379779835275788282144810533070750320203485280035119398275609821004411,-34647679441585368239332656197548989538008883461913547623956664725627182],[1706144765288442669231952429106144034039345692058721980307591200222816,6189098446895985347859920132667600288779399793212032161305014363840739,9228688879410536739868464686299129020585880995537033084036425548867459,7044278730398636616486622078065427075011179803262665390271238636143008,362747231154687277235073682970903949413629206050887978694506199992292]),([805927907961913722031341425330802127484730709846298737701867385479,38879938553997354823918976572053874626956874538158575159479449681341,132801736223178993172824931145594091055012277001852932976680754687987,190707791897061919271808063511222838438994883224083059102068808255629,138252919115895638326307192003272675732027996130229389470436713403983],[-42272852795977271125436424490920855848573246079686986923271077540479,-126012630479969899654277932047431765418235007529214662032111365235958,-131017400537873643399858062816960350894820840490435671271306727866054,-32090832810788261305371977473891548990179605065520304214910060229312,95980066319918367200870767512351819883454750050542402547165635863504],[-6152380445379441209907739890375296220969987464935189019851680383772,-26048231174680260890375180276710583751906702865943932692052744396946,-46603899262021287289882855454372484325599488892029460091800249523304,-44841339982980236068675310685312071150828732840781372876386597224631,-15633202877905654973546707874707891535409360142543139202116976027163]),([10133510539056912282372393525604639925430914581093624899944094,37894729736749849109941502842908464513273990001962326800570074,58867737395280521256969470751178073129607465075076534407439402,47754162829135310189731415580519199958232679941003608798337667,6513475048654684310595936997953203366712333409176065708593293],[13479468582787689051566369265262172003677271110958841189118394,49591852260331680652205839676336922690518857360990847758141635,75392943403848019910043625703532280786474191675900948240452333,59273503357746401671566461555672905470022209946003848569140779,5533411021566385525730275352898970120768462856196764999435652],[-707304668089105917008628103234545014121730503979129172954856,-2271575696450154344263295034145471390260725578440110913569181,-2774955198289004235738923014533671794342442330443658156652326,-1387148077226437534188099695723281835008700016958786236832734,979404983252169617502938021967125121618828256453215026170783]),([805927907961913722031341425330802127484730709846298737701867385479,38879938553997354823918976572053874626956874538158575159479449681341,132801736223178993172824931145594091055012277001852932976680754687987,190707791897061919271808063511222838438994883224083059102068808255629,138252919115895638326307192003272675732027996130229389470436713403983],[-42272852795977271125436424490920855848573246079686986923271077540479,-126012630479969899654277932047431765418235007529214662032111365235958,-131017400537873643399858062816960350894820840490435671271306727866054,-32090832810788261305371977473891548990179605065520304214910060229312,95980066319918367200870767512351819883454750050542402547165635863504],[]),([],[],[]),([-5856071321975338890158856625358027788462435772289526197534793057805453,-24752130384425576670340033155205384714661589693821656313642094697303672,-44210868107948973517001372175613020466890085647045624921749756493515541,-42465051369518843359015122949235689596895493794116965867328615383909099,-14720628201246160607741713619623651261103612984215488361580672232340298],[-5856071321975338890158856625358027788462435772289526197534793057805453,-24752130384425576670340033155205384714661589693821656313642094697303672,-44210868107948973517001372175613020466890085647045624921749756493515541,-42465051369518843359015122949235689596895493794116965867328615383909099,-14720628201246160607741713619623651261103612984215488361580672232340298],[655248853584179479381613137808451909616067184409682715660370315580911,2509828557973706796759937205934897926245834513612800768146759246518877,4019008420564408987844567969246809735041684872609216934120823812384589,3397908668441754498620291621851060977871196640851902567405327887889848,649648282882291866309627667056340772660778278806955296739472796858867]),([10133510539056912282372393525604639925430914581093624899944094,37894729736749849109941502842908464513273990001962326800570074,58867737395280521256969470751178073129607465075076534407439402,47754162829135310189731415580519199958232679941003608798337667,6513475048654684310595936997953203366712333409176065708593293],[13479468582787689051566369265262172003677271110958841189118394,49591852260331680652205839676336922690518857360990847758141635,75392943403848019910043625703532280786474191675900948240452333,59273503357746401671566461555672905470022209946003848569140779,5533411021566385525730275352898970120768462856196764999435652],[-380389073548737751236843734946881026845266512951691750666444,-1195851548800597039520199245737543862064530910385908297269609,-1400197569137817418567278011076280991488796348419464737244499,-611537309001603262750355387944318225179250645458634616731454,625818124819076998732527174678944163683280437974909701594459]),([],[-7913956192089790067014858356338987,-47090862666265771101215187454014416,-108473480450481464248472570773648427,-128473095526599563929509887222304533,-72276816557030684893971789194030086],[-24439278136759318754279789146926,1250674764452137713619984928058344,4652116939987771593120674389202501,6878766621645439763721792481731266,5138161483390185031524791236477393]),([-15685085730776851976012894488287045333267249940615819610094013370114267,-67962958735648831674391431105950810411919107579502464115576611403867917,-124367279097514396851433199317096214472087259461306590538578099048284841,-122422171265004637368400213385268484264711535224949313267146179110272640,-45826332291061366794453910379504333843629283464062734753344942685204163],[-9729048693842277191231493459134330106496957755505818155906293333948135,-43776063356755845258030753306369045555424309633011570320131225059211097,-82930175679642066918255049810249736121080043033391750424793625195375565,-84379779835275788282144810533070750320203485280035119398275609821004411,-34647679441585368239332656197548989538008883461913547623956664725627182],[1548929534754114794313953024476726098196718217251511933839836475673926,5880268556529217211095906794160875554049433749200339487290402433465003,9312326326432496699873535206424639684366209342704610403640604712441021,7757796220976494292487596711195802449214202219850371050879870718045051,1333445667226108722776592124525384697767135510266278942423819984803904]),([1],[],[])],[[],[544081997221168358615097792509542197397632960383752621165648299776144,1942095003448859428933213210522544293975049095354238692644990849837089,2830175113916907130793567626438707345600411222593340491903559491208060,2081810390571507926785079875482046021683773366429809717163689738005982,-5600570701887613071985470752111136955288905602727418920897518722044],[1706144765288442669231952429106144034039345692058721980307591200222816,6189098446895985347859920132667600288779399793212032161305014363840739,9228688879410536739868464686299129020585880995537033084036425548867459,7044278730398636616486622078065427075011179803262665390271238636143008,362747231154687277235073682970903949413629206050887978694506199992292],[-6152380445379441209907739890375296220969987464935189019851680383772,-26048231174680260890375180276710583751906702865943932692052744396946,-46603899262021287289882855454372484325599488892029460091800249523304,-44841339982980236068675310685312071150828732840781372876386597224631,-15633202877905654973546707874707891535409360142543139202116976027163],[-707304668089105917008628103234545014121730503979129172954856,-2271575696450154344263295034145471390260725578440110913569181,-2774955198289004235738923014533671794342442330443658156652326,-1387148077226437534188099695723281835008700016958786236832734,979404983252169617502938021967125121618828256453215026170783],[],[],[655248853584179479381613137808451909616067184409682715660370315580911,2509828557973706796759937205934897926245834513612800768146759246518877,4019008420564408987844567969246809735041684872609216934120823812384589,3397908668441754498620291621851060977871196640851902567405327887889848,649648282882291866309627667056340772660778278806955296739472796858867],[-380389073548737751236843734946881026845266512951691750666444,-1195851548800597039520199245737543862064530910385908297269609,-1400197569137817418567278011076280991488796348419464737244499,-611537309001603262750355387944318225179250645458634616731454,625818124819076998732527174678944163683280437974909701594459],[-24439278136759318754279789146926,1250674764452137713619984928058344,4652116939987771593120674389202501,6878766621645439763721792481731266,5138161483390185031524791236477393],[1548929534754114794313953024476726098196718217251511933839836475673926,5880268556529217211095906794160875554049433749200339487290402433465003,9312326326432496699873535206424639684366209342704610403640604712441021,7757796220976494292487596711195802449214202219850371050879870718045051,1333445667226108722776592124525384697767135510266278942423819984803904],[]],1,[1,4,7,7,3,1]⟩
def D243 : Reduced := ⟨[([1],[],[]),([],[46575827,381997263,1012954531,1302529897,828036440],[]),([-4,-12,-13,-4,8],[-4,-12,-13,-4,8],[]),([-2778860978529,-6848151639555,-3484918650211,5371068298880,11821870294979],[-397349643456,-3001882626369,-7723610917123,-9772740606051,-6077125970562],[-397349643456,-3001882626369,-7723610917123,-9772740606051,-6077125970562]),([10194376245,32612914733,39540716197,19329621947,-14604968524],[-6618036517,-28018699798,-50127473339,-48229794048,-16812412762],[-6618036517,-28018699798,-50127473339,-48229794048,-16812412762]),([-4,-12,-13,-4,8],[-4,-12,-13,-4,8],[3,13,23,22,7]),([],[46575827,381997263,1012954531,1302529897,828036440],[236309316,958543413,1640162149,1503694710,439348954]),([],[],[]),([-2778860978529,-6848151639555,-3484918650211,5371068298880,11821870294979],[-397349643456,-3001882626369,-7723610917123,-9772740606051,-6077125970562],[-10979246176,1069123160224,3901972889888,5733765078241,4256313028385]),([10356688569044593374,37867586295221199481,57085987653965588630,44315150025555572808,3347676033412440207],[3697632891165486239,12012071953517083566,14995437435150084831,7964482204598551295,-4594863476266730719],[-780708369812312625,-4522839526338246146,-10262721924196728432,-12034627523958150479,-6659055677879107135]),([10356688569044593374,37867586295221199481,57085987653965588630,44315150025555572808,3347676033412440207],[3697632891165486239,12012071953517083566,14995437435150084831,7964482204598551295,-4594863476266730719],[-3099887696921933120,-10444682012357550927,-13908880261058922989,-8628278147235681598,2414149059365422448]),([10194376245,32612914733,39540716197,19329621947,-14604968524],[-6618036517,-28018699798,-50127473339,-48229794048,-16812412762],[-3927465289,-13328949597,-17964525146,-11431270306,2690571228])],[[],[],[],[-397349643456,-3001882626369,-7723610917123,-9772740606051,-6077125970562],[-6618036517,-28018699798,-50127473339,-48229794048,-16812412762],[3,13,23,22,7],[236309316,958543413,1640162149,1503694710,439348954],[],[-10979246176,1069123160224,3901972889888,5733765078241,4256313028385],[-780708369812312625,-4522839526338246146,-10262721924196728432,-12034627523958150479,-6659055677879107135],[-3099887696921933120,-10444682012357550927,-13908880261058922989,-8628278147235681598,2414149059365422448],[-3927465289,-13328949597,-17964525146,-11431270306,2690571228]],1,[1,4,7,7,3,1]⟩
def D244 : Reduced := ⟨[([-5810057926406495397269040327613857298662635368240530887450413736,-18659872953673232891596549495193668223435624176445005419188175636,-22795647645364923875230833175837499490119034635033204278125138715,-11396225326759422951483273367450060845858493860080270841878802082,8043946325051098996440792698430035373348781908446260228257499489],[-8942117077767400694589372792652858569173854036995149239322111343,-30284648706485081240044342811219859731444630402552885904493176093,-40677158492913718505213664963065090581130932472799576239306712703,-25698999854616861399879774546051108382018916785674063862762518668,6367569982266901412385366042490396761560807593304886882994405266],[]),([1],[],[]),([],[1],[]),([-20215653933892411074634998829518785587834367718895088886872135242,-72706371614835810589603448828495010687149084410733543796076571310,-107109935488973461016650152393635883189429284414684096787023423550,-80200345608067910259740413417174371272080063972052342380465020231,-1891779777076216312160991052872924186641907956307797772800406945],[-20444360876001378847306389924344177966445704237008847654106452896,-76637479588122967506208952158268798851860978020964875173518697180,-119425994525103419414863593307815195396940901007875998683111836732,-97307350414387236153922446736500991398515971861214819000491933179,-13850807259611516421445546585106514873609370361814128521340378674],[538761932071443452158671420828180564469148875669168620921689202,2269647925623420485030006260497714296842597718605948336861798360,4040411433803522600877672979712886936885862325527252044640993373,3867399528540116921465457483338083148719906430529597113134487387,1325265089021624026586741513009420936981677278552391309544836019]),([-61561789570113104314590560867857926277948449229140301729553676342,-233843546737656059435232359804580184720294827673125956897998217410,-370594042611440216642804220837624898398334319616819897945423923378,-309029056049481034355949373528829594321983823472806933621502712485,-53511449261369849373621195287553135307795573490948716312561107751],[-44801709801417565637035872673522298666701339565588724511745734466,-172839269223403361135758124651598797905244550669050011163988532598,-279199571603087953115120271752041645051492292548906374810920408855,-238754330027569568332509203606003453604539093403433977496766128307,-49154981035470668519196390760069028088047433070832389114969653833],[17617366879999796340648852061378777917097195544375775233010418,1490917542336707305946203513222120214557438744701996557074624220,5192816016522547272038554095292049347673130513703642768606145658,7509341735986163920350072285521865066578503199287983919063696494,5483819604584521538313148359391574545250785745427711052795269279]),([-125360664530716890200617160547469408428985091913358995394281972988,-508699911766089214798053345435746485496713404140055390965702196404,-870804908451784637575062764506180823207018219793043425448965237336,-798734999648230106877276278399424274132763971409105018028589881260,-233833955762117825518439500481768051325088686928507969114895613757],[-118767110914327027774756317208231745336148758038164276261515898766,-467021300340410934130320189693559568172844203329338182223438561024,-771697085155838865604109045135842433073481933296901451241717354142,-678957305526020066258609064450853691452572691072713099994368762067,-164228219866953622207408146915480089673791455790921407157084437926],[-1229699174453746699789428512352096327447718071723412756836934428,-785115114192688985944100377734166622916211233794493485160418199,6478532512721120954169175750009440754660919082570241092148955355,14077894777511162236764640313821546423478194153087582048729938615,13854004251457594393709833026043892672011417276686791115707913225]),([-61561789570113104314590560867857926277948449229140301729553676342,-233843546737656059435232359804580184720294827673125956897998217410,-370594042611440216642804220837624898398334319616819897945423923378,-309029056049481034355949373528829594321983823472806933621502712485,-53511449261369849373621195287553135307795573490948716312561107751],[-44801709801417565637035872673522298666701339565588724511745734466,-172839269223403361135758124651598797905244550669050011163988532598,-279199571603087953115120271752041645051492292548906374810920408855,-238754330027569568332509203606003453604539093403433977496766128307,-49154981035470668519196390760069028088047433070832389114969653833],[1438065441696707916924256957037983880806147158068869231375592966,6560411990699256003600215644084518116810888889595008899049696952,12578836184348712618004084416384262968831953344180996261038769226,12940309239930686069641274088729303278077997358082567646159934519,5466202237704521741972499507330195767333688549883335277562258861]),([-20215653933892411074634998829518785587834367718895088886872135242,-72706371614835810589603448828495010687149084410733543796076571310,-107109935488973461016650152393635883189429284414684096787023423550,-80200345608067910259740413417174371272080063972052342380465020231,-1891779777076216312160991052872924186641907956307797772800406945],[-20444360876001378847306389924344177966445704237008847654106452896,-76637479588122967506208952158268798851860978020964875173518697180,-119425994525103419414863593307815195396940901007875998683111836732,-97307350414387236153922446736500991398515971861214819000491933179,-13850807259611516421445546585106514873609370361814128521340378674],[885971128676037455426369828298481610660966760985175948985497907,3775314764799124353572784206097444868591013798278389080638957980,6797799428463301697593276678064475895598438146856382426818834116,6583731259399798140199656364762242618483997572825155313281441474,2344377245238751927887189435475970316720021350822347473056749989]),([],[],[]),([-125360664530716890200617160547469408428985091913358995394281972988,-508699911766089214798053345435746485496713404140055390965702196404,-870804908451784637575062764506180823207018219793043425448965237336,-798734999648230106877276278399424274132763971409105018028589881260,-233833955762117825518439500481768051325088686928507969114895613757],[-118767110914327027774756317208231745336148758038164276261515898766,-467021300340410934130320189693559568172844203329338182223438561024,-771697085155838865604109045135842433073481933296901451241717354142,-678957305526020066258609064450853691452572691072713099994368762067,-164228219866953622207408146915480089673791455790921407157084437926],[-3465680681167743469381850892137886981942614017418183414393663747,-10168335101394262635474161581588268567216505534140791475946673587,-10160321693492784733593291333603152141669898977555161047366846772,-1783384038551461153866223997182744524416782551180220957300386275,8493346801367556639902704640095703705024848388088147334146307982]),([-5810057926406495397269040327613857298662635368240530887450413736,-18659872953673232891596549495193668223435624176445005419188175636,-22795647645364923875230833175837499490119034635033204278125138715,-11396225326759422951483273367450060845858493860080270841878802082,8043946325051098996440792698430035373348781908446260228257499489],[-8942117077767400694589372792652858569173854036995149239322111343,-30284648706485081240044342811219859731444630402552885904493176093,-40677158492913718505213664963065090581130932472799576239306712703,-25698999854616861399879774546051108382018916785674063862762518668,6367569982266901412385366042490396761560807593304886882994405266],[418825642555315604690326898341387686525607578179954265826960642,1607843467277049193406630110414474363467510786366762437272576838,2581742016687570840657722208033583996558500013092254107025717945,2190640256983126104609584418708304093305345592531347361761238102,429059801450451087925349291526163506423159047873584813193149377]),([-58235741704606685756934085518243,-223170575018279045060002004429315,-357576973862360838017946371911897,-302552709637123381451692276190350,-58151379411859194792682740426714],[-58235741704606685756934085518243,-223170575018279045060002004429315,-357576973862360838017946371911897,-302552709637123381451692276190350,-58151379411859194792682740426714],[652630264948919031070602176244,3328310785957142709535356884216,6962534019490770810316698696515,7701971331666350949298016799893,3828745949907344748467472821602])],[[],[],[],[538761932071443452158671420828180564469148875669168620921689202,2269647925623420485030006260497714296842597718605948336861798360,4040411433803522600877672979712886936885862325527252044640993373,3867399528540116921465457483338083148719906430529597113134487387,1325265089021624026586741513009420936981677278552391309544836019],[17617366879999796340648852061378777917097195544375775233010418,1490917542336707305946203513222120214557438744701996557074624220,5192816016522547272038554095292049347673130513703642768606145658,7509341735986163920350072285521865066578503199287983919063696494,5483819604584521538313148359391574545250785745427711052795269279],[-1229699174453746699789428512352096327447718071723412756836934428,-785115114192688985944100377734166622916211233794493485160418199,6478532512721120954169175750009440754660919082570241092148955355,14077894777511162236764640313821546423478194153087582048729938615,13854004251457594393709833026043892672011417276686791115707913225],[1438065441696707916924256957037983880806147158068869231375592966,6560411990699256003600215644084518116810888889595008899049696952,12578836184348712618004084416384262968831953344180996261038769226,12940309239930686069641274088729303278077997358082567646159934519,5466202237704521741972499507330195767333688549883335277562258861],[885971128676037455426369828298481610660966760985175948985497907,3775314764799124353572784206097444868591013798278389080638957980,6797799428463301697593276678064475895598438146856382426818834116,6583731259399798140199656364762242618483997572825155313281441474,2344377245238751927887189435475970316720021350822347473056749989],[],[-3465680681167743469381850892137886981942614017418183414393663747,-10168335101394262635474161581588268567216505534140791475946673587,-10160321693492784733593291333603152141669898977555161047366846772,-1783384038551461153866223997182744524416782551180220957300386275,8493346801367556639902704640095703705024848388088147334146307982],[418825642555315604690326898341387686525607578179954265826960642,1607843467277049193406630110414474363467510786366762437272576838,2581742016687570840657722208033583996558500013092254107025717945,2190640256983126104609584418708304093305345592531347361761238102,429059801450451087925349291526163506423159047873584813193149377],[652630264948919031070602176244,3328310785957142709535356884216,6962534019490770810316698696515,7701971331666350949298016799893,3828745949907344748467472821602]],1,[1,4,7,7,3,1]⟩
def D245 : Reduced := ⟨[([-15229759119142620195106241850846808225293746488620772509614,-56687220252929002186059784107260035575929361842530770511012,-87525721223076607255744923401713391448655543122828719603095,-70388367181251779351693430372970963380245441180690401119615,-8770866525935356372521491443014917408578643165909690570056],[-18931349860714679911094382453187526559287309962283755507647,-76350206885911997734494744675790578440068139716508689648848,-129821648458346342431262407025772179206075194432753377246611,-118165725526269549301810527019237892868748516337314713527095,-33503128943281648577489802852219659347302500732134317279915],[-2134402491064624629427620863979824483324258813547031658421,-9444910095707583462611955820936392143166165363661266900794,-17626049854594733796558064911214164786707183345466433306832,-17683643057090822343808178648635706356971129059409020606283,-6991026157759381313910019023147494011488782792873018804125]),([1],[],[]),([2556601981921479051305788404888035648625398919717538741543,10820202724038971395641619307261160166636978942081256025577,19351611289773256605632214557313179869325178961367592495614,18612536578379362602716352230100319612550658932832177498527,6480750231771352485781064719206338373626442966665446067308],[894831770430184753005096497273148586289255030517256313082,2719532731358714817780693691891239418862246158536283921820,2959476825308292141055724956441256384266497325311291989531,950794415789540414880916203070594590377663133662149491662,-1831639465304550504044914772021316707751432922006260531024],[243525989505920314373979527934770512988201225729930995406,850990102824346292479727148634343919397124115898143345355,1201484196408146711452792257774872198533764477301926342458,836570403385835994858697049129740314408836588785030584503,-72681066482859055767429547648011876868705968845338489431]),([],[1],[]),([2556601981921479051305788404888035648625398919717538741543,10820202724038971395641619307261160166636978942081256025577,19351611289773256605632214557313179869325178961367592495614,18612536578379362602716352230100319612550658932832177498527,6480750231771352485781064719206338373626442966665446067308],[894831770430184753005096497273148586289255030517256313082,2719532731358714817780693691891239418862246158536283921820,2959476825308292141055724956441256384266497325311291989531,950794415789540414880916203070594590377663133662149491662,-1831639465304550504044914772021316707751432922006260531024],[-229106290067410016752949428430166907999913698616818234554,-493250000202980592271303056932127475994308464218151451682,-32431193721622620528783052567369103114737232108206458291,814669508884835838885954427523758979610703328546037985085,1248682472833662620148530920432149193020387126953349304776]),([429001388030735915491007378213565592247078288764701134062851,1533184087830974770044730598611774967779774440458432949039451,2238228506419333045459440959997036417455841821984059156847539,1651215037761797984298745380549419963131591577052879023965669,2758057126033954986209415806173007319567814951432219083892],[186188020955979667561863194262525974078676834787249584701120,693180460858827679982555593553771379484065480121499312645274,1070610225924472605208665788271004454900501909858701420548919,861369332725482606624579036447169757364294697716280265614869,107854158690967433281679540278297479548759875166144120775642],[-85066975593033785565312214024305640270193199994861458903812,-304750349176956248427590438814804737788421375749473476349538,-446442670888766614360183642527624022148339194934536899913961,-331246899331800809137020677995383831308732774159191005754710,-3366556664010775642564280020038572870138120186877997489167]),([-15229759119142620195106241850846808225293746488620772509614,-56687220252929002186059784107260035575929361842530770511012,-87525721223076607255744923401713391448655543122828719603095,-70388367181251779351693430372970963380245441180690401119615,-8770866525935356372521491443014917408578643165909690570056],[-18931349860714679911094382453187526559287309962283755507647,-76350206885911997734494744675790578440068139716508689648848,-129821648458346342431262407025772179206075194432753377246611,-118165725526269549301810527019237892868748516337314713527095,-33503128943281648577489802852219659347302500732134317279915],[3005034645308816130189394997301029467023370245237962822086,11207099629487161567245919593304454454658315263203507424130,17348418858293546483504579988856395826541913660545973260596,14002977540809957730930453552020640367071492621906415804256,1814921044181047110153304930170750834971135056305815220173]),([-215442628236858183257502849249278074918556048148399333190184,-278389290098985130817736328876851302399075770033184105729133,631939716905149011871850314054178642646810407254447245699946,1732490170896300407477153023125032561130404736577412154826279,1886362732996429187925616181295806124891859891411479694480999],[564569095952501550794826886100173296417290172811454341054215,2474327511584841207093165257863836826138287044629662475812319,4576741372356105398932639152622786591499273289424987281888777,4552737190182218109903562097941063621119566003782813063206397,1757262449257608420601069002141958682282960545554593574106869],[-124131060614612287690157932964979193920381577699518668040687,-487708931639970047666895769860959433139026489189610887953938,-805103936931483691554544090035090428249967745101692005718254,-707512283463059889902433001085240191195530000259931895072290,-170091094194723645802007823214061417194753965541681889818073]),([429001388030735915491007378213565592247078288764701134062851,1533184087830974770044730598611774967779774440458432949039451,2238228506419333045459440959997036417455841821984059156847539,1651215037761797984298745380549419963131591577052879023965669,2758057126033954986209415806173007319567814951432219083892],[186188020955979667561863194262525974078676834787249584701120,693180460858827679982555593553771379484065480121499312645274,1070610225924472605208665788271004454900501909858701420548919,861369332725482606624579036447169757364294697716280265614869,107854158690967433281679540278297479548759875166144120775642],[16054069769912096431238766213914693538290434797526666893496,83679762504915183127374715924161903907222728622552359946198,177724884146939376488298503215756410603823519989627620720997,198875534061880988350537680456402094746829149397898254105449,101121045362945881996550980238220333808483634792388125797308]),([],[],[]),([-215442628236858183257502849249278074918556048148399333190184,-278389290098985130817736328876851302399075770033184105729133,631939716905149011871850314054178642646810407254447245699946,1732490170896300407477153023125032561130404736577412154826279,1886362732996429187925616181295806124891859891411479694480999],[564569095952501550794826886100173296417290172811454341054215,2474327511584841207093165257863836826138287044629662475812319,4576741372356105398932639152622786591499273289424987281888777,4552737190182218109903562097941063621119566003782813063206397,1757262449257608420601069002141958682282960545554593574106869],[]),([-39481551362481242466960777415,-147465814671463971980536935322,-228723578831067247991378710941,-185132997102645665139666197939,-24696647673946135911509121439],[-39481551362481242466960777415,-147465814671463971980536935322,-228723578831067247991378710941,-185132997102645665139666197939,-24696647673946135911509121439],[-426081031765280206483765387,-134404987692533745747496495,2736402236243139557411168858,5595119104825945805032014276,5328840894066192070076586331])],[[-2134402491064624629427620863979824483324258813547031658421,-9444910095707583462611955820936392143166165363661266900794,-17626049854594733796558064911214164786707183345466433306832,-17683643057090822343808178648635706356971129059409020606283,-6991026157759381313910019023147494011488782792873018804125],[],[243525989505920314373979527934770512988201225729930995406,850990102824346292479727148634343919397124115898143345355,1201484196408146711452792257774872198533764477301926342458,836570403385835994858697049129740314408836588785030584503,-72681066482859055767429547648011876868705968845338489431],[],[-229106290067410016752949428430166907999913698616818234554,-493250000202980592271303056932127475994308464218151451682,-32431193721622620528783052567369103114737232108206458291,814669508884835838885954427523758979610703328546037985085,1248682472833662620148530920432149193020387126953349304776],[-85066975593033785565312214024305640270193199994861458903812,-304750349176956248427590438814804737788421375749473476349538,-446442670888766614360183642527624022148339194934536899913961,-331246899331800809137020677995383831308732774159191005754710,-3366556664010775642564280020038572870138120186877997489167],[3005034645308816130189394997301029467023370245237962822086,11207099629487161567245919593304454454658315263203507424130,17348418858293546483504579988856395826541913660545973260596,14002977540809957730930453552020640367071492621906415804256,1814921044181047110153304930170750834971135056305815220173],[-124131060614612287690157932964979193920381577699518668040687,-487708931639970047666895769860959433139026489189610887953938,-805103936931483691554544090035090428249967745101692005718254,-707512283463059889902433001085240191195530000259931895072290,-170091094194723645802007823214061417194753965541681889818073],[16054069769912096431238766213914693538290434797526666893496,83679762504915183127374715924161903907222728622552359946198,177724884146939376488298503215756410603823519989627620720997,198875534061880988350537680456402094746829149397898254105449,101121045362945881996550980238220333808483634792388125797308],[],[],[-426081031765280206483765387,-134404987692533745747496495,2736402236243139557411168858,5595119104825945805032014276,5328840894066192070076586331]],1,[1,4,7,7,3,1]⟩
def D246 : Reduced := ⟨[([-6515882668119,-27574317056582,-49311230194477,-47423344779954,-16507221135339],[-16507221135339,-59513001873237,-87976230890791,-66239317752896,-2098318626063],[-1509460810738,-4305112287039,-3983552893850,-132323637700,4174114222707]),([-634640503513,-2530105596810,-4247015529319,-3808076783366,-1010222995229],[-1260824589784,-4864743198348,-7859624317413,-6722455051422,-1385805486945],[]),([526806203124,2661362465000,5529937113536,6085400339408,2993555545697],[98289248014,2859906334629,9474078250762,13451613977441,9634419110977],[-554137652504,-1842293691668,-2397756917540,-1413136936325,526806203124]),([-634640503513,-2530105596810,-4247015529319,-3808076783366,-1010222995229],[-1260824589784,-4864743198348,-7859624317413,-6722455051422,-1385805486945],[-204158174802,-710526834185,-996916295362,-686249393539,72046433767]),([1],[],[]),([],[1],[]),([526806203124,2661362465000,5529937113536,6085400339408,2993555545697],[98289248014,2859906334629,9474078250762,13451613977441,9634419110977],[528131776492,2056301695605,3358550322807,2912649832690,651787100285]),([-4049133325546,-18788263541918,-36547640953134,-38083793413019,-16605510383353],[6739152813294,29851877550859,55761579338093,55993517797175,22190796168784],[2591730239734,8203707674312,9739860134197,4458110406715,-4049133325546]),([-6515882668119,-27574317056582,-49311230194477,-47423344779954,-16507221135339],[-16507221135339,-59513001873237,-87976230890791,-66239317752896,-2098318626063],[224595718543,1672499724882,4278962352887,5397422510503,3341806588033]),([-4049133325546,-18788263541918,-36547640953134,-38083793413019,-16605510383353],[6739152813294,29851877550859,55761579338093,55993517797175,22190796168784],[-303536057949,-383801970723,920412030080,2484772677813,2690019487748]),([],[],[]),([-157224,-729784,-1420016,-1480079,-645750],[-157224,-729784,-1420016,-1480079,-645750],[-86247,-285236,-367826,-212116,87761])],[[-1509460810738,-4305112287039,-3983552893850,-132323637700,4174114222707],[],[-554137652504,-1842293691668,-2397756917540,-1413136936325,526806203124],[-204158174802,-710526834185,-996916295362,-686249393539,72046433767],[],[],[528131776492,2056301695605,3358550322807,2912649832690,651787100285],[2591730239734,8203707674312,9739860134197,4458110406715,-4049133325546],[224595718543,1672499724882,4278962352887,5397422510503,3341806588033],[-303536057949,-383801970723,920412030080,2484772677813,2690019487748],[],[-86247,-285236,-367826,-212116,87761]],1,[1,4,7,7,3,1]⟩
set_option maxRecDepth 4096 in
def coordinates : List Reduced := [D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D233,D234,D235,D236,D237,D238,D239,D240,D241,D242,D243,D244,D245,D246]
def atIndex (n : Nat) := coordinates[n]?.getD D233
end Circles.TwoCenters

-- orchardNormalizeBase.lean
section
namespace Orchard
open Classify.Twelve hiding Triple V
variable {xs : List Triple} {a b c d : V}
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

theorem ordered_third (hp : Packing xs) (h : Appears xs a b c)
    (hd : (a,b,d) ∈ xs) : c = d := by
  obtain ⟨hab,hbd⟩ := (mem_blocks _ _ _).mp (hp.1 hd)
  have first : (a,b) ∈ sides (a,b,d) := List.mem_cons_self
  have no (hba : b < a) : c = d :=
    False.elim (Nat.lt_irrefl a.val (Nat.lt_trans hab hba))
  have rear {i j : V} (q : (i,j,b) ∈ xs) (g : (a,b) ∈ sides (i,j,b)) : c = d :=
    False.elim ((Fin.ne_of_lt hbd)
      (congrArg (fun t : Triple => t.2.2) (unique_incident hp q hd g first)))
  rcases h with h|h|h|h|h|h
  · exact congrArg (fun t : Triple => t.2.2)
      (unique_incident hp h hd List.mem_cons_self first)
  · exact no ((mem_blocks _ _ _).mp (hp.1 h)).1
  · exact rear h (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact rear h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · obtain ⟨l,r⟩ := (mem_blocks _ _ _).mp (hp.1 h)
    exact no (Fin.lt_trans l r)
  · exact no ((mem_blocks _ _ _).mp (hp.1 h)).2
end Orchard
end

-- searchAnchors.lean
section
namespace Circles.Space
open Lean.Grind Classify.Twelve

private theorem bit_union {A B L R : Prop} (h : ¬A → ¬B → L → R) :
    bit L + bit (A ∧ B ∧ L) ≤ bit (A ∧ L) + bit (B ∧ L) + bit (R ∧ L) := by
  unfold bit
  grind

variable {K : Type} [Lean.Grind.Field K] {P Q : Idx → Vec K} {i j : Idx}

theorem union_count (h : noLines Q) (i j : Idx)
    (R : Block Idx → Prop) (n : Nat)
    (hr : ∀ q, ordered q → ¬member i q → ¬member j q → exactRow Q q → R q)
    (right : count (fun r => R (row r) ∧ Events.single near (fun s => zeroRow Q (row s)) r) ≤ n) :
    planes Q + count (throughTwo Q i j) ≤ valence Q i + valence Q j + n := by
  apply Nat.le_trans _ (Nat.add_le_add_left right (valence Q i + valence Q j))
  unfold planes valence Events.score
  rw [← exact715 Q h]
  unfold count
  rw [← sum_add,← sum_add,← sum_add]
  exact sum_mono (fun r => bit_union (hr _ (row_ordered r)))
theorem through_map {f : Idx → Idx} (hf : LabelMap f) (hp : noLines P) (hq : noLines Q)
    (hd : det_map Q P f) (u v : Idx) :
    count (throughTwo Q u v) = count (throughTwo P (f u) (f v)) := by
  exact match_count _ _ (mapsRow f) (fun r _ => hf.row_to r) (fun s _ => hf.row_from s)
    mapsRow.unique_from hf.unique_to (fun _ _ e =>
      and_congr (e u) (and_congr (e v) (hf.exact hq hp hd e)))

namespace Retained
open Orientation

theorem hits_true (r : V) (q : Tri) : hits r q = true ↔ marked q r := by
  simp only [hits,Bool.or_eq_true,beq_iff_eq,marked,_root_.or_assoc]

theorem hit_count (r : V) (S : V → Triple K) :
    ((allLines S).filter (hits r)).length =
    count (fun t => marked (tri t) r ∧ exactLine S t) := by
  rw [allLines,List.filter_map,List.length_map,← indices_count]
  congr 1
  unfold indices
  rw [List.filter_filter]
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Bool.and_eq_true_iff,test_iff,hits_true,and_comm]

theorem count_joint (h : noLines P) {e : Others i} {S : V → Triple K}
    (proj : projects P e S) (u : V) :
    count (throughTwo P i (e.index u)) = ((allLines S).filter (hits u)).length := by
  rw [hit_count]
  apply match_count _ _ (around e)
  · exact fun r hr => around_onto e r hr.1
  · exact fun t _ => around_from e t
  · exact around_unique e
  · exact around_single e
  · intro r t m
    exact (and_iff_right m.1).trans (and_congr (m.2 u) (projected_iff h proj m))

theorem Model.no_overlap (m : Model) :
    ∀ t ∈ m.table, ¬(t.1 ∈ m.extra ∧ t.2.1 ∈ m.extra) := by
  by_cases h : m = .c18_8302
  · subst m
    decide +kernel
  · rw [m.no_other h]
    simp

theorem Model.in_all {m : Model} {S : V → Triple K} (h : m.fits S) :
    m.table ⊆ allLines S := by
  rintro ⟨a,b,c⟩ ht
  have ho := (mem_blocks a b c).mp (m.valid.1.1 ht)
  have hne := Fin.ne_of_lt ho.1
  have h₁ : _root_.Orchard.Appears m.table a b c := Or.inl ht
  apply sorted_member ho.1 ho.2
  intro z
  by_cases ha : a=z
  · subst z
    exact ⟨fun _ => Or.inl rfl,fun _ => by simp only [d3,d2]; grind⟩
  by_cases hb : b=z
  · subst z
    exact ⟨fun _ => Or.inr (Or.inl rfl),fun _ => by simp only [d3,d2]; grind⟩
  rw [h a b z ⟨hne,ha,hb⟩]
  constructor
  · rintro (g|⟨u,v,_⟩)
    · exact Or.inr (Or.inr (_root_.Orchard.ordered_third m.valid.1 g ht))
    · exact False.elim (m.no_overlap _ ht ⟨u,v⟩)
  · rintro (e|e|e)
    · exact False.elim (ha e.symm)
    · exact False.elim (hb e.symm)
    · exact Or.inl (e.symm ▸ h₁)

theorem Marked.joint (A : Marked P i j dropA) (h : NormalizedPair P i j) :
    count (throughTwo P i j) = A.m.joint A.root := by
  let S := firstChart P A.labels
  have c : change S A.pt A.mat :=
    ⟨A.mat_ne,fun x => ⟨_,A.scale_ne x,A.image x⟩⟩
  have fits : A.m.fits S := fun u v w e => (c.same_lines u v w).symm.trans (A.allowed.2.1 _ _ _ e)
  have chart := h.chartA A.labels
  have len : A.m.table.length = (allLines S).length :=
    A.m.valid.2.1.trans (A.level.symm.trans chart.length.symm)
  have hp := same_length_subset (packing_nodup A.m.valid.1) (Model.in_all fits) len
  have q := count_joint h.lines chart.projection A.root
  rw [A.opposite] at q
  exact q.trans (hp.filter (Circles.Space.Retained.hits A.root)).length_eq.symm

end Retained
end Circles.Space
end

-- searchTail.lean
section
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

variable {K : Type} [Lean.Grind.Field K] {P Q : Idx → Vec K} {i j : Idx}
    {pr : Vec K → Triple K} {f : Idx → Idx}
theorem Marked.occupied (A : Marked P i j pr) {u v w : V}
    (ht : distinct3 u v w) (h : A.m.occupied u v w = true) :
    d3 (pr (P (A.labels.index u))) (pr (P (A.labels.index v))) (pr (P (A.labels.index w))) = 0 := by
  have e : change (fun x => pr (P (A.labels.index x))) A.pt A.mat :=
    ⟨A.mat_ne,fun x => ⟨_,A.scale_ne x,A.image x⟩⟩
  apply (e.same_lines u v w).mp
  apply (A.allowed.2.1 u v w ht).mpr
  simp only [Model.occupied,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at h
  rcases h with h|h
  · left
    unfold sort3 at h
    unfold _root_.Orchard.Appears
    split at h
    · split at h
      · exact Or.inl h
      · split at h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · split at h
      · exact Or.inr (Or.inl h)
      · split at h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr ⟨h.1.1,h.1.2,h.2⟩

theorem outside_det (h : noLines Q) {q : Block Idx} (hq : exactRow Q q)
    {u v w z : Idx} (ht : distinct3 u v w)
    (hu : member u q) (hv : member v q) (hw : member w q) (hz : ¬member z q) :
    d4 (Q u) (Q v) (Q w) (Q z) ≠ 0 := by
  obtain ⟨n,hn,he⟩ := hq
  change ∀ k, dot4 n (Q k) = 0 ↔ member k q at he
  have p := plane_iff (h _ _ _ ht) hn ((he _).mpr hu) ((he _).mpr hv) ((he _).mpr hw) (Q z)
  exact fun eq => hz ((he z).mp (p.mpr eq))

theorem down_spec (x : Idx) (h : x ≠ 12) : (down x).castSucc = x := by
  revert x
  decide +kernel

theorem avoid_true {z : Idx} {q : Block Idx} (h : ¬member z q) : avoid z q = true := by
  simp only [avoid,bne_iff_ne,Bool.and_eq_true]
  exact ⟨⟨⟨fun e => h (Or.inl e),fun e => h (Or.inr (Or.inl e))⟩,
    fun e => h (Or.inr (Or.inr (Or.inl e)))⟩,fun e => h (Or.inr (Or.inr (Or.inr e)))⟩

variable (T : Twins P i j)

theorem Twins.allowed_triple (h : NormalizedPair P i j) (hq : noLines Q)
    (ho : f 12 = i) (hl : ∀ u : V, f u.castSucc = T.left.labels.index u)
    (hd : det_map Q P f) {q : Block Idx} (he : exactRow Q q)
    (h₀ : ¬member 12 q) (h₁ : ¬member T.left.root.castSucc q)
    {u v w : Idx} (ht : distinct3 u v w)
    (hu : member u q) (hv : member v q) (hw : member w q) :
    forbidden T.left.m T.right.m T.sync (down u) (down v) (down w) = false := by
  have inv (x : Idx) (hx : member x q) : (down x).castSucc = x :=
    down_spec x (fun g => h₀ (g ▸ hx))
  have e (x : Idx) (hx : member x q) : T.left.labels.index (down x) = f x :=
    (hl _).symm.trans (congrArg f (inv _ hx))
  have g (x : Idx) (hx : member x q) : T.right.labels.index (T.sync (down x)) = f x := by
    refine (T.agree _ ?_).trans (e _ hx)
    intro eq
    have a := inv _ hx
    rw [eq] at a
    exact h₁ (a.symm ▸ hx)
  have u₀ := inv _ hu
  have v₀ := inv _ hv
  have w₀ := inv _ hw
  have tr : distinct3 (down u) (down v) (down w) := by
    exact ⟨fun e => ht.1 (u₀.symm.trans ((congrArg Fin.castSucc e).trans v₀)),
      fun e => ht.2.1 (u₀.symm.trans ((congrArg Fin.castSucc e).trans w₀)),
      fun e => ht.2.2 (v₀.symm.trans ((congrArg Fin.castSucc e).trans w₀))⟩
  have trs : distinct3 (T.sync (down u)) (T.sync (down v)) (T.sync (down w)) := by
    simp only [distinct3,Ne,T.inj.eq_iff]
    exact tr
  apply Bool.eq_false_iff.mpr
  intro z
  rcases (Bool.or_eq_true _ _).mp z with a|b
  · have p := T.left.occupied tr a
    rw [e _ hu,e _ hv,e _ hw] at p
    apply outside_det hq he ht hu hv hw h₀
    rw [hd,ho,h.centerA,d4_a]
    exact p
  · have p := T.right.occupied trs b
    rw [g _ hu,g _ hv,g _ hw] at p
    apply outside_det hq he ht hu hv hw h₁
    rw [hd,hl,T.left.opposite,h.centerB,d4_b]
    rw [p]
    grind


theorem Twins.allowed (h : NormalizedPair P i j) (hq : noLines Q)
    (ho : f 12 = i) (hl : ∀ u : V, f u.castSucc = T.left.labels.index u)
    (hd : det_map Q P f) (q : Block Idx) (ord : Circles.Space.ordered q)
    (h₀ : ¬member 12 q) (h₁ : ¬member T.left.root.castSucc q)
    (he : exactRow Q q) : remain T.left.m T.right.m T.left.root T.sync q = true := by
  have avoid₀ := avoid_true h₀
  have avoid₁ := avoid_true h₁
  have ht := ordered_distinct ord
  have hm : ∀ {u v w}, distinct3 u v w → member u q → member v q → member w q →
      forbidden T.left.m T.right.m T.sync (down u) (down v) (down w) = false :=
    fun {u v w} => T.allowed_triple h hq ho hl hd he h₀ h₁ (u:=u) (v:=v) (w:=w)
  have m₁ : member q.1 q := Or.inl rfl
  have m₂ : member q.2.1 q := Or.inr (Or.inl rfl)
  have m₃ : member q.2.2.1 q := Or.inr (Or.inr (Or.inl rfl))
  have m₄ : member q.2.2.2 q := Or.inr (Or.inr (Or.inr rfl))
  have a := hm ht.1 m₁ m₂ m₃
  have b := hm ⟨ht.1.1,ht.2.1.symm,ht.2.2.1.symm⟩ m₁ m₂ m₄
  have c := hm ⟨ht.1.2.1,ht.2.1.symm,ht.2.2.2.symm⟩ m₁ m₃ m₄
  have d := hm ⟨ht.1.2.2,ht.2.2.1.symm,ht.2.2.2.symm⟩ m₂ m₃ m₄
  simp only [remain,avoid₀,avoid₁,a,b,c,d,Bool.not_false,Bool.and_self]

theorem Twins.tail_count (h : NormalizedPair P i j) (hq : noLines Q) (hf : LabelMap f)
    (ho : f 12 = i) (hl : ∀ u : V, f u.castSucc = T.left.labels.index u)
    (hd : det_map Q P f) {n : Nat}
    (cnt : count (fun r => remain T.left.m T.right.m T.left.root T.sync (row r) = true ∧
      Events.single near (fun s => zeroRow Q (row s)) r) ≤ n) :
    planes Q + T.left.m.joint T.left.root ≤ T.left.m.level + T.right.m.level + n := by
  have v := (relabel hf hq h.lines hd).2
  have b := union_count hq 12 T.left.root.castSucc
    (fun q => remain T.left.m T.right.m T.left.root T.sync q = true) n
    (T.allowed h hq ho hl hd) cnt
  rw [through_map hf h.lines hq hd,v 12,v T.left.root.castSucc,ho,hl,T.left.opposite,
    T.left.joint h,T.left.level,T.right.level] at b
  exact b
end Circles.Space.Retained
end

-- exactTestNormalize.lean
section
namespace Circles.MarkFormula
open Lean.Grind Circles.Space Circles.ExactNormalize

variable {K : Type} [Lean.Grind.Field K]

def raw (r a b c p : V3 K) : V3 K :=
  (vol r p b * vol r a c, vol r a p * vol r c b, vol a b p * vol r a b)

def mark (F : Frame K) (k : K) (p : V3 K) : V3 K :=
  raw (rep F.mat F.kr (0,0,1)) (rep F.mat F.ka (1,0,F.za))
      (rep F.mat F.kb (0,1,F.zb)) (rep F.mat F.kc (1,1,F.zc))
      (rep F.mat k p)

/- Encode the new global height scale in the already verified shear. -/
def recode (F : Frame K) : Frame K :=
  ⟨((1,0,0),(0,1,0),(0,0,1)),1,1,1,-(F.kr*F.kc)/(F.ka*F.kb),F.za,F.zb,F.zc⟩

theorem scale (F : Frame K) (h : F.valid) :
    (recode F).scale * (F.ka*F.kb) = F.kr*F.kc := by
  have hn : F.ka*F.kb ≠ 0 := by unfold Frame.valid at h; grind
  have hv : -(F.kr*F.kc)/(F.ka*F.kb)*(F.ka*F.kb) = -(F.kr*F.kc) := Lean.Grind.Field.div_mul_cancel hn
  simp only [Frame.scale,recode,det3,vol]
  grind

theorem valid {F : Frame K} (h : F.valid) : (recode F).valid := by
  have hn : F.ka*F.kb ≠ 0 := by unfold Frame.valid at h; grind
  have hv : -(F.kr*F.kc)/(F.ka*F.kb)*(F.ka*F.kb) = -(F.kr*F.kc) := Lean.Grind.Field.div_mul_cancel hn
  unfold Frame.valid at h
  simp only [Frame.valid,recode,det3,vol]
  grind

/- The first two entries differ by one scalar from the shared quotient
    coordinates. The third is the same scalar times the sheared height. -/
theorem formula (F : Frame K) (h : F.valid) (k : K) (p : V3 K) :
    mark F k p = scalar (-F.common k) (p.1,p.2.1,(recode F).height p) := by
  have hh : (recode F).height p * (recode F).scale = p.2.2-F.za*p.1-F.zb*p.2.1 :=
    Lean.Grind.Field.div_mul_cancel (Frame.scale_ne (valid h))
  have hv : (recode F).height p * (F.kr*F.kc) =
      (p.2.2-F.za*p.1-F.zb*p.2.1)*(F.ka*F.kb) := by
    rw [← scale F h]
    grind
  simp only [mark, raw, rep_vol, scalar, Frame.common, Frame.scale]
  simp only [vol]
  apply Prod.ext
  · grind
  apply Prod.ext
  · grind
  · grind

theorem pivot_ne {F : Frame K} (h : F.valid) {k : K} (hk : k ≠ 0)
    (first : Bool) (p : V3 K) (hp : pivot first p = 1) :
    pivot first (mark F k p) ≠ 0 := by
  rw [formula F h]
  have hne : -F.common k ≠ 0 := by have := Frame.common_ne h hk; grind
  exact (normalized_scalar first (p.1,p.2.1,(recode F).height p) hp hne).1

theorem aligned {F : Frame K} (h : F.valid) {k : K} (hk : k ≠ 0)
    (first : Bool) (p q : V3 K) (hp : pivot first p = 1)
    (u : K) (he : q = scalar u (mark F k p)) :
    q = scalar (pivot first q) (normalize first ((recode F).rawAt k p)) := by
  rw [(normalized _ (valid h) k hk first p hp).2,he,formula F h]
  have hs : pivot first (scalar u (scalar (-F.common k)
      (p.1,p.2.1,(recode F).height p))) = u*(-F.common k) := by
    cases first <;> simp only [pivot,scalar] at * <;> grind
  rw [hs]
  simp only [scalar,Prod.mk.injEq]
  grind

/- A packed row has two projective charts, each scaled independently.
    The selected pivot is nonzero in the output of the packing. -/
def Packed (F G : Frame K) (p q : Vec K) : Prop :=
  (p = a ∧ q = a) ∨ (p = b ∧ q = b) ∨
  ∃ (k l u v : K) (first : Bool), k ≠ 0 ∧ l ≠ 0 ∧
    pivot first (dropA p) = 1 ∧ pivot first (dropA q) ≠ 0 ∧
    dropA q = scalar u (mark F k (dropA p)) ∧
    dropB q = scalar v (mark G l (dropB p))

theorem row_valid {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {p q : Vec K} (h : Packed F G p q) :
    ValidRow (recode F) (recode G) p q := by
  rcases h with ha | hb | ⟨k,l,u,v,t,hk,hl,hp,hq,h1,h2⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  refine Or.inr (Or.inr ⟨k,l,pivot t (dropA q),t,hk,hl,hq,hp,?_⟩)
  have e := aligned hf hk t (dropA p) (dropA q) hp u h1
  have f := aligned hg hl t (dropB p) (dropB q) hp v h2
  unfold joined
  have hx := congrArg Prod.fst e
  have hy := congrArg (fun z => z.2.1) e
  have hz := congrArg (fun z => z.2.2) e
  have hw := congrArg (fun z => z.2.2) f
  exact Prod.ext hx (Prod.ext hy (Prod.ext hz hw))

theorem determinant {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {x y z t X Y Z T : Vec K}
    (hx : Packed F G x X) (hy : Packed F G y Y)
    (hz : Packed F G z Z) (ht : Packed F G t T) :
    d4 X Y Z T = 0 ↔ d4 x y z t = 0 :=
  det_iff (valid hf) (valid hg) (row_valid hf hg hx) (row_valid hf hg hy)
    (row_valid hf hg hz) (row_valid hf hg ht)
end Circles.MarkFormula
end

-- TwoCentersPack.lean
section
namespace Circles.TwoCenters

open Lean.Grind Space
open ExactNormalize (Frame pivot)
open scoped Classical

variable {K : Type} [Lean.Grind.Field K]

/- Scale the first nonzero coordinate in the common quotient to one.
    The two centers, which have no such coordinate, are left fixed. -/
noncomputable def unitFactor (p : Vec K) : K :=
  if p.1 = 0 then (if p.2.1 = 0 then 1 else p.2.1⁻¹) else p.1⁻¹

noncomputable def unit (p : Vec K) : Vec K := smul4 (unitFactor p) p

theorem nonzero (p : Vec K) : unitFactor p ≠ 0 := by
  unfold unitFactor
  split
  · split
    · grind
    · rename_i h
      have := Lean.Grind.Field.mul_inv_cancel h
      grind
  · rename_i h
    have := Lean.Grind.Field.mul_inv_cancel h
    grind

theorem unit_centers : unit (a : Vec K) = a ∧ unit (b : Vec K) = b := by
  simp [unit,unitFactor,smul4,a,b]
  grind

theorem first {p : Vec K} (h : p.1 ≠ 0) :
    (unit p).1 = 1 ∧ (unit p).2.1 = p.2.1/p.1 := by
  have := Lean.Grind.Field.mul_inv_cancel h
  simp only [unit,unitFactor,if_neg h,smul4,Lean.Grind.Field.div_eq_mul_inv]
  grind

theorem second_unit {p : Vec K} (hx : p.1 = 0) (hy : p.2.1 ≠ 0) :
    direction (unit p) = (0,1) := by
  have := Lean.Grind.Field.mul_inv_cancel hy
  simp only [unit,unitFactor,hx,if_neg hy,smul4,direction,Prod.mk.injEq]
  grind

theorem unit_det (p q r s : Vec K) :
    d4 (unit p) (unit q) (unit r) (unit s) = 0 ↔ d4 p q r s = 0 := by
  unfold unit
  rw [ExactNormalize.smul_det]
  have := nonzero p
  have := nonzero q
  have := nonzero r
  have := nonzero s
  grind

theorem unit_noncol {p q r : Vec K} (h : NoThree p q r) :
    NoThree (unit p) (unit q) (unit r) := by
  obtain ⟨s,hs⟩ := (noThree_iff _ _ _).mp h
  exact (noThree_iff _ _ _).mpr ⟨unit s,fun e => hs ((unit_det _ _ _ _).mp e)⟩

noncomputable def deposit (x y B A c : Vec K) (p : Vec K) :=
  unit (normalize x y B A c p)

variable {P : Idx → Vec K} {i j l m n : Idx}

def target (p : Vec K) : Prop :=
  p.1 = 1 ∨ direction p = (0,1)

theorem target_has_pivot {p : Vec K} (h : target p) :
    ∃ t : Bool, pivot t (dropA p) = 1 := by
  rcases h with h|h
  · exact ⟨true,h⟩
  · exact ⟨false,congrArg Prod.snd h⟩

structure Ready (P : Idx → Vec K) (i j l m n : Idx) : Prop extends NormalizedPair P i j where
  left : direction (P l) = (1,0)
  right : direction (P m) = (0,1)
  third : direction (P n) = (1,1)
  all : ∀ r, r ≠ i → r ≠ j → target (P r)

theorem prepare (hP : noLines P) (hn : i ≠ j) (hi : High P i) (hj : High P j)
    (ok : Valid (P l) (P m) (P j) (P i) (P n)) :
    let Q := fun r => deposit (P l) (P m) (P j) (P i) (P n) (P r)
    det_map P Q id ∧ planes P = planes Q ∧ Ready Q i j l m n := by
  let T := normalize (P l) (P m) (P j) (P i) (P n)
  let Q (r : Idx) := unit (T (P r))
  have hl : noLines Q := fun u v w h => unit_noncol (norm_noThree ok (hP u v w h))
  have he : det_map P Q id := fun _ _ _ _ =>
    ((norm_zero ok _ _ _ _).symm.trans (unit_det _ _ _ _).symm)
  obtain ⟨pv,v⟩ := same_mask he
  obtain ⟨ha,hb,hc,hx,hx',hy,hy'⟩ := anchors ok
  have ha' : Q i = a := (congrArg unit ha).trans unit_centers.1
  have hb' : Q j = b := (congrArg unit hb).trans unit_centers.2
  have targetQ (r) (a : r ≠ i) (b : r ≠ j) : target (Q r) := by
    have h : (T (P r)).1 ≠ 0 ∨ (T (P r)).2.1 ≠ 0 :=
      norm_pencil ok (hP r j i ⟨b,a,Ne.symm hn⟩)
    by_cases e : (T (P r)).1 = 0
    · exact Or.inr (second_unit e (h.resolve_left (not_not_intro e)))
    · exact Or.inl (first e).1
  have pair : NormalizedPair Q i j := by
    refine ⟨hl,hn,ha',hb',?_,?_,?_,?_,?_⟩
    · unfold High at hi ⊢
      rw [← v]
      exact hi
    · unfold High at hj ⊢
      rw [← v]
      exact hj
    · intro r h g
      have := targetQ r h g
      simp only [target,direction,Prod.mk.injEq] at this
      grind
    · intro e
      exact chart hl (project_a e ha') (separated_a hl e ha')
    · intro e
      exact chart hl (project_b e hb') (separated_b hl e hb')
  refine ⟨he,pv,pair,?_,second_unit hy hy',?_,targetQ⟩
  · have h := first hx
    exact Prod.ext h.1 (h.2.trans (by rw [hx',Lean.Grind.Field.div_eq_mul_inv]; grind))
  · have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    change (T (P n)).1 = 1 at h1
    change (T (P n)).2.1 = 1 at h2
    have h3 := first (p:=T (P n)) (by grind)
    exact Prod.ext h3.1 (h3.2.trans (by
      have hv := Lean.Grind.Field.mul_inv_cancel (show (T (P n)).1 ≠ 0 by grind)
      rw [Lean.Grind.Field.div_eq_mul_inv]
      grind))
end Circles.TwoCenters
end

-- TwoCentersMove.lean
section
/- SPDX-License-Identifier: MIT
   Carry both projected charts through a common change of space coordinates.
   The parameters, labels, marks and label permutation do not change. -/

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained
open ExactNormalize (V3 rep Matrix3 dot3 det3 vol)

variable {K : Type} [Lean.Grind.Field K]

def columnBase (u v : V3 K) (h k d : K) : Matrix3 K :=
  ((h*u.1,k*v.1,0),(h*u.2.1,k*v.2.1,0),(h*u.2.2,k*v.2.2,d))

def rowTimes (p : V3 K) (m : Matrix3 K) : V3 K :=
  (p.1*m.1.1+p.2.1*m.2.1.1+p.2.2*m.2.2.1,
   p.1*m.1.2.1+p.2.1*m.2.1.2.1+p.2.2*m.2.2.2.1,
   p.1*m.1.2.2+p.2.1*m.2.1.2.2+p.2.2*m.2.2.2.2)

def comp (m n : Matrix3 K) : Matrix3 K :=
  (rowTimes m.1 n,rowTimes m.2.1 n,rowTimes m.2.2 n)

theorem comp_det (m n : Matrix3 K) : det3 (comp m n) = det3 m * det3 n := by
  simp only [comp,rowTimes,det3,vol]
  grind

theorem eval_comp (m n : Matrix3 K) (x : V3 K) (l k : K) :
    rep (comp m n) (l*k) x = rep m l (rep n k x) := by
  simp only [comp,rowTimes,rep,dot3,Prod.mk.injEq]
  grind

variable (x y c : Vec K)
def alpha := d4 c y b a
def beta := d4 x c b a
def delta := d4 x y b a

def moveMat (proj : Vec K → Space.Triple K) : Matrix3 K :=
  columnBase (proj x) (proj y) (alpha y c) (beta x c) (delta x y)

variable {x y c}
theorem move_det (ok : Valid x y b a c) {proj : Vec K → Space.Triple K}
    (hs : proj = dropA ∨ proj = dropB) : det3 (moveMat x y c proj) ≠ 0 := by
  have eq : det3 (moveMat x y c proj) =
      alpha y c * beta x c * delta x y * d2 (direction x) (direction y) := by
    rcases hs with rfl|rfl <;> simp only [moveMat,columnBase,det3,vol,
      dropA,dropB,d2,direction] <;> grind
  rw [eq,← d4_ba]
  unfold alpha beta delta
  unfold Valid at ok
  grind

/- Before the final row scaling the change of basis is inverted by
    the same three columns on either quotient. -/
theorem projected_inverse (ok : Valid x y b a c) {proj : Vec K → Space.Triple K}
    (hs : proj = dropA ∨ proj = dropB) (p : Vec K) :
    let T := normalize x y b a c p
    rep (moveMat x y c proj) 1 (proj T) = ExactNormalize.scalar (delta x y) (proj p) := by
  let U := cramer x y b a p
  let T := normalize x y b a c p
  obtain ⟨d,h,k⟩ := ok
  have e₁ : T.1 * alpha y c = U.1 := Lean.Grind.Field.div_mul_cancel h
  have e₂ : T.2.1 * beta x c = U.2.1 := Lean.Grind.Field.div_mul_cancel k
  have e₃ : T.2.2.1 * delta x y = U.2.2.1 := Lean.Grind.Field.div_mul_cancel d
  have e₄ : T.2.2.2 * delta x y = U.2.2.2 := Lean.Grind.Field.div_mul_cancel d
  have he : mix x y b a U = smul4 (delta x y) p := recover x y b a p
  change rep _ _ (proj T) = _
  rcases hs with rfl|rfl <;>
    simp only [rep,dot3,moveMat,columnBase,dropA,dropB,ExactNormalize.scalar,
      mix,smul4,b,a,Prod.mk.injEq] at he ⊢ <;> grind

theorem moved_row (ok : Valid x y b a c) {proj : Vec K → Space.Triple K}
    (hs : proj = dropA ∨ proj = dropB) (M : Matrix3 K) (p : Vec K) (k : K) :
    let l := k / (delta x y * unitFactor (normalize x y b a c p))
    rep (comp M (moveMat x y c proj)) l (proj (deposit x y b a c p)) =
      rep M k (proj p) := by
  let q := normalize x y b a c p
  let v := unitFactor q
  let d := delta x y
  let l := k/(d*v)
  have hv : v ≠ 0 := nonzero q
  have hd : d ≠ 0 := ok.1
  have hl : l*(d*v) = k := Lean.Grind.Field.div_mul_cancel (by grind)
  have he : rep (moveMat x y c proj) 1 (proj q) = ExactNormalize.scalar d (proj p) :=
    projected_inverse ok hs p
  have hq : proj (deposit x y b a c p) = ExactNormalize.scalar v (proj q) := by
    rcases hs with rfl|rfl <;> rfl
  change rep _ l _ = _
  rw [hq]
  generalize moveMat x y c proj = N at he ⊢
  generalize proj p = u, proj q = w at he ⊢
  simp only [comp,rowTimes,rep,dot3,ExactNormalize.scalar,Prod.mk.injEq] at he ⊢
  grind

variable {P : Idx → Vec K} {i j : Idx}
noncomputable def move {proj : Vec K → Space.Triple K}
    (ok : Valid x y b a c) (hs : proj = dropA ∨ proj = dropB)
    (A : Marked P i j proj) :
    Marked (fun u => deposit x y b a c (P u)) i j proj where
  m := A.m
  labels := A.labels
  root := A.root
  param := A.param
  mat := comp A.mat (moveMat x y c proj)
  scale u := A.scale u / (delta x y * unitFactor (normalize x y b a c (P (A.labels.index u))))
  opposite := A.opposite
  mem := A.mem
  level := by
    have he : det_map P (fun u => deposit x y b a c (P u)) id :=
      fun _ _ _ _ => (norm_zero ok _ _ _ _).symm.trans (unit_det _ _ _ _).symm
    exact ((same_mask he).2 i).symm.trans A.level
  allowed := A.allowed
  mat_ne := by
    rw [comp_det]
    have := A.mat_ne
    have := move_det ok hs
    grind
  scale_ne u := by
    let d := delta x y * unitFactor (normalize x y b a c (P (A.labels.index u)))
    have hn : delta x y ≠ 0 := ok.1
    have hv := nonzero (normalize x y b a c (P (A.labels.index u)))
    have hd : d ≠ 0 := by unfold d; grind
    have e : A.scale u / d * d = A.scale u := Lean.Grind.Field.div_mul_cancel hd
    have := A.scale_ne u
    change A.scale u / d ≠ 0
    grind
  image u := (A.image u).trans (moved_row ok hs A.mat (P (A.labels.index u)) (A.scale u)).symm

noncomputable def moveTwins (ok : Valid x y b a c) (T : Twins P i j) :
    Twins (fun u => deposit x y b a c (P u)) i j where
  left := move ok (Or.inl rfl) T.left
  right := move ok (Or.inr rfl) T.right
  sync := T.sync
  inj := T.inj
  anchor := T.anchor
  agree := T.agree

end Circles.TwoCenters
end

-- TwoCentersGlue.lean
section
/- SPDX-License-Identifier: MIT
   Two high centers determine all spatial rows up to a common projectivity
   and a nonzero scalar per row. Representatives on a ray can differ. -/

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained Classify.Twelve
open ExactNormalize (Frame pivot rep)

variable {K : Type} [Lean.Grind.Field K] {P : Idx → Vec K} {i j : Idx}

def labels (i : Idx) (e : Others i) (r : Idx) : Idx :=
  if h : r.val < 12 then e.index ⟨r.val,h⟩ else i

theorem labels_ext (i : Idx) (e : Others i) (r : V) : labels i e r.castSucc = e.index r := by
  simp [labels,r.isLt]

theorem labels_ok (i : Idx) (e : Others i) : LabelMap (labels i e) := by
  have inj : Function.Injective (labels i e) := by
    intro u v h
    unfold labels at h
    split at h <;> split at h
    · have eq := congrArg (fun t : V => t.val) (e.inj _ _ h)
      exact Fin.ext eq
    · exact False.elim (e.mem _ h)
    · exact False.elim (e.mem _ h.symm)
    · apply Fin.ext
      have hu : u.val < 13 := u.isLt
      have hv : v.val < 13 := v.isLt
      omega
  exact ⟨fun _ _ a => inj a,onto_finite inj⟩

def join (sel : Bool) (L R : Space.Triple K) : Vec K :=
  (L.1 * pivot sel R, L.2.1 * pivot sel R, L.2.2 * pivot sel R, R.2.2 * pivot sel L)

theorem join_good {F G : Frame K} (hf : F.valid) (hg : G.valid) {p : Vec K}
    {k l : K} (hk : k ≠ 0) (hl : l ≠ 0) (sel : Bool) (hp : pivot sel (dropA p) = 1) :
    let L := MarkFormula.mark F k (dropA p)
    let R := MarkFormula.mark G l (dropB p)
    MarkFormula.Packed F G p (join sel L R) ∧
      pivot sel (dropA (join sel L R)) ≠ 0 := by
  let L := MarkFormula.mark F k (dropA p)
  let R := MarkFormula.mark G l (dropB p)
  have lne : pivot sel L ≠ 0 := MarkFormula.pivot_ne hf hk sel _ hp
  have rne : pivot sel R ≠ 0 := MarkFormula.pivot_ne hg hl sel _ hp
  have hn : pivot sel (dropA (join sel L R)) ≠ 0 := by
    cases sel <;> simp only [pivot,join,dropA] at lne rne ⊢ <;> grind
  refine ⟨Or.inr (Or.inr ⟨k,l,pivot sel R,pivot sel L,sel,hk,hl,hp,hn,?_,?_⟩),hn⟩
  · change dropA (join sel L R) = ExactNormalize.scalar _ L
    simp only [join,dropA,ExactNormalize.scalar,Prod.mk.injEq]
    grind
  · change dropB (join sel L R) = ExactNormalize.scalar _ R
    unfold L R
    rw [MarkFormula.formula F hf, MarkFormula.formula G hg]
    cases sel <;> simp only [join,pivot,dropA,dropB,ExactNormalize.scalar,Prod.mk.injEq] <;> grind

def raw (m : Model) (r : V) (t : K) (i j k : Nat) (u : V) : Space.Triple K :=
  let p := m.points t
  MarkFormula.raw (p r) (p (m.pivot r i)) (p (m.pivot r j)) (p (m.pivot r k)) (p u)

def select (m : Model) (r : V) (u : V) : Bool :=
  !( ((m.blocks r)[1]?.getD []).contains u )

def leftRaw (e : MatchRow) (x : K) (u : V) : Space.Triple K :=
  raw e.a.1 e.a.2 x 0 1 2 u

def rightRaw (e : MatchRow) (y : K) (v : V) : Space.Triple K :=
  raw e.b.1 e.b.2 y (e.sigma[0]?.getD 0) (e.sigma[1]?.getD 0) (e.sigma[2]?.getD 0) v

def array (e : MatchRow) (x y : K) (f : V → V) (u : Idx) : Vec K :=
  if h : u.val < 12 then
    let v : V := ⟨u.val,h⟩
    if v = e.a.2 then b
    else join (select e.a.1 e.a.2 v) (leftRaw e x v) (rightRaw e y (f v))
  else a

theorem external {e : MatchRow} {u : V} (h : u ≠ e.a.2) (x y : K) (f : V → V) :
    array e x y f u.castSucc =
      join (select e.a.1 e.a.2 u) (leftRaw e x u) (rightRaw e y (f u)) := by
  simp [array,u.isLt,h]

def base (m : Model) (r : V) (k : Fin 3) : m.Dir r :=
  ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_trans (by decide) (m.four r))⟩

def index (T : Twins P i j) (k : Fin 3) : Idx :=
  T.leftView.idx (base T.left.m T.left.root k)

theorem independent (h : NormalizedPair P i j) (T : Twins P i j) :
    Valid (P (index T 0)) (P (index T 1)) (P j) (P i) (P (index T 2)) := by
  have diff (s t : Fin 3) (hs : s ≠ t) : d4 (P (index T s)) (P (index T t)) (P j) (P i) ≠ 0 := by
    let r := T.left.root
    have hn := T.left.hits (base T.left.m r s)
    have hm := T.left.hits (base T.left.m r t)
    intro e
    have hh := (T.left_axis h _ _).mpr e
    exact hs (Fin.ext ((Model.same_group T.left.allowed.2 _ _ hn hm).mp hh))
  exact ⟨diff 0 1 (by decide), diff 2 1 (by decide), diff 0 2 (by decide)⟩

theorem ray_eq {p q : Vec K} (hp : target p) (hq : target q) :
    d2 (direction p) (direction q) = 0 ↔ direction p = direction q := by
  simp only [target,d2,direction,Prod.mk.injEq] at hp hq ⊢
  grind

variable {proj : Vec K → Space.Triple K}
def context (A : Marked P i j proj) (l m n : A.Slot) : Frame K :=
  let h (s : A.Slot) := (proj (P (A.labels.index (A.point s)))).2.2
  ⟨A.mat,A.scale A.root,A.scale (A.point l),A.scale (A.point m),A.scale (A.point n),
    h l,h m,h n⟩

theorem context_valid (A : Marked P i j proj) (l m n : A.Slot) :
    (context A l m n).valid :=
  ⟨A.mat_ne,A.scale_ne _,A.scale_ne _,A.scale_ne _,A.scale_ne _⟩

theorem marked_raw (A : Marked P i j proj) (l m n : A.Slot)
    (op : proj (P j) = (0,0,1)) (hp : ∀ q : Vec K, ((proj q).1,(proj q).2.1) = direction q)
    (hl : direction (P (A.labels.index (A.point l))) = (1,0))
    (hm : direction (P (A.labels.index (A.point m))) = (0,1))
    (hn : direction (P (A.labels.index (A.point n))) = (1,1)) (u : V) :
    raw A.m A.root A.param l.val m.val n.val u =
      MarkFormula.mark (context A l m n) (A.scale u) (proj (P (A.labels.index u))) := by
  rw [← hp] at hl hm hn
  simp only [Prod.mk.injEq] at hl hm hn
  unfold raw
  dsimp only
  rw [A.image,A.image,A.image,A.image,A.image,A.opposite,op]
  simp only [context, MarkFormula.mark, Marked.point] at hl hm hn ⊢
  have w (q : Space.Triple K) (x y : K) (hx : q.1 = x) (hy : q.2.1 = y) : q = (x,y,q.2.2) := by
    rw [← hx,← hy]
  have h1 := w _ _ _ hl.1 hl.2
  have h2 := w _ _ _ hm.1 hm.2
  have h3 := w _ _ _ hn.1 hn.2
  conv => lhs; rw [h1,h2,h3]

variable {T : Twins P i j} {e : MatchRow}

abbrev Arranged (T : Twins P i j) :=
  Ready P i j (index T 0) (index T 1) (index T 2)

def F (T : Twins P i j) :=
  let s := base T.left.m T.left.root
  context T.left (s 0) (s 1) (s 2)

def G (H : T.Pairing) :=
  let s := base T.left.m T.left.root
  context T.right (H.perm (s 0)) (H.perm (s 1)) (H.perm (s 2))

theorem F_ok (T : Twins P i j) : (F T).valid := context_valid _ _ _ _
theorem G_ok (H : T.Pairing) : (G H).valid := context_valid _ _ _ _

theorem choose_pivot (h : Arranged T) {u : V} (hu : u ≠ T.left.root) :
    pivot (select T.left.m T.left.root u) (dropA (P (T.left.labels.index u))) = 1 := by
  let s := base T.left.m T.left.root 1
  have h1 := h.all _ (T.left.labels.mem u) (T.left.ne hu)
  have h2 : target (P (T.left.labels.index (T.left.point s))) := h.all _ (T.leftView.avoid s).1 (T.leftView.avoid s).2
  have iff : u ∈ T.left.bag s ↔ direction (P (T.left.labels.index u)) = (0,1) := by
    rw [T.left.has_iff (T.left.hits s),T.left_axis h.toNormalizedPair,h.centerB,h.centerA,
        d4_ba,ray_eq h2 h1]
    change (_ ∧ direction (P (index T 1)) = _) ↔ _
    rw [h.right]
    exact ⟨fun z => z.2.symm,fun z => ⟨hu,z.symm⟩⟩
  have sel : select T.left.m T.left.root u = !(T.left.bag s).contains u := by
    unfold select Marked.bag
    rw [List.getElem?_eq_getElem (show 1 < (T.left.m.blocks T.left.root).length from s.isLt)]
    rfl
  rw [sel]
  by_cases hy : u ∈ T.left.bag s
  · have hh := (iff.mp hy)
    simp only [List.contains_iff_mem.mpr hy,Bool.not_true,pivot,dropA]
    exact congrArg Prod.snd hh
  · have hh := h1.resolve_right (mt iff.mpr hy)
    simp [hy,pivot,dropA,hh]

theorem right_base (H : T.Pairing) (h : Arranged T) (k : Fin 3) :
    direction (P (H.rightView.idx (base T.left.m T.left.root k))) = direction (P (index T k)) := by
  let s := base T.left.m T.left.root k
  have hx := h.all _ (T.leftView.avoid s).1 (T.leftView.avoid s).2
  have hy := h.all _ (H.rightView.avoid s).1 (H.rightView.avoid s).2
  have he := H.linked h.toNormalizedPair s
  rw [h.centerA,h.centerB,d4_ba,ray_eq hx hy] at he
  exact he.symm

theorem left_raw (H : T.Pairing) (h : Arranged T) (he : e.Valid H) (u : V) :
    leftRaw e T.left.param u =
    MarkFormula.mark (F T) (T.left.scale u) (dropA (P (T.left.labels.index u))) := by
  unfold leftRaw
  rw [he.1]
  let s := base T.left.m T.left.root
  have op : dropA (P j) = (0,0,1) := by rw [h.centerB]; rfl
  exact marked_raw T.left (s 0) (s 1) (s 2) op (fun _ => rfl) h.left h.right h.third u

theorem right_raw (H : T.Pairing) (h : Arranged T) (he : e.Valid H) (u : V) (hu : u ≠ T.left.root) :
    rightRaw e T.right.param (T.sync u) =
    MarkFormula.mark (G H) (T.right.scale (T.sync u)) (dropB (P (T.left.labels.index u))) := by
  let s := base T.left.m T.left.root
  have hp (k : Fin 3) : e.sigma[k.val]?.getD 0 = (H.perm (s k)).val := by
    change e.sigma[(s k).val]?.getD 0 = _
    rw [he.2.2.1]
    rfl
  have op : dropB (P i) = (0,0,1) := by rw [h.centerA]; rfl
  have t := marked_raw T.right (H.perm (s 0)) (H.perm (s 1)) (H.perm (s 2)) op
    (fun _ => rfl) ((right_base H h 0).trans h.left) ((right_base H h 1).trans h.right)
    ((right_base H h 2).trans h.third) (T.sync u)
  rw [T.agree u hu] at t
  have u0 : e.sigma[0]?.getD 0 = (H.perm (s 0)).val := hp 0
  have u1 : e.sigma[1]?.getD 0 = (H.perm (s 1)).val := hp 1
  have u2 : e.sigma[2]?.getD 0 = (H.perm (s 2)).val := hp 2
  unfold rightRaw
  rw [he.2.1,u0,u1,u2]
  exact t

def inferred (e : MatchRow) (T : Twins P i j) :=
  array e T.left.param T.right.param T.sync

theorem pack_noncenter (H : T.Pairing) (h : Arranged T) (he : e.Valid H)
    (u : V) (hu : u ≠ T.left.root) :
    MarkFormula.Packed (F T) (G H) (P (T.left.labels.index u)) (inferred e T u.castSucc) ∧
      pivot (select e.a.1 e.a.2 u) (dropA (inferred e T u.castSucc)) ≠ 0 := by
  have hu' : u ≠ e.a.2 := by rw [he.1]; exact hu
  unfold inferred
  rw [external hu',left_raw H h he,right_raw H h he u hu,he.1]
  exact join_good (F_ok T) (G_ok H) (T.left.scale_ne _) (T.right.scale_ne _) _ (choose_pivot h hu)

theorem pack_all (H : T.Pairing) (h : Arranged T) (he : e.Valid H) (u : Idx) :
    MarkFormula.Packed (F T) (G H) (P (labels i T.left.labels u)) (inferred e T u) := by
  by_cases hu : u.val < 12
  · let v : V := ⟨u.val,hu⟩
    change MarkFormula.Packed _ _ (P (labels i T.left.labels v.castSucc)) (inferred e T v.castSucc)
    rw [labels_ext]
    by_cases hr : v = T.left.root
    · refine Or.inr (Or.inl ⟨?_,?_⟩)
      · rw [hr,T.left.opposite,h.centerB]
      · simp [inferred,array,hr,he.1,T.left.root.isLt]
    exact (pack_noncenter H h he v hr).1
  · refine Or.inl ⟨?_,?_⟩
    · simp [labels,hu,h.centerA]
    · simp [inferred,array,hu]

structure Realizes (e : MatchRow) (T : Twins P i j) : Prop where
  det : det_map (inferred e T) P (labels i T.left.labels)
  lines : noLines (inferred e T)
  piv : ∀ u : V, u ≠ e.a.2 →
    pivot (select e.a.1 e.a.2 u) (dropA (inferred e T u.castSucc)) ≠ 0

theorem arranged_replay (H : T.Pairing) (h : Arranged T) (he : e.Valid H) :
    Realizes e T := by
  have hf := F_ok T
  have hg := G_ok H
  have pk := pack_all H h he
  refine ⟨fun u v w z => MarkFormula.determinant hf hg (pk u) (pk v) (pk w) (pk z),?_,?_⟩
  · intro u v w distinct
    have rows (s : Idx) := MarkFormula.row_valid hf hg (pk s)
    apply ExactNormalize.noncollinear (MarkFormula.valid hf) (MarkFormula.valid hg)
      (rows u) (rows v) (rows w)
    apply h.lines
    simp only [distinct3,Ne,(labels_ok i T.left.labels).eq]
    exact distinct
  · intro u hu
    rw [he.1] at hu
    exact (pack_noncenter H h he u hu).2

theorem original_replay (H : T.Pairing) (h : NormalizedPair P i j) (he : e.Valid H) :
    Realizes e T := by
  let x := P (index T 0)
  let y := P (index T 1)
  let c := P (index T 2)
  have ok : Valid x y b a c := by
    have hm := independent h T
    rw [h.centerA,h.centerB] at hm
    exact hm
  let Q := fun r => deposit x y b a c (P r)
  let T' : Twins Q i j := moveTwins ok T
  let H' : T'.Pairing := ⟨H.perm,H.inj,H.onto,H.maps⟩
  have he' : e.Valid H' :=
    ⟨he.1,he.2.1,he.2.2.1,he.2.2.2⟩
  have prep := prepare h.lines h.ne h.highA h.highB (independent h T)
  rw [h.centerA,h.centerB] at prep
  have hh : Arranged T' := prep.2.2
  have r := arranged_replay H' hh he'
  have hd : det_map P Q id := prep.1
  exact ⟨fun u v w z =>
    (r.det u v w z).trans (hd _ _ _ _).symm,r.lines,r.piv⟩

theorem Realizes.count (h : NormalizedPair P i j) (a : Realizes e T) :
    planes (inferred e T) = planes P :=
  (relabel (labels_ok i T.left.labels) a.lines h.lines a.det).1


end Circles.TwoCenters
end

-- TwoCentersPoly.lean
section
/- SPDX-License-Identifier: MIT
   Specialization of a polynomial determinant certificate.
   The raw chart parameter in the second projection is y. -/

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained Classify.Twelve
open FreeFree


namespace Witness
variable {K : Type} [Lean.Grind.Field K]

/- Eliminate the constant coefficient using g(y) = 0. No square-free or
    irreducibility hypotheses on g are needed. -/
def step (b : Int) (bs : Poly) : Nat → Poly → Bool
  | 0, p => p.all (· == 0)
  | _+1, [] => true
  | n+1, a::p =>
    if a == 0 then step b bs n p
    else step b bs n (sub (scale b p) (scale a bs))

def zero (g p : Poly) : Bool :=
  match g with
  | [] => p.all (· == 0)
  | b::bs => b != 0 && step b bs p.length p

theorem step_sound {y : K} {b : Int} {bs : Poly} (he : ev (b::bs) y = 0)
    (hb : (@Int.cast K Lean.Grind.Ring.intCast b) ≠ 0) {n : Nat} {p : Poly} (ht : step b bs n p = true) :
    ev p y = 0 := by
  induction n generalizing p with
  | zero => exact eval_zero ht y
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      rw [step] at ht
      split at ht
      · rename_i h
        have eq := beq_iff_eq.mp h
        rw [ev,eq,ih ht]
        grind
      · have e := ih ht
        rw [eval_sub,eval_scale,eval_scale] at e
        rw [ev] at he ⊢
        grind

theorem zero_sound [Lean.Grind.IsCharP K 0] {g p : Poly} {y : K}
    (he : ev g y = 0) (ht : zero g p = true) : ev p y = 0 := by
  cases g with
  | nil => exact eval_zero ht y
  | cons b bs =>
    simp only [zero,Bool.and_eq_true,bne_iff_ne] at ht
    exact step_sound he (by simpa [Lean.Grind.IsCharP.intCast_eq_zero_iff 0] using ht.1) ht.2

def coeff (p : P5.Z) : Poly := [p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2]
theorem ev_coeff (x : K) (p : P5.Z) : ev (coeff p) x = P5.eval x p := by
  simp only [coeff,ev,P5.eval,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]
    <;> rfl

def chart (m : Model) (U V' : Poly) (u : V) : Space.Triple Poly :=
  let f (z : P5.Z) := hom (scale m.unit U) V' (coeff z)
  let p := m.polys u
  (f p.1,f p.2.1,f p.2.2)

theorem at_chart {U V' : Poly} {x y : K} (hne : ev V' y ≠ 0) (he : x * ev V' y = ev U y)
    (m : Model) (u : V) (hact : m.rank ∈ activeSlice) :
    let p := chart m U V' u
    (ev p.1 y,ev p.2.1 y,ev p.2.2 y) =
      ExactNormalize.scalar ((ev V' y)^4 * m.factor) (m.points x u) := by
  have eq : m.arg x * ev V' y = ev (scale m.unit U) y := by
    rw [eval_scale,Model.arg,Lean.Grind.Semiring.mul_assoc,he] <;> rfl
  have h (z : P5.Z) : ev (hom (scale m.unit U) V' (coeff z)) y =
      (ev V' y)^4 * P5.eval (m.arg x) z := by
    have a := eval_hom eq (coeff z)
    rw [ev_coeff] at a
    change ev V' y * _ = (ev V' y)^5 * _ at a
    rw [show (5:Nat) = 4+1 from rfl,Lean.Grind.Semiring.pow_succ] at a
    grind
  have f := m.poly_rep x u hact
  simp only [chart,h,Model.represents,ExactNormalize.scalar,Prod.mk.injEq] at f ⊢
  grind

def det (p q r : Space.Triple Poly) : Poly :=
  let minor (s t : Poly × Poly) := sub (mul s.1 t.2) (mul s.2 t.1)
  add (sub (mul p.1 (minor q.2 r.2)) (mul q.1 (minor p.2 r.2))) (mul r.1 (minor p.2 q.2))

def value (y : K) (p : Space.Triple Poly) : Space.Triple K := (ev p.1 y,ev p.2.1 y,ev p.2.2 y)

theorem at_det (p q r : Space.Triple Poly) (y : K) :
    ev (det p q r) y = ExactNormalize.vol (value y p) (value y q) (value y r) := by
  simp only [det,value,eval_add,eval_sub,eval_mul,ExactNormalize.vol]
  grind

def normalize (r a b c p : Space.Triple Poly) : Space.Triple Poly :=
  (mul (det r p b) (det r a c), mul (det r a p) (det r c b),
   mul (det a b p) (det r a b))

theorem at_normalize (r a b c p : Space.Triple Poly) (y : K) :
    value y (normalize r a b c p) =
      MarkFormula.raw (value y r) (value y a) (value y b) (value y c) (value y p) := by
  simp only [value,normalize,eval_mul,at_det,MarkFormula.raw]

theorem vol_scaled (u : K) (a b c : Space.Triple K) :
    ExactNormalize.vol (ExactNormalize.scalar u a) (ExactNormalize.scalar u b)
      (ExactNormalize.scalar u c) = u^3 * ExactNormalize.vol a b c := by
  simp only [ExactNormalize.scalar,ExactNormalize.vol]
  grind

def rawPoly (m : Model) (r : V) (U V' : Poly) (i j k : Nat) (u : V) : Space.Triple Poly :=
  let p := chart m U V'
  normalize (p r) (p (m.pivot r i)) (p (m.pivot r j)) (p (m.pivot r k)) (p u)

theorem at_raw [Lean.Grind.IsCharP K 0] {U V' : Poly} {x y : K}
    (hne : ev V' y ≠ 0) (he : x * ev V' y = ev U y)
    (m : Model) (r : V) (i j k : Nat) (u : V) (hact : m.rank ∈ activeSlice) :
    ∃ s : K, s ≠ 0 ∧ value y (rawPoly m r U V' i j k u) =
      ExactNormalize.scalar s (raw m r x i j k u) := by
  have a (p : V) : value y (chart m U V' p) =
      ExactNormalize.scalar ((ev V' y)^4 * m.factor) (m.points x p) := at_chart hne he _ _ hact
  let z := (ev V' y)^4 * m.factor
  refine ⟨z^3 * z^3,?_,?_⟩
  · have hz : (m.factor : K) ≠ 0 := m.factor_ne
    have h4 := pow_ne hne 4
    have hz' : z ≠ 0 := by unfold z; grind
    have := pow_ne hz' 3
    grind
  · simp only [rawPoly,at_normalize,a,raw,MarkFormula.raw,vol_scaled]
    unfold z
    generalize ((ev V' y)^4 * m.factor : K) = w
    simp only [ExactNormalize.scalar,Prod.mk.injEq]
    grind

end Witness

namespace Reduced
open Witness
variable {K : Type} [Lean.Grind.Field K]
variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing} {e : MatchRow}
    {D : Reduced}

def pick {α : Type} (s : Bool) (p : Space.Triple α) : α := if s then p.1 else p.2.1

def resize (D : Reduced) (p : Poly) := hom [0,D.k] [1] p

theorem at_resize (D : Reduced) (p : Poly) (y : K) :
    ev (D.resize p) y = ev p (D.arg y) := by
  have h : D.arg y * ev [1] y = ev [0,D.k] y := by simp only [arg,ev]; grind
  have g := eval_hom h p
  have hn : ev [1] y = 1 := by simp only [ev]; grind
  rw [hn,Lean.Grind.Semiring.one_pow] at g
  unfold resize
  grind

def expanded (D : Reduced) (u v : V) := vect D.resize (D.point u v)

def X (e : MatchRow) (u : V) : Space.Triple Poly :=
  rawPoly e.a.1 e.a.2 e.U e.V 0 1 2 u

def Y (e : MatchRow) (v : V) : Space.Triple Poly :=
  rawPoly e.b.1 e.b.2 [0,1] [1] (e.sigma[0]?.getD 0) (e.sigma[1]?.getD 0)
    (e.sigma[2]?.getD 0) v

def align (g : Poly) (s : Bool) (p : Vec Poly) (L R : Space.Triple Poly) : Bool :=
  let a := pick s (p.1,p.2.1,p.2.2.1)
  let test (h z t : Poly) := zero g (sub (mul h t) (mul a z))
  let l := pick s L
  let r := pick s R
  test p.1 L.1 l && test p.2.1 L.2.1 l && test p.2.2.1 L.2.2 l && test p.2.2.2 R.2.2 r

def agree (D : Reduced) (e : MatchRow) : Bool :=
  let blocks := e.a.1.blocks e.a.2
  (List.finRange blocks.length).all (fun s =>
    let atB := e.sigma[s.val]?.getD 0
    blocks[s.val].all (fun u =>
      let L := X e u
      ((e.b.1.blocks e.b.2)[atB]?.getD []).all (fun v =>
        align e.g (select e.a.1 e.a.2 u) (D.expanded u v) L (Y e v))))

theorem slot (ha : D.agree e = true) (hv : e.Valid H) {u : V} (h : u ≠ T.left.root) :
    align e.g (select e.a.1 e.a.2 u) (D.expanded u (T.sync u)) (X e u) (Y e (T.sync u)) = true := by
  obtain ⟨s,hs⟩ := T.left.has h
  have ht := (H.maps s u).mp hs
  have hl : s.val < (e.a.1.blocks e.a.2).length := by rw [hv.1]; exact s.isLt
  have hm : u ∈ (e.a.1.blocks e.a.2)[s.val] := by
    simp only [hv.1]
    exact hs
  have hn : T.sync u ∈ ((e.b.1.blocks e.b.2)[e.sigma[s.val]?.getD 0]?.getD []) := by
    rw [hv.2.1,hv.2.2.1]
    simp only [Option.getD_some,List.getElem?_eq_getElem (H.perm s).isLt]
    exact ht
  have t := List.all_eq_true.mp ha ⟨s.val,hl⟩ (List.mem_finRange _)
  have z := List.all_eq_true.mp t u hm
  exact List.all_eq_true.mp z _ hn

theorem at_pick (s : Bool) (p : Space.Triple Poly) (y : K) :
    ev (pick s p) y = ExactNormalize.pivot s (value y p) := by
  cases s <;> rfl

theorem pivot_scale (s : Bool) (k : K) (p : Space.Triple K) :
    ExactNormalize.pivot s (ExactNormalize.scalar k p) = k * ExactNormalize.pivot s p := by
  cases s <;> rfl

open ExactNormalize (pivot scalar)
theorem align_sound [Lean.Grind.IsCharP K 0] {g : Poly} {y : K}
    {s : Bool} {p : Vec Poly} {L R : Space.Triple Poly} {A B : Space.Triple K} {k l : K}
    (h : align g s p L R = true) (hg : ev g y = 0)
    (hl : value y L = scalar k A) (hr : value y R = scalar l B)
    (hk : k ≠ 0) (hm : l ≠ 0)
    (hne : pivot s (dropA (join s A B)) ≠ 0) :
    ∃ c : K, vect (fun f => ev f y) p = smul4 c (join s A B) := by
  let z := ev (pick s (p.1,p.2.1,p.2.2.1)) y
  have base : pivot s (dropA (join s A B)) = pivot s A * pivot s B := by
    cases s <;> rfl
  rw [base] at hne
  let a := pivot s A
  let b := pivot s B
  have ct : a*b ≠ 0 := hne
  have eq : z/(a*b) * (a*b) = z := Lean.Grind.Field.div_mul_cancel ct
  have use {w t r : Poly} (q :
      zero g (sub (mul w r) (mul (pick s (p.1,p.2.1,p.2.2.1)) t)) = true) :
      ev w y * ev r y = z * ev t y := by
    have e := zero_sound hg q
    rw [eval_sub,eval_mul,eval_mul] at e
    unfold z
    grind
  simp only [align,Bool.and_eq_true] at h
  have e1 := use h.1.1.1
  have e2 := use h.1.1.2
  have e3 := use h.1.2
  have e4 := use h.2
  rw [at_pick,hl,pivot_scale] at e1 e2 e3
  rw [at_pick,hr,pivot_scale] at e4
  simp only [value,scalar,Prod.mk.injEq] at hl hr
  refine ⟨z/(a*b),?_⟩
  simp only [vect,smul4,join,Prod.mk.injEq]
  unfold a b at eq ct ⊢
  grind

theorem out_hit [Lean.Grind.IsCharP K 0] (ha : D.agree e = true) (hv : e.Valid H)
    (hr : Realizes e T) {u : V} (h : u ≠ T.left.root) :
    ∃ c : K, D.out T.right.param T.sync u.castSucc = smul4 c (inferred e T u.castSucc) := by
  have hn : u ≠ e.a.2 := by rw [hv.1]; exact h
  obtain ⟨k,hk,left⟩ := at_raw hv.2.2.2.1 hv.2.2.2.2.1 e.a.1 e.a.2 0 1 2 u
    (by rw [hv.1]; exact T.left.allowed.2.2)
  have one : ev [1] T.right.param ≠ 0 := by simp only [ev]; grind
  have py : T.right.param * ev [1] T.right.param = ev [0,1] T.right.param := by
    simp only [ev]; grind
  obtain ⟨l,hl,right⟩ := at_raw one py e.b.1 e.b.2 (e.sigma[0]?.getD 0) (e.sigma[1]?.getD 0)
    (e.sigma[2]?.getD 0) (T.sync u)
    (by rw [hv.2.1]; exact T.right.allowed.2.2)
  have hp := hr.piv u hn
  unfold inferred at hp ⊢
  rw [external hn] at hp ⊢
  obtain ⟨c,hc⟩ := align_sound (slot ha hv h) hv.2.2.2.2.2 left right hk hl hp
  refine ⟨c,?_⟩
  unfold leftRaw rightRaw
  rw [← hc]
  simp only [out,expanded,vect,at_resize,rows,Fin.val_castSucc,dif_pos u.isLt]

end Reduced

end Circles.TwoCenters
end

-- TwoCentersSafe.lean
section
/- SPDX-License-Identifier: MIT
   Connect the certified polynomial rows to a one-sided plane test. -/

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained Classify.Twelve FreeFree Witness


namespace Reduced
variable {K : Type} [Lean.Grind.Field K]
variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing} {e : MatchRow}
    {D : Reduced}

def short (p : Vec Poly) : Bool :=
  decide (p.1.length ≤ 5 ∧ p.2.1.length ≤ 5 ∧ p.2.2.1.length ≤ 5 ∧ p.2.2.2.length ≤ 5)

def bounded (D : Reduced) (e : MatchRow) : Bool :=
  D.k != 0 && e.g[0]?.getD 0 != 0 &&
  zero e.g (sub (pow [0,D.k] 5) (D.resize (coeff D.red))) &&
  (List.finRange 12).all fun u => (List.finRange 12).all fun v => short (D.point u v)

def good (D : Reduced) (e : MatchRow) := D.agree e && (!D.fixed || D.bounded e)

theorem reduce_five (p : Poly) (hp : p.length ≤ 5) (y : K) :
    ev p y = P5.eval y (take5 p) := by
  rw [← Witness.ev_coeff]
  match p with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
    simp [take5,Witness.coeff,ev,Lean.Grind.Semiring.mul_zero,
      Lean.Grind.Semiring.add_zero,Lean.Grind.Ring.intCast_zero]
    <;> grind
  | _::_::_::_::_::_::_ =>
    simp only [List.length_cons] at hp
    omega

theorem easy (h : D.bounded e = true) (f : V → V) (u : Idx) (y : K) :
    D.out y f u = vect (P5.eval (D.arg y)) (D.five f u) := by
  have hs : short (D.rows f u) = true := by
    have hv := (Bool.and_eq_true _ _ |>.mp h).2
    unfold rows
    split
    · exact List.all_eq_true.mp (List.all_eq_true.mp hv _ (List.mem_finRange _)) _
        (List.mem_finRange _)
    · rfl
  have hl := _root_.of_decide_eq_true hs
  simp only [out,five,vect,reduce_five _ hl.1,reduce_five _ hl.2.1,
    reduce_five _ hl.2.2.1,reduce_five _ hl.2.2.2]

theorem base_ne [Lean.Grind.IsCharP K 0] {p : Poly} {y : K}
    (hc : p[0]?.getD 0 ≠ 0) (he : ev p y = 0) : y ≠ 0 := by
  intro h
  subst y
  cases p with
  | nil => exact hc rfl
  | cons a p =>
    change a ≠ 0 at hc
    have hn : (@Int.cast K Lean.Grind.Ring.intCast a) ≠ 0 := by simpa [Lean.Grind.IsCharP.intCast_eq_zero_iff 0] using hc
    rw [ev] at he
    grind

theorem specialize [Lean.Grind.IsCharP K 0] {y : K} (ha : D.good e = true)
    (hf : D.fixed = true) (he : ev e.g y = 0) (f : V → V) :
    P5.Valid D.red (D.arg y) ∧ D.arg y ≠ 0 ∧
    ∀ u, D.out y f u = vect (P5.eval (D.arg y)) (D.five f u) := by
  have h : D.bounded e = true := by simpa [good,hf] using (Bool.and_eq_true _ _ |>.mp ha).2
  have a := (Bool.and_eq_true _ _ |>.mp h).1
  simp only [Bool.and_eq_true,bne_iff_ne] at a
  refine ⟨?_,?_,fun u => easy h f u y⟩
  · have z := zero_sound he a.2
    rw [eval_sub,eval_pow,at_resize,ev_coeff] at z
    have t : ev [0,D.k] y = D.arg y := by simp only [ev,arg]; grind
    rw [t] at z
    unfold P5.Valid
    grind
  · have hn := base_ne a.1.2 he
    have hk : (@Int.cast K Lean.Grind.Ring.intCast D.k) ≠ 0 := by simpa [Lean.Grind.IsCharP.intCast_eq_zero_iff 0] using a.1.1
    unfold arg
    grind

theorem outside [Lean.Grind.IsCharP K 0] (ha : D.good e = true) (hv : e.Valid H) (hr : Realizes e T)
    (u : Idx) (h12 : (12 : Idx) ≠ u) (hop : e.a.2.castSucc ≠ u) :
    ∃ c : K, D.out T.right.param T.sync u = smul4 c (inferred e T u) := by
  have hu := down_spec u h12.symm
  have ne : down u ≠ T.left.root := by
    rw [hv.1] at hop
    exact fun h => hop ((congrArg Fin.castSucc h).symm.trans hu)
  rw [← hu]
  exact out_hit (Bool.and_eq_true _ _ |>.mp ha).1 hv hr ne

theorem propagate [Lean.Grind.IsCharP K 0] (ha : D.good e = true) (hv : e.Valid H)
    (hr : Realizes e T) (q : Block Idx) (h : remain e.a.1 e.b.1 e.a.2 T.sync q = true)
    (hz : zeroRow (inferred e T) q) :
    zeroRow (D.out T.right.param T.sync) q := by
  simp only [remain,avoid,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨u,v⟩,_⟩,_⟩,_⟩,_⟩ := h
  obtain ⟨_,h1⟩ := outside ha hv hr _ u.1.1.1 v.1.1.1
  obtain ⟨_,h2⟩ := outside ha hv hr _ u.1.1.2 v.1.1.2
  obtain ⟨_,h3⟩ := outside ha hv hr _ u.1.2 v.1.2
  obtain ⟨_,h4⟩ := outside ha hv hr _ u.2 v.2
  unfold zeroRow at hz ⊢
  rw [h1,h2,h3,h4,ExactNormalize.smul_det,hz]
  grind

end Reduced

def allReduced := Space.Retained.Sync.selectedIds.all (fun i => (atIndex i).good (atPair i))

theorem good_of_all (h : allReduced = true) {n : Nat} {e : MatchRow} {s : List V}
    (r : (n,e,s) ∈ Sync.retained) : (atIndex n).good e = true := by
  have hn := Sync.retained_id r
  obtain ⟨_,rfl⟩ := Sync.retained_eq r
  exact List.all_eq_true.mp h n hn
end Circles.TwoCenters
end

-- exactReducedDefs.lean
section
/- SPDX-License-Identifier: MIT
  A large-integer check of a low-coefficient pseudo-division.
  The mass bound follows the approach of searchPacked.lean. -/
namespace Circles.TwoCenters.Kernel
open Space Space.Retained Classify.Twelve FreeFree

def base : Nat := 820186817651640487320479808367534510238779540102526006236474836166734016865205999870833760242352512045225158774173869894826877890589130978987229877889333678492731896878236182891224254464936050871086340438798130266913122427332418216677813151305680453358955006355665628938266331979307689540884269372365762883678113227136498054422414501840232090872158915536978847443767922315217311444711397048331496139248250188991402851129033493732164230227458717486395514436574417275149404197774547389507462779807727616

def val : Z → Int
  | [] => 0
  | a::p => a + (base:Int)*val p

def mass : Z → Nat
  | [] => 0
  | a::p => a.natAbs + mass p

abbrev P := Int × Nat × Nat

def pack (p : Z) : P := (val p,mass p,p.length)
def plus (a b : P) : P := (a.1+b.1,a.2.1+b.2.1,max a.2.2 b.2.2)
def minus (a b : P) : P := (a.1-b.1,a.2.1+b.2.1,max a.2.2 b.2.2)
def times (a b : P) : P := (a.1*b.1,a.2.1*b.2.1,a.2.2+b.2.2)
def factor (a : Int) (p : P) : P := (a*p.1,a.natAbs*p.2.1,p.2.2)
def power (p : P) : Nat → P
  | 0 => pack [1]
  | n+1 => times (power p n) p
def homogeneous (u v : P) : Z → P
  | [] => pack []
  | a::p => plus (factor a (power v p.length)) (times u (homogeneous u v p))

def acceptsCode (g : Z) (p : P) : Bool :=
  match g with
  | [] => p.1 == 0 && decide (p.2.1 < base)
  | b::bs =>
    let bound := (mass g * b.natAbs)^p.2.2 * p.2.1
    b != 0 && decide (bound < base) &&
      decide (bound * base^(bs.length-1) < (val g).natAbs) &&
      p.1 % val g == 0

def asPoint (m : Model) (U V' : Z) (u : V) : Space.Triple P :=
  let f (z : P5.Z) := homogeneous (factor m.unit (pack U)) (pack V') (Witness.coeff z)
  let p := m.polys u
  (f p.1,f p.2.1,f p.2.2)

def det (p q r : Space.Triple P) : P :=
  let minor (s t : P × P) := minus (times s.1 t.2) (times s.2 t.1)
  plus (minus (times p.1 (minor q.2 r.2)) (times q.1 (minor p.2 r.2))) (times r.1 (minor p.2 q.2))

def normalize (r a b c p : Space.Triple P) : Space.Triple P :=
  (times (det r p b) (det r a c), times (det r a p) (det r c b),
   times (det a b p) (det r a b))

def raw (m : Model) (r : V) (U V' : Poly) (i j k : Nat) (u : V) : Space.Triple P :=
  let p := asPoint m U V'
  normalize (p r) (p (m.pivot r i)) (p (m.pivot r j)) (p (m.pivot r k)) (p u)

def X (e : MatchRow) (u : V) : Space.Triple P :=
  raw e.a.1 e.a.2 e.U e.V 0 1 2 u

def Y (e : MatchRow) (v : V) : Space.Triple P :=
  raw e.b.1 e.b.2 [0,1] [1] (e.sigma[0]?.getD 0) (e.sigma[1]?.getD 0)
    (e.sigma[2]?.getD 0) v

def expanded (D : Reduced) (u v : V) :=
  Reduced.vect (homogeneous (pack [0,D.k]) (pack [1])) (D.point u v)

def align (g : Poly) (s : Bool) (p : Vec P) (L R : Space.Triple P) : Bool :=
  let a := Reduced.pick s (p.1,p.2.1,p.2.2.1)
  let test (h z t : P) := acceptsCode g (minus (times h t) (times a z))
  let l := Reduced.pick s L
  let r := Reduced.pick s R
  test p.1 L.1 l && test p.2.1 L.2.1 l && test p.2.2.1 L.2.2 l && test p.2.2.2 R.2.2 r

def agree (D : Reduced) (e : MatchRow) : Bool :=
  let blocks := e.a.1.blocks e.a.2
  (List.finRange blocks.length).all (fun s =>
    let atB := e.sigma[s.val]?.getD 0
    blocks[s.val].all (fun u =>
      let L := X e u
      ((e.b.1.blocks e.b.2)[atB]?.getD []).all (fun v =>
        align e.g (select e.a.1 e.a.2 u) (expanded D u v) L (Y e v))))

def quick (i : Nat) := agree (atIndex i) (atPair i) &&
  (!(atIndex i).fixed || (atIndex i).bounded (atPair i))

theorem appendAll {xs ys : List Nat} (hx : xs.all quick = true) (hy : ys.all quick = true) :
    (xs ++ ys).all quick = true := by
  rw [List.all_append,hx,hy]; rfl

end Circles.TwoCenters.Kernel
end

-- exactReducedFits.lean
section
/- SPDX-License-Identifier: MIT
  The value and mass identities are adapted from searchPacked.lean.
  The additional length bound controls the number of division steps. -/
namespace Circles.TwoCenters.Kernel
open Lean.Grind FreeFree

theorem val_add (p q : Z) : val (add p q) = val p + val q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,val]
    | cons b q => rw [add,val,val,val,ih]; grind

theorem mass_add (p q : Z) : mass (add p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [add,mass]
  | cons a p ih =>
    cases q with
    | nil => simp [add,mass]
    | cons b q =>
      rw [add,mass,mass,mass]
      have := ih q
      omega

theorem val_scale (a : Int) (p : Z) : val (scale a p) = a*val p := by
  induction p with
  | nil => simp [scale,val]
  | cons b p ih =>
    change val ((a*b)::scale a p) = _
    rw [val,ih,val]
    grind

theorem mass_scale (a : Int) (p : Z) : mass (scale a p) = a.natAbs*mass p := by
  induction p with
  | nil => simp [scale,mass]
  | cons b p ih =>
    change mass ((a*b)::scale a p) = _
    rw [mass,ih,mass,Int.natAbs_mul,Nat.mul_add]

theorem val_sub (p q : Z) : val (sub p q) = val p - val q := by
  rw [sub,val_add,val_scale]
  grind

theorem mass_sub (p q : Z) : mass (sub p q) ≤ mass p + mass q := by
  have h := mass_add p (scale (-1) q)
  simpa [sub,mass_scale] using h

theorem val_mul (p q : Z) : val (mul p q) = val p * val q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih => rw [mul,val_add,val_scale,val,val,ih]; grind

theorem mass_mul (p q : Z) : mass (mul p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [mul,mass]
  | cons a p ih =>
    rw [mul,mass,Nat.add_mul]
    apply Nat.le_trans (mass_add _ _)
    rw [mass_scale,mass]
    omega


theorem length_add (p q : Z) : (add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      have := ih q
      simp only [add,List.length_cons]
      omega

theorem length_scale (a : Int) (p : Z) : (scale a p).length = p.length := by
  simp [scale]

theorem length_sub (p q : Z) : (sub p q).length ≤ max p.length q.length := by
  have := length_add p (scale (-1) q)
  simpa only [sub,length_scale] using this

theorem length_mul (p q : Z) : (mul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    rw [mul]
    apply Nat.le_trans (length_add _ _)
    rw [length_scale,List.length_cons,List.length_cons]
    omega

def Fits (x : P) (p : Z) : Prop :=
  val p = x.1 ∧ mass p ≤ x.2.1 ∧ p.length ≤ x.2.2

variable {x y : P} {p q : Z}
theorem packed (p : Z) : Fits (pack p) p := ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem Fits.plus (a : Fits x p) (b : Fits y q) : Fits (Kernel.plus x y) (add p q) :=
  ⟨by rw [val_add,a.1,b.1]; rfl,
   Nat.le_trans (mass_add p q) (Nat.add_le_add a.2.1 b.2.1),
   Nat.le_trans (length_add p q) (by change _ ≤ max x.2.2 y.2.2; have h := a.2.2; have k := b.2.2; omega)⟩

theorem Fits.minus (a : Fits x p) (b : Fits y q) : Fits (Kernel.minus x y) (sub p q) :=
  ⟨by rw [val_sub,a.1,b.1]; rfl,
   Nat.le_trans (mass_sub p q) (Nat.add_le_add a.2.1 b.2.1),
   Nat.le_trans (length_sub p q) (by change _ ≤ max x.2.2 y.2.2; have h := a.2.2; have k := b.2.2; omega)⟩

theorem Fits.times (a : Fits x p) (b : Fits y q) : Fits (Kernel.times x y) (mul p q) :=
  ⟨by rw [val_mul,a.1,b.1]; rfl,
   Nat.le_trans (mass_mul p q) (Nat.mul_le_mul a.2.1 b.2.1),
   Nat.le_trans (length_mul p q) (Nat.add_le_add a.2.2 b.2.2)⟩

theorem Fits.factor (a : Fits x p) (z : Int) : Fits (Kernel.factor z x) (scale z p) :=
  ⟨by rw [val_scale,a.1];rfl,
   by rw [mass_scale]; exact Nat.mul_le_mul_left _ a.2.1,
   by rw [length_scale]; exact a.2.2⟩

theorem Fits.power (a : Fits x p) (n : Nat) : Fits (Kernel.power x n) (pow p n) := by
  induction n with
  | zero => exact packed [1]
  | succ n ih => exact ih.times a

theorem Fits.homogeneous (a : Fits x p) (b : Fits y q) (f : Z) :
    Fits (Kernel.homogeneous x y f) (hom p q f) := by
  induction f with
  | nil => exact packed []
  | cons d f ih => exact ((b.power f.length).factor d).plus (a.times ih)

end Circles.TwoCenters.Kernel
end

-- exactReducedBound.lean
section
/- SPDX-License-Identifier: MIT
  Faithfulness of the large-integer remainder test.
  All coefficient bounds and the integer divisibility are checked exactly. -/
namespace Circles.TwoCenters.Kernel
open Lean.Grind FreeFree

private theorem positive : 0 < base := by decide +kernel

private theorem left {a : Nat} (ha : 0 < a) (m : Nat) : m ≤ a*m := by
  have := Nat.mul_le_mul_right m ha
  simpa only [Nat.one_mul] using this

private theorem right {a : Nat} (ha : 0 < a) (m : Nat) : m ≤ m*a := by
  rw [Nat.mul_comm]
  exact left ha _

theorem exact_zero {p : Z} (h : val p = 0) (hb : mass p < base) :
    p.all (· == 0) = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [val] at h
    rw [mass] at hb
    have hz : val p = 0 := by
      apply Classical.byContradiction
      intro hn
      have h1 : 0 < (val p).natAbs := by omega
      have eq : (base:Int)*val p = -a := by omega
      have h2 := congrArg Int.natAbs eq
      rw [Int.natAbs_mul,Int.natAbs_neg] at h2
      have he : base * (val p).natAbs = a.natAbs := h2
      have h3 := right h1 base
      omega
    rw [hz] at h
    have ha : a = 0 := by simpa using h
    rw [List.all_cons,ha,ih hz (by omega)]
    rfl

theorem val_le (p : Z) (n : Nat) (h : p.length ≤ n+1) :
    (val p).natAbs ≤ mass p * base^n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [mass,val]
    | cons a p =>
      have e : p = [] := by simpa using h
      subst p
      simp [mass,val]
  | succ n ih =>
    cases p with
    | nil => simp [mass,val]
    | cons a p =>
      rw [List.length_cons] at h
      have hp := ih p (by omega)
      rw [val,mass,Nat.add_mul]
      apply Nat.le_trans (show (a+(base:Int)*val p).natAbs ≤
        a.natAbs+((base:Int)*val p).natAbs by omega)
      refine Nat.add_le_add (right (Nat.pow_pos positive) _) ?_
      rw [Int.natAbs_mul,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ base]
      exact Nat.mul_le_mul_left base hp

theorem tiny {d z : Int} (h : d ∣ z) (hv : z.natAbs < d.natAbs) : z = 0 := by
  obtain ⟨k,rfl⟩ := h
  rw [Int.natAbs_mul] at hv
  by_cases hk : k=0
  · rw [hk,Int.mul_zero]
  · have hp : 0 < k.natAbs := by omega
    exact (Nat.not_le.mpr hv (right hp _)).elim

/- Eliminating the constant term a with divisor b::bs yields the
    transformed tail. The displayed divisibility uses only multiplication. -/
theorem eliminate {b c a : Int} {bs p : Z}
    (h : val (b::bs) ∣ c * val (a::p)) :
    val (b::bs) ∣ c * val (sub (scale b p) (scale a bs)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨c * val p - k * val bs,?_⟩
  rw [val_sub,val_scale,val_scale]
  rw [val,val] at hk
  rw [val]
  grind

theorem stepBound {b c : Int} {bs p : Z} {n M : Nat}
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : val (b::bs) ∣ c * val p)
    (hl : p.length ≤ n + bs.length)
    (hm : c.natAbs * mass p * (mass (b::bs) * b.natAbs)^n ≤ M)
    (hmB : M < base)
    (hD : M * base^(bs.length-1) < (val (b::bs)).natAbs) :
    Witness.step b bs n p = true := by
  induction n generalizing c p with
  | zero =>
    rw [Nat.zero_add] at hl
    rw [Nat.pow_zero,Nat.mul_one] at hm
    have hp : (c * val p).natAbs < (val (b::bs)).natAbs := by
      rw [Int.natAbs_mul]
      apply Nat.lt_of_le_of_lt _ hD
      have e := Nat.mul_le_mul_left c.natAbs (val_le p (bs.length-1) (by omega))
      rw [← Nat.mul_assoc] at e
      exact Nat.le_trans e (Nat.mul_le_mul_right _ hm)
    have ht := tiny hz hp
    have hn : 0 < c.natAbs := by omega
    exact exact_zero (p:=p) ((Int.mul_eq_zero.mp ht).resolve_left hc)
      (Nat.lt_of_le_of_lt (Nat.le_trans (left hn _) hm) hmB)
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      rw [List.length_cons] at hl
      have hn : 0 < b.natAbs := by omega
      have hg : 0 < mass (b::bs) := by rw [mass]; omega
      have hd := eliminate hz
      rw [Nat.pow_succ,Nat.mul_comm _ (mass (b::bs) * b.natAbs),← Nat.mul_assoc] at hm
      rw [Witness.step]
      split
      · rename_i he
        have ha : a = 0 := beq_iff_eq.mp he
        subst a
        rw [val_sub,val_scale,val_scale,Int.zero_mul,Int.sub_zero,← Int.mul_assoc] at hd
        apply ih (c:=c*b) (Int.mul_ne_zero hc hb) hd (by omega)
        apply Nat.le_trans _ hm
        apply Nat.mul_le_mul_right
        rw [Int.natAbs_mul]
        change c.natAbs * b.natAbs * mass p ≤ c.natAbs * (0 + mass p) * (mass (b::bs)*b.natAbs)
        rw [Nat.zero_add,Nat.mul_right_comm]
        exact Nat.mul_le_mul_left _ (left hg _)
      · have hr := length_sub (scale b p) (scale a bs)
        rw [length_scale,length_scale] at hr
        apply ih hc hd (by omega)
        apply Nat.le_trans _ hm
        apply Nat.mul_le_mul_right
        rw [Nat.mul_assoc c.natAbs (mass (a::p))]
        apply Nat.mul_le_mul_left
        have h1 := mass_sub (scale b p) (scale a bs)
        rw [mass_scale,mass_scale] at h1
        apply Nat.le_trans h1
        rw [← Nat.mul_assoc]
        apply Nat.le_trans _ (right hn _)
        rw [mass,mass]
        have hu : b.natAbs * mass p ≤ mass p * (b.natAbs + mass bs) := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
        have hv : a.natAbs * mass bs ≤ a.natAbs * (b.natAbs+mass bs) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul, Nat.add_comm (a.natAbs * _)]
        exact Nat.add_le_add hu hv

theorem acceptsCode_sound {g p : Z} {x : P} (hx : Fits x p) (h : acceptsCode g x = true) :
    Witness.zero g p = true := by
  cases g with
  | nil =>
    simp only [acceptsCode,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at h
    exact exact_zero (hx.1.trans h.1) (Nat.lt_of_le_of_lt hx.2.1 h.2)
  | cons b bs =>
    simp only [acceptsCode,Bool.and_eq_true_iff,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨hb,hm⟩,hd⟩,he⟩ := h
    rw [Witness.zero,Bool.and_eq_true_iff,bne_iff_ne]
    refine ⟨hb,stepBound (c:=1) hb (by decide) ?_ (by omega) ?_ hm hd⟩
    · rw [Int.one_mul,hx.1]
      exact Int.dvd_of_emod_eq_zero he
    · have hp : 0 < b.natAbs := by omega
      have hk : 0 < mass (b::bs) * b.natAbs := Nat.mul_pos (by rw [mass]; omega) hp
      change 1 * _ * _ ≤ _
      rw [Nat.one_mul,Nat.mul_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hk hx.2.2) hx.2.1

end Circles.TwoCenters.Kernel
end

-- exactReduced.lean
section
/- SPDX-License-Identifier: MIT
   Derive the original Boolean test directly, with no change of the
   specialized geometric consequences. -/
namespace Circles.TwoCenters.Kernel
open Space Space.Retained Classify.Twelve FreeFree

def F3 (x : Space.Triple P) (p : Space.Triple Z) : Prop :=
  Fits x.1 p.1 ∧ Fits x.2.1 p.2.1 ∧ Fits x.2.2 p.2.2

def F4 (x : Vec P) (p : Vec Z) : Prop :=
  Fits x.1 p.1 ∧ Fits x.2.1 p.2.1 ∧ Fits x.2.2.1 p.2.2.1 ∧ Fits x.2.2.2 p.2.2.2

theorem fits_chart (m : Model) (U V' : Z) (u : V) :
    F3 (asPoint m U V' u) (Witness.chart m U V' u) := by
  have h := Fits.homogeneous ((packed U).factor m.unit) (packed V')
  exact ⟨h _,h _,h _⟩

theorem fits_det {x y z : Space.Triple P} {p q r : Space.Triple Z}
    (hx : F3 x p) (hy : F3 y q) (hz : F3 z r) :
    Fits (det x y z) (Witness.det p q r) := by
  obtain ⟨h1,h2,h3⟩ := hx
  obtain ⟨h4,h5,h6⟩ := hy
  obtain ⟨h7,h8,h9⟩ := hz
  unfold det Witness.det
  dsimp only
  repeat' first | apply Fits.plus | apply Fits.minus | apply Fits.times | assumption

theorem fits_raw (m : Model) (r : V) (U V' : Z) (i j k : Nat) (u : V) :
    F3 (raw m r U V' i j k u) (Witness.rawPoly m r U V' i j k u) := by
  unfold raw Witness.rawPoly normalize Witness.normalize F3
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals repeat' first | apply Fits.times | apply fits_det | apply fits_chart

theorem fits_expanded (D : Reduced) (u v : V) :
    F4 (expanded D u v) (D.expanded u v) := by
  have h := Fits.homogeneous (packed [0,D.k]) (packed [1])
  exact ⟨h _,h _,h _,h _⟩

theorem fits_pick {x : Space.Triple P} {p : Space.Triple Z} (s : Bool) (h : F3 x p) :
    Fits (Reduced.pick s x) (Reduced.pick s p) := by
  cases s
  · exact h.2.1
  · exact h.1

theorem align_sound {g : Poly} {s : Bool} {p : Vec P} {q : Vec Z}
    {L R : Space.Triple P} {l r : Space.Triple Z}
    (hp : F4 p q) (hl : F3 L l) (hr : F3 R r)
    (h : align g s p L R = true) : Reduced.align g s q l r = true := by
  have a := fits_pick (x:=(p.1,p.2.1,p.2.2.1)) (p:=(q.1,q.2.1,q.2.2.1))
    s ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have b := fits_pick s hl
  have c := fits_pick s hr
  simp only [align,Reduced.align,Bool.and_eq_true_iff] at h ⊢
  exact ⟨⟨⟨acceptsCode_sound ((hp.1.times b).minus (a.times hl.1)) h.1.1.1,
    acceptsCode_sound ((hp.2.1.times b).minus (a.times hl.2.1)) h.1.1.2⟩,
    acceptsCode_sound ((hp.2.2.1.times b).minus (a.times hl.2.2)) h.1.2⟩,
    acceptsCode_sound ((hp.2.2.2.times c).minus (a.times hr.2.2)) h.2⟩

theorem agree_sound {D : Reduced} {e : MatchRow} (h : agree D e = true) :
    D.agree e = true := by
  simp only [agree,Reduced.agree,List.all_eq_true] at h ⊢
  intro s hs u hu v hv
  exact align_sound (fits_expanded D u v)
    (fits_raw e.a.1 e.a.2 e.U e.V 0 1 2 u)
    (fits_raw e.b.1 e.b.2 [0,1] [1] (e.sigma[0]?.getD 0)
      (e.sigma[1]?.getD 0) (e.sigma[2]?.getD 0) v)
    (h s hs u hu v hv)

theorem quick_sound {i : Nat} (h : quick i = true) :
    (atIndex i).good (atPair i) = true := by
  rw [quick,Bool.and_eq_true_iff] at h
  rw [Reduced.good,Bool.and_eq_true_iff]
  exact ⟨agree_sound h.1,h.2⟩

end Circles.TwoCenters.Kernel
end

namespace Circles.TwoCenters.Kernel
def sample0 : List Nat := [233, 234, 235, 236, 237, 238, 239, 240]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem sample0_ok : sample0.all quick = true := by decide +kernel
def sample8 : List Nat := [241, 242, 243, 244, 245, 246]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem sample8_ok : sample8.all quick = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem numerical : (Space.Retained.Sync.selectedIds).all quick = true := by
  rw [show Space.Retained.Sync.selectedIds = (sample0 ++ sample8) from by decide +kernel]
  exact appendAll (sample0_ok) sample8_ok
theorem reduced_table : allReduced = true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact quick_sound (List.all_eq_true.mp numerical i hi)
end Circles.TwoCenters.Kernel
/- SPDX-License-Identifier: MIT
Upper bounds by covering the remaining rows with pairwise incompatible classes.
The cover need not be disjoint and need not describe all actual zero rows. -/

namespace Circles.Space.Buckets
open Lean.Grind

theorem by_cover {n : Nat} {α : Type} (p : Fin n → Prop) (L : List α)
    (W : α → Fin n → Prop)
    (cover : ∀ i, p i → ∃ l ∈ L, W l i)
    (unique : ∀ l ∈ L, ∀ i j, p i → p j → W l i → W l j → i = j) :
    count p ≤ L.length := by
  let M (i : Fin n) (j : Fin L.length) := p i ∧ W (L.get j) i
  have le : count p ≤ sum (fun i => count (M i)) := by
    apply sum_mono
    intro i
    change bit (p i) ≤ count (M i)
    by_cases hi : p i
    · obtain ⟨l,hl,hw⟩ := cover i hi
      obtain ⟨j,rfl⟩ := List.get_of_mem hl
      rw [bit_yes hi,← count_one j]
      exact count_mono fun k hk => hk.symm ▸ (show M i j from ⟨hi,hw⟩)
    · rw [bit_no hi]
      exact Nat.zero_le _
  rw [sum_count_swap M] at le
  have right (j : Fin L.length) : count (fun i => M i j) ≤ 1 :=
    count_at_most_one fun i k hi hk =>
      unique _ (List.get_mem L j) i k hi.1 hk.1 hi.2 hk.2
  exact Nat.le_trans le (Nat.le_trans (sum_mono right)
    (by rw [sum_const,Nat.one_mul] <;> exact Nat.le_refl _))

private theorem pair_or {α : Type} {R : α → α → Prop}
    {L : List α} (h : L.Pairwise R) {u v : α}
    (hu : u ∈ L) (hv : v ∈ L) : u = v ∨ R u v ∨ R v u := by
  induction L with
  | nil => cases hu
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (head v hv'))
    · rcases List.mem_cons.mp hv with e | hv'
      · subst x
        exact Or.inr (Or.inr (head u hu'))
      · exact ih tail hu' hv'

variable {K : Type} [Lean.Grind.Field K] (P : Idx → Vec K)

def apart (q r : Block Idx) : Prop :=
  neighboring q r ∨ ¬(zeroRow P q ∧ zeroRow P r)

private theorem same {i j : Cell}
    (hi : Events.single near (fun s => zeroRow P (row s)) i)
    (hj : Events.single near (fun s => zeroRow P (row s)) j)
    (h : apart P (row i) (row j)) : i = j := by
  apply Classical.byContradiction
  intro he
  rcases h with h|h
  · exact hi.2 j (Ne.symm he) h hj.1
  · exact h ⟨hi.1,hj.1⟩

/-- Covers can include spurious candidate rows. Two rows in a class need
only share three entries or have incompatible vanishing conditions. -/
theorem bound (R : Block Idx → Prop) (B : List (List (Block Idx)))
    (cover : ∀ q, ordered q → R q → zeroRow P q → ∃ L ∈ B, q ∈ L)
    (sep : ∀ L ∈ B, L.Pairwise (apart P)) :
    count (fun r => R (row r) ∧ Events.single near (fun s => zeroRow P (row s)) r)
      ≤ B.length := by
  apply by_cover _ B (fun L r => row r ∈ L)
  · intro r h
    exact cover _ (row_ordered r) h.1 h.2.1
  · intro L hL i j hi hj u v
    rcases pair_or (sep L hL) u v with e|e|e
    · exact row_census.unique i j fun _ h => e ▸ h
    · exact same P hi.2 hj.2 e
    · exact (same P hj.2 hi.2 e).symm

end Circles.Space.Buckets
/- SPDX-License-Identifier: MIT
Greedy grouping with an arbitrary sound incompatibility test. -/

namespace Circles.Space.Buckets
open Lean.Grind

variable {α : Type} (test : α → α → Bool)

def put (q : α) : List (List α) → List (List α)
  | [] => [[q]]
  | L::B => if L.all (test q) then (q::L)::B else L :: put q B

def greedy : List α → List (List α)
  | [] => []
  | q::qs => put test q (greedy qs)

def has (B : List (List α)) (q : α) : Prop := ∃ L ∈ B, q ∈ L

theorem has_put (q r : α) (B : List (List α)) :
    has (put test q B) r ↔ r = q ∨ has B r := by
  induction B with
  | nil => simp [put,has]
  | cons L B ih =>
    rw [put]
    split
    · simp [has,_root_.or_assoc]
    · have hc (D : List (List α)) : has (L::D) r ↔ r ∈ L ∨ has D r := by
        simp [has]
      rw [hc,hc,ih]
      exact or_left_comm

theorem has_greedy (q : α) (L : List α) : has (greedy test L) q ↔ q ∈ L := by
  induction L with
  | nil => simp [greedy,has]
  | cons r L ih => rw [greedy,has_put,ih,List.mem_cons]

theorem put_ok (q : α) (B : List (List α))
    (h : ∀ L ∈ B, L.Pairwise (fun u v => test u v = true)) :
    ∀ L ∈ put test q B, L.Pairwise (fun u v => test u v = true) := by
  induction B with
  | nil => simp [put]
  | cons L B ih =>
    have hh := h L (List.mem_cons_self)
    have ht : ∀ M ∈ B, M.Pairwise (fun u v => test u v = true) :=
      fun M hM => h M (List.mem_cons_of_mem _ hM)
    rw [put]
    split
    · rename_i he
      intro M hM
      rcases List.mem_cons.mp hM with rfl|hm
      · exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp he,hh⟩
      · exact ht _ hm
    · intro M hM
      rcases List.mem_cons.mp hM with rfl|hm
      · exact hh
      · exact ih ht M hm

theorem greedy_ok (L : List α) :
    ∀ B ∈ greedy test L, B.Pairwise (fun u v => test u v = true) := by
  induction L with
  | nil => simp [greedy]
  | cons r L ih => exact put_ok test r _ ih

def mem (i : Idx) (q : Block Idx) : Bool :=
  i == q.1 || i == q.2.1 || i == q.2.2.1 || i == q.2.2.2

def touch (q r : Block Idx) : Bool :=
  let i := q.1
  let j := q.2.1
  let k := q.2.2.1
  let l := q.2.2.2
  (i < j && j < k && k < l) &&
    ((mem i r && mem j r && (mem k r || mem l r)) ||
     (mem k r && mem l r && (mem i r || mem j r)))

theorem touch_sound {q r : Block Idx} (h : touch q r = true) : neighboring q r := by
  rcases q with ⟨i,j,k,l⟩
  have fact (x : Idx) : mem x r = true ↔ member x r := by
    simp [mem,member,_root_.or_assoc]
  simp only [touch,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,fact] at h
  rcases h with ⟨⟨⟨ij,jk⟩,kl⟩,⟨⟨hi,hj⟩,hk | hl⟩|⟨⟨hk,hl⟩,hi | hj⟩⟩
  · exact ⟨i,j,k,by unfold distinct3; simp only [Idx] at *; omega,.inl rfl,.inr (.inl rfl),
      .inr (.inr (.inl rfl)),hi,hj,hk⟩
  · exact ⟨i,j,l,by unfold distinct3; simp only [Idx] at *; omega,.inl rfl,.inr (.inl rfl),
      .inr (.inr (.inr rfl)),hi,hj,hl⟩
  · exact ⟨i,k,l,by unfold distinct3; simp only [Idx] at *; omega,.inl rfl,.inr (.inr (.inl rfl)),
      .inr (.inr (.inr rfl)),hi,hk,hl⟩
  · exact ⟨j,k,l,by unfold distinct3; simp only [Idx] at *; omega,.inr (.inl rfl),.inr (.inr (.inl rfl)),
      .inr (.inr (.inr rfl)),hj,hk,hl⟩

variable {K : Type} [Lean.Grind.Field K] (P : Idx → Vec K)

theorem greedy_bound (R : Block Idx → Prop) (L : List α)
    (block : α → Block Idx)
    (cover : ∀ q, ordered q → R q → zeroRow P q → ∃ u ∈ L, block u = q)
    (sep : ∀ u ∈ L, ∀ v ∈ L, test u v = true → apart P (block u) (block v)) :
    count (fun r => R (row r) ∧ Events.single near (fun s => zeroRow P (row s)) r)
      ≤ (greedy test L).length := by
  have h := bound P R ((greedy test L).map (List.map block))
  rw [List.length_map] at h
  apply h
  · intro q ho hr hz
    obtain ⟨u,hu,eq⟩ := cover q ho hr hz
    obtain ⟨M,hM,hm⟩ := (has_greedy test u L).mpr hu
    exact ⟨M.map block,List.mem_map_of_mem hM,List.mem_map.mpr ⟨u,hm,eq⟩⟩
  · intro M hM
    obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hM
    have all (u : α) (hu : u ∈ N) : u ∈ L := (has_greedy test u L).mp ⟨N,hN,hu⟩
    rw [List.pairwise_map]
    exact (greedy_ok test L N hN).imp_of_mem fun hu hv htest =>
      sep _ (all _ hu) _ (all _ hv) htest

end Circles.Space.Buckets
namespace Circles.Space.Buckets
open Classify.Twelve Retained TwoCenters
variable {α : Type} (plus minus times : α → α → α)

def minor (a b c d : α) : α := minus (times a d) (times b c)

def bracket (p q r s : Vec α) : α :=
  let l (u v : Vec α) := minor minus times u.1 u.2.1 v.1 v.2.1
  let w (u v : Vec α) := minor minus times u.2.2.1 u.2.2.2 v.2.2.1 v.2.2.2
  let cross (i j k l' : Vec α) :=
    plus (times (l i j) (w k l')) (times (l k l') (w i j))
  plus (minus (cross p q r s) (cross p r q s)) (cross p s q r)

def detAt (Q : Idx → Vec α) (q : Block Idx) : α :=
  bracket plus minus times (Q q.1) (Q q.2.1) (Q q.2.2.1) (Q q.2.2.2)

def eligible (e : MatchRow) (s : List V) :=
  remain e.a.1 e.b.1 e.a.2 (Sync.value s)

end Circles.Space.Buckets

/- SPDX-License-Identifier: MIT
   Finite incidence lookups by injective base-12 encodings. -/

namespace Circles.Space.Retained
open Classify.Twelve

def address (t : Tri) := 144 * t.1.val + 12 * t.2.1.val + t.2.2.val

theorem address_inj {u v : Tri} (h : address u = address v) : u = v := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨i,j,k⟩ := v
  simp only [address] at h
  simp only [Prod.mk.injEq]
  have hab : 12*a.val + b.val = 12*i.val + j.val := by omega
  have ha : a.val = i.val := by omega
  exact ⟨Fin.ext ha,Fin.ext (by omega),Fin.ext (by omega)⟩

def incidence : List Tri → Nat
  | [] => 0
  | t::ts => 2^(address t) ||| incidence ts

theorem incidence_ok (l : List Tri) (u : Tri) :
    (incidence l).testBit (address u) = l.contains u := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [incidence]
  | cons a l ih =>
    rw [incidence,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true_iff,
        decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr ⟨fun h => (address_inj h).symm,fun h => congrArg address h.symm⟩ Iff.rfl

def Model.fastOccupied (m : Model) (u v w : V) : Bool :=
  (incidence m.table).testBit (address (sort3 u v w)) ||
  (m.extra.contains u && m.extra.contains v && m.extra.contains w)

def fastForbidden (m n : Model) (sync : V → V) (u v w : V) : Bool :=
  m.fastOccupied u v w || n.fastOccupied (sync u) (sync v) (sync w)

def fastRemain (m n : Model) (r : V) (sync : V → V) (q : Block Idx) : Bool :=
  let a := down q.1
  let b := down q.2.1
  let c := down q.2.2.1
  let d := down q.2.2.2
  avoid 12 q && avoid r.castSucc q &&
    !(fastForbidden m n sync a b c) && !(fastForbidden m n sync a b d) &&
    !(fastForbidden m n sync a c d) && !(fastForbidden m n sync b c d)

theorem fastRemain_eq (m n : Model) (r : V) (sync : V → V) :
    fastRemain m n r sync = remain m n r sync := by
  funext q
  simp only [fastRemain,remain,fastForbidden,forbidden,Model.fastOccupied,
    Model.occupied,incidence_ok]

end Circles.Space.Retained

section
set_option synthInstance.maxSize 4096 in
local instance fixedTableCast {K : Type} [Lean.Grind.Ring K] : IntCast K := Lean.Grind.Ring.intCast
/- SPDX-License-Identifier: MIT
An elementary integrality lemma for a possible modular accelerator.
It uses lattice elimination, without a polynomial factorization library. -/
namespace Circles.Space.Coarse
open Lean.Grind

variable {K : Type} [Lean.Grind.Field K]

def Span : List K → K → Prop
  | [], x => x = 0
  | u::L, x => ∃ (a : Int) (y : K), Span L y ∧ x = (a:K) * u + y

namespace Span
variable {L M : List K} {x y z : K}

theorem nil (L : List K) : Span L 0 := by
  induction L with
  | nil => exact rfl
  | cons u L ih => exact ⟨0,0,ih,by grind⟩

theorem mem (h : x ∈ L) : Span L x := by
  induction L with
  | nil => cases h
  | cons u L ih =>
    rcases List.mem_cons.mp h with rfl|hx
    · exact ⟨1,0,nil L,by grind⟩
    · exact ⟨0,x,ih hx,by grind⟩

theorem add (hx : Span L x) (hy : Span L y) : Span L (x+y) := by
  induction L generalizing x y with
  | nil =>
    rw [Span] at hx hy ⊢
    grind
  | cons u L ih =>
    obtain ⟨a,v,hv,rfl⟩ := hx
    obtain ⟨b,w,hw,rfl⟩ := hy
    exact ⟨a+b,v+w,ih hv hw,by grind⟩

theorem scale (hx : Span L x) (n : Int) : Span L ((n:K)*x) := by
  induction L generalizing x with
  | nil =>
    rw [Span] at hx ⊢
    grind
  | cons u L ih =>
    obtain ⟨a,v,hv,rfl⟩ := hx
    exact ⟨n*a,(n:K)*v,ih hv,by grind⟩

theorem transport (hx : Span L x) (f : ∀ u ∈ L, Span M (z*u)) : Span M (z*x) := by
  induction L generalizing x with
  | nil =>
    rw [Span] at hx
    rw [hx,Lean.Grind.Semiring.mul_zero]
    exact nil M
  | cons u L ih =>
    obtain ⟨a,v,hv,rfl⟩ := hx
    have h₁ := (f u List.mem_cons_self).scale a
    have h₂ := ih hv (fun w hw => f w (List.mem_cons_of_mem u hw))
    rw [show z*((a:K)*u+v) = (a:K)*(z*u)+z*v by grind]
    exact add h₁ h₂

variable {p : Int}

/-- A finite lattice with every generator divisible by p inside the lattice
must vanish. Coefficients congruent to one replace units in the induction. -/
theorem eliminate (hp : ∀ a : Int, (1:K) + (p:K)*(a:K) ≠ 0)
    (H : ∀ u ∈ L, ∃ (a : Int) (y : K), Span L y ∧
      (1 + (p:K)*(a:K))*u = (p:K)*y) : ∀ u ∈ L, u = 0 := by
  induction L with
  | nil => simp
  | cons u L ih =>
    obtain ⟨a,x,hx,he⟩ := H u List.mem_cons_self
    obtain ⟨b,z,hz,rfl⟩ := hx
    let c := a-b
    have h₀ : (1+(p:K)*(c:K))*u = (p:K)*z := by unfold c; grind
    have vanish : ∀ v ∈ L, v = 0 := by
      apply ih
      intro v hv
      obtain ⟨d,w,hw,hd⟩ := H v (List.mem_cons_of_mem _ hv)
      obtain ⟨e,y,hy,rfl⟩ := hw
      refine ⟨d+c+p*d*c,_,add (hz.scale (e*p)) (add hy (hy.scale (p*c))),?_⟩
      grind
    have z0 : z = 0 := by
      have hh : Span [] ((1:K)*z) := hz.transport (fun v hv => by
        rw [vanish v hv, Lean.Grind.Semiring.mul_zero]; exact nil [])
      rw [Span,Lean.Grind.Semiring.one_mul] at hh
      exact hh
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv'
    · have := hp c
      grind
    · exact vanish _ hv'

end Span

def basis (t : K) : List K := [1,t,t^2,t^3,t^4]
def stable (t x : K) := ∀ u, Span (basis t) u → Span (basis t) (x*u)

namespace stable
variable {t x y : K}
theorem const (t : K) (n : Int) : stable t (n:K) := fun _ h => h.scale n

theorem add (hx : stable t x) (hy : stable t y) : stable t (x+y) := by
  intro u hu
  rw [show (x+y)*u=x*u+y*u by grind]
  exact Span.add (hx u hu) (hy u hu)

theorem mul (hx : stable t x) (hy : stable t y) : stable t (x*y) := by
  intro u hu
  rw [Lean.Grind.Semiring.mul_assoc]
  exact hx _ (hy u hu)

theorem sub (hx : stable t x) (hy : stable t y) : stable t (x-y) := by
  have h := hx.add ((const t (-1)).mul hy)
  rwa [show x-y = x+((-1:Int):K)*y by grind]

theorem gen {c : P5.Z} (hc : P5.Valid c t) : stable t t := by
  intro u hu
  apply hu.transport
  intro x hx
  simp only [basis,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h <;> subst x
  · rw [Lean.Grind.Semiring.mul_one]
    exact Span.mem (by simp [basis])
  · rw [show t*t=t^2 by grind]
    exact Span.mem (by simp [basis])
  · rw [show t*t^2=t^3 by grind]
    exact Span.mem (by simp [basis])
  · rw [show t*t^3=t^4 by grind]
    exact Span.mem (by simp [basis])
  · rw [show t*t^4=t^5 by grind,hc]
    exact ⟨c.1,_,⟨c.2.1,_,⟨c.2.2.1,_,⟨c.2.2.2.1,_,⟨c.2.2.2.2,0,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
      by simp only [P5.eval]; grind⟩

theorem no_inverse [Lean.Grind.IsCharP K 0] {p : Int} (hp : 1 < p)
    (hx : stable t x) (e : (p:K)*x = 1) : False := by
  have nz (a : Int) : (1:K) + (p:K)*(a:K) ≠ 0 := by
    have h : 1+p*a ≠ 0 := by
      by_cases h : a < 0
      · have : p*a ≤ p*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have := Int.mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ a by omega)
        omega
    have h' : ((1+p*a:Int):K) ≠ 0 := by
      simpa [Lean.Grind.IsCharP.intCast_eq_zero_iff 0] using h
    grind
  have h := Span.eliminate (L:=basis t) nz (fun u hu =>
    ⟨0,x*u,hx u (Span.mem hu),by grind⟩) 1 List.mem_cons_self
  grind

end stable
end Circles.Space.Coarse
/- SPDX-License-Identifier: MIT
One-sided modular test for polynomial determinants at an integral parameter. -/
namespace Circles.Space.Coarse
open Lean.Grind Retained Classify.Twelve TwoCenters Buckets

variable {K : Type} [Lean.Grind.Field K] {t : K}

def divBy (t : K) (p : Int) (x : K) : Prop :=
  ∃ u, stable t u ∧ x = (p:K)*u

namespace divBy
variable {p : Int} {x y : K}

theorem scale (h : divBy t p x) (hy : stable t y) : divBy t p (x*y) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u*y,hu.mul hy,by grind⟩

theorem sub (hx : divBy t p x) (hy : divBy t p y) : divBy t p (x-y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u-v,hu.sub hv,by grind⟩

theorem abs {z : Int} (hx : divBy t p (z:K)) :
    divBy t p ((z.natAbs:Int):K) := by
  rcases Int.natAbs_eq z with h|h
  · rwa [←h]
  · have e : (z.natAbs:Int) = -z := by omega
    rw [e,show ((-z:Int):K) = (z:K)*((-1:Int):K) by grind]
    exact hx.scale (stable.const _ _)

theorem gcd (a b : Nat)
    (ha : divBy t p ((a:Int):K)) (hb : divBy t p ((b:Int):K)) :
    divBy t p (((Nat.gcd a b):Int):K) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases e : a = 0
    · simpa [e] using hb
    · rw [Nat.gcd_rec]
      apply ih _ (Nat.mod_lt b (Nat.pos_of_ne_zero e)) _ _ ha
      have he : ((b % a : Nat):Int) = (b:Int) - (a:Int)*(↑(b/a):Int) := by
        have h := congrArg (fun x : Nat => (x:Int)) (Nat.mod_add_div b a)
        change ((b % a : Nat):Int) + (a:Int)*((b/a:Nat):Int) = (b:Int) at h
        omega
      rw [he,show (((b:Int) - (a:Int)*(↑(b/a):Int):Int):K) =
        ((b:Int):K)-((a:Int):K)*(((b/a:Nat):Int):K) by grind]
      exact hb.sub (ha.scale (stable.const _ _))

theorem reject [Lean.Grind.IsCharP K 0] (hp : 1 < p) {z : Int}
    (h : divBy t p (z:K)) : Nat.gcd p.natAbs z.natAbs ≠ 1 := by
  intro he
  have h₁ : divBy t p (p:K) := ⟨((1:Int):K),stable.const t 1,by grind⟩
  have h₂ := gcd _ _ h₁.abs h.abs
  rw [he] at h₂
  obtain ⟨u,hu,eu⟩ := h₂
  exact stable.no_inverse hp hu (by grind)

end divBy

def gap (t : K) (a : Int) (x : K) (b : Int) : Prop :=
  stable t x ∧ ∃ z, stable t z ∧ (b:K) = x + ((a:K)-t)*z

namespace gap
variable {a b c : Int} {x y : K}

theorem const (t : K) (a b : Int) : gap t a (b:K) b :=
  ⟨stable.const t b,((0:Int):K),stable.const t 0,by grind⟩

theorem gen (ht : stable t t) (a : Int) : gap t a t a :=
  ⟨ht,((1:Int):K),stable.const t 1,by grind⟩

theorem add (hx : gap t a x b) (hy : gap t a y c) : gap t a (x+y) (b+c) := by
  obtain ⟨hx,u,hu,ex⟩ := hx
  obtain ⟨hy,v,hv,ey⟩ := hy
  exact ⟨hx.add hy,u+v,hu.add hv,by grind⟩

theorem mul (hx : gap t a x b) (hy : gap t a y c) : gap t a (x*y) (b*c) := by
  obtain ⟨hx,u,hu,ex⟩ := hx
  obtain ⟨hy,v,hv,ey⟩ := hy
  exact ⟨hx.mul hy,u*(c:K)+x*v,(hu.mul (stable.const t _)).add (hx.mul hv),by grind⟩

theorem sub (hx : gap t a x b) (hy : gap t a y c) : gap t a (x-y) (b-c) := by
  obtain ⟨hx,u,hu,ex⟩ := hx
  obtain ⟨hy,v,hv,ey⟩ := hy
  exact ⟨hx.sub hy,u-v,hu.sub hv,by grind⟩

end gap

def integer (a : Int) : List Int → Int
  | [] => 0
  | b::p => b + a * integer a p

theorem gap_ev (a : Int) (ht : stable t t) (p : List Int) :
    gap t a (ev p t) (integer a p) := by
  induction p with
  | nil => simpa only [ev,integer,Lean.Grind.Ring.intCast_zero] using gap.const t a 0
  | cons b p ih => exact (gap.const t a b).add ((gap.gen ht a).mul ih)

theorem stable_ev (ht : stable t t) (p : List Int) : stable t (ev p t) :=
  (gap_ev 0 ht p).1

def factors : List Int → List Int
  | [] => [1]
  | a::xs => FreeFree.mul [-a,1] (factors xs)

def prod (z : Int → Int) : List Int → Int
  | [] => 1
  | a::xs => z a * prod z xs

theorem product_zero {z : Int → Int} (hg : ∀ a, gap t a 0 (z a)) (xs : List Int) :
    ∃ v, stable t v ∧ ((prod z xs):K) = ev (factors xs) t * v := by
  induction xs with
  | nil => exact ⟨((1:Int):K),stable.const t 1,by simp only [prod,factors,ev];grind⟩
  | cons a xs ih =>
    obtain ⟨u,hu,eu⟩ := (hg a).2
    obtain ⟨v,hv,evv⟩ := ih
    refine ⟨((-1:Int):K)*(u*v),(stable.const t (-1)).mul (hu.mul hv),?_⟩
    rw [prod,factors,FreeFree.eval_mul]
    simp only [ev]
    grind

def splitOK (g : List Int) (p : Int) (xs : List Int) : Bool :=
  let d := FreeFree.sub (factors xs) g
  FreeFree.same d (FreeFree.scale p (d.map (· / p)))

theorem split_sound {p : Int} {g xs : List Int} (ht : stable t t)
    (hg : ev g t = 0) (h : splitOK g p xs = true) :
    divBy t p (ev (factors xs) t) := by
  let w := (FreeFree.sub (factors xs) g).map (· / p)
  have e := FreeFree.eval_same (p:=FreeFree.sub (factors xs) g)
    (q:=FreeFree.scale p w) h t
  rw [FreeFree.eval_scale,FreeFree.eval_sub,hg] at e
  exact ⟨_,stable_ev ht w,by grind⟩

theorem criterion [Lean.Grind.IsCharP K 0] {p : Int} {g xs : List Int} (ht : stable t t)
    (hp : 1 < p) (hg : ev g t = 0) (h : splitOK g p xs = true)
    {z : Int → Int} (hz : ∀ a, gap t a 0 (z a)) :
    Nat.gcd p.natAbs (prod z xs).natAbs ≠ 1 := by
  obtain ⟨v,hv,e⟩ := product_zero hz xs
  apply divBy.reject (t:=t) hp
  rw [e]
  exact (split_sound ht hg h).scale hv

end Circles.Space.Coarse
/- SPDX-License-Identifier: MIT
Fast specialization of a residual 4-by-4 determinant at small integer arguments. -/

namespace Circles.Space.Coarse
open Lean.Grind Retained Classify.Twelve TwoCenters Buckets

variable {K : Type} [Lean.Grind.Field K] {D : Reduced} {f : V → V} {y : K}

def evalAt (D : Reduced) (f : V → V) (a : Int) (u : Idx) : Vec Int :=
  Reduced.vect (integer a) (D.rows f u)

def sample (D : Reduced) (f : V → V) (q : Block Idx) (a : Int) : Int :=
  detAt (·+·) (·-·) (·*·) (evalAt D f a) q

theorem sample_gap (hc : P5.Valid D.red (D.arg y))
    {q : Block Idx} (hz : zeroRow (D.out y f) q) (a : Int) :
    gap (D.arg y) a 0 (sample D f q a) := by
  have h : detAt (·+·) (·-·) (·*·) (D.out y f) q = 0 := by
    simp only [zeroRow,d4,dot4,normal,d3,d2,dropA,dropB,dropX,dropY] at hz
    simp only [detAt,bracket,minor]
    grind
  rw [← h]
  simp only [detAt,sample,evalAt,bracket,minor,Reduced.out,Reduced.vect]
  repeat' first | apply gap_ev a (stable.gen hc) | apply gap.add | apply gap.sub | apply gap.mul

def relation (D : Reduced) : Bool :=
  let c := D.red
  let G := [-c.1,-c.2.1,-c.2.2.1,-c.2.2.2.1,-c.2.2.2.2,1]
  FreeFree.same (FreeFree.mul (FreeFree.pow [0,1] (6-D.modulus.length)) D.modulus) G

theorem root (hr : relation D = true) (hc : P5.Valid D.red (D.arg y)) (ht : D.arg y ≠ 0) :
    ev D.modulus (D.arg y) = 0 := by
  unfold relation at hr
  have h := FreeFree.eval_same hr (D.arg y)
  rw [FreeFree.eval_mul,FreeFree.eval_pow] at h
  have e : ev [0,1] (D.arg y) = D.arg y := by simp only [ev]; grind
  rw [e] at h
  have hn := FreeFree.pow_ne ht (6-D.modulus.length)
  unfold P5.Valid at hc
  simp only [P5.eval] at hc
  simp only [ev] at h
  grind

structure Split where
  modulus : Int
  roots : List Int

def Split.ok (c : Split) (D : Reduced) : Bool :=
  decide (1 < c.modulus) && relation D && splitOK D.modulus c.modulus c.roots

def event (c : Split) (D : Reduced) (f : V → V) (q : Block Idx) : Bool :=
  Nat.gcd c.modulus.natAbs (prod (sample D f q) c.roots).natAbs != 1

def candidates (c : Split) (D : Reduced) (f : V → V) (R : Block Idx → Bool) :=
  (rows 13).filter fun q => R q && event c D f q

def budget (c : Split) (D : Reduced) (f : V → V) (R : Block Idx → Bool) : Nat :=
  (greedy touch (candidates c D f R)).length

variable [Lean.Grind.IsCharP K 0] {c : Split}

theorem hit (hok : c.ok D = true)
    (hc : P5.Valid D.red (D.arg y)) (ht : D.arg y ≠ 0)
    {q : Block Idx} (hz : zeroRow (D.out y f) q) : event c D f q = true := by
  simp only [Split.ok,Bool.and_eq_true,decide_eq_true_eq] at hok
  exact bne_iff_ne.mpr (criterion (stable.gen hc) hok.1.1 (root hok.1.2 hc ht) hok.2
    (sample_gap hc hz))

theorem bound {P : Idx → Vec K} (R : Block Idx → Bool) (hok : c.ok D = true)
    (hc : P5.Valid D.red (D.arg y)) (ht : D.arg y ≠ 0)
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out y f) q) :
    count (fun i => R (row i) = true ∧ Events.single near (fun j => zeroRow P (row j)) i)
      ≤ budget c D f R := by
  apply greedy_bound touch P (fun q => R q = true) (candidates c D f R) id
  · intro q ho hr hq
    exact ⟨q,List.mem_filter.mpr ⟨(rows_mem _).mpr ho,
      Bool.and_eq_true _ _ |>.mpr ⟨hr,hit hok hc ht (hz q hr hq)⟩⟩,rfl⟩
  · exact fun _ _ _ _ h => Or.inl (touch_sound h)

end Circles.Space.Coarse
/- SPDX-License-Identifier: MIT
Generated by sources_mod_data.py. A split certificate is only a candidate
until Split.ok has been checked. -/
namespace Circles.Space.Coarse
def S0 : Split := ⟨65537,[255,65280]⟩
def S1 : Split := ⟨65537,[4082,61459]⟩
def S2 : Split := ⟨65537,[23569,49044,58455]⟩
def S3 : Split := ⟨65537,[65534]⟩
def S4 : Split := ⟨65537,[65535]⟩
def S5 : Split := ⟨65537,[65536]⟩
def S6 : Split := ⟨65539,[5842,20956,38737]⟩
def S7 : Split := ⟨65539,[9444,56094]⟩
def S8 : Split := ⟨65539,[9445,56095]⟩
def S9 : Split := ⟨65539,[25571,40639,64865]⟩
def S10 : Split := ⟨65539,[32640,32896]⟩
def S11 : Split := ⟨65539,[32641,32897]⟩
def S12 : Split := ⟨65539,[35908,42457,52715]⟩
def S13 : Split := ⟨65543,[25241,40298]⟩
def S14 : Split := ⟨65543,[32641,32897]⟩
def S15 : Split := ⟨65543,[32642,32898]⟩
def S16 : Split := ⟨65543,[32643,32899]⟩
def S17 : Split := ⟨65551,[3874,13416,52134,61676]⟩
def S18 : Split := ⟨65551,[4484,8931,57191,60493]⟩
def S19 : Split := ⟨65579,[2525,10223,53809,64598]⟩
def S20 : Split := ⟨65579,[9378,27919,40008,53849]⟩
def S21 : Split := ⟨65579,[11172,15300,41376,63308]⟩
def S22 : Split := ⟨65579,[14254,25889,35793,55219]⟩
def S23 : Split := ⟨65579,[25983,45840,61363,63548]⟩
def S24 : Split := ⟨65579,[28516,32055,34561,36023]⟩
def S25 : Split := ⟨65599,[40,26421,39137]⟩
def S26 : Split := ⟨65599,[41,26422,39138]⟩
def S27 : Split := ⟨65599,[1599,30281,33717]⟩
def S28 : Split := ⟨65599,[1640,7256,56703]⟩
def S29 : Split := ⟨65599,[8895,58342,63958]⟩
def S30 : Split := ⟨65617,[5908,9429,50275]⟩
def S31 : Split := ⟨65809,[11343,13504,26537,31759,48472]⟩
def S32 : Split := ⟨68791,[7025,21441,24228,37715,47175]⟩

def splits : List Split := [S0,S0,S0,S19,S23,S16,S17,S29,S28,S16,S15,S15,S14,S6,S9,S25,S27,S18,S18,S25,S22,S20,S15,S16,S24,S21,S27,S14,S15,S15,S16,S15,S14,S16,S15,S26,S26,S26,S26,S8,S0,S0,S26,S26,S0,S0,S5,S0,S0,S4,S0,S0,S5,S4,S0,S0,S15,S15,S16,S16,S15,S15,S16,S16,S3,S3,S3,S3,S0,S0,S3,S3,S0,S0,S0,S0,S3,S3,S0,S0,S8,S8,S8,S8,S8,S8,S8,S8,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S7,S7,S7,S7,S0,S0,S0,S0,S0,S0,S0,S10,S0,S10,S10,S10,S11,S11,S10,S10,S11,S11,S26,S26,S7,S7,S7,S7,S0,S0,S26,S26,S26,S26,S26,S26,S26,S26,S8,S8,S8,S8,S0,S0,S0,S0,S26,S26,S26,S26,S0,S0,S0,S0,S0,S0,S0,S0,S8,S8,S8,S8,S8,S8,S8,S8,S13,S13,S13,S13,S13,S13,S13,S13,S8,S8,S8,S8,S8,S8,S8,S8,S7,S7,S7,S7,S7,S7,S7,S7,S0,S0,S0,S0,S0,S0,S26,S26,S26,S26,S26,S26,S26,S26,S26,S26,S26,S26,S26,S26,S2,S2,S2,S2,S32,S32,S32,S32,S30,S30,S30,S30,S26,S26,S26,S26,S26,S8,S8,S8,S8,S8,S8,S31,S31,S31,S31,S31,S31,S31,S31,S31,S31,S31,S31,S31,S31,S31,S8,S8,S8,S8,S8,S8,S8,S8,S8,S8,S8,S8,S8,S8,S7,S7,S7,S7,S8,S8,S8,S8,S8,S8,S12,S12,S12,S12,S12,S12,S12,S12,S12,S12,S12,S12,S12,S12,S12,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S13,S8,S8,S8,S8,S8,S8,S7,S7,S7,S7,S8,S8,S8,S8,S7,S7,S7,S7,S8,S8,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S7,S1,S1,S1,S1,S1,S1,S1,S1,S1,S1,S1]
def splitAt (i : Nat) := splits[i]?.getD S0
end Circles.Space.Coarse
/- SPDX-License-Identifier: MIT
The modular variant uses exactly the retained list and the reduced rows of
sourcesFixedTable. It checks the splitting congruence, including the sign. -/

namespace Circles.Space.Coarse
open Lean.Grind Classify.Twelve Retained TwoCenters Buckets

def check (b : Nat) (u : Nat × MatchRow × List V) : Bool :=
  let (i,e,s) := u
  let D := atIndex i
  let c := splitAt i
  !D.fixed || (c.ok D && decide (e.a.1.level + e.b.1.level +
    budget c D (Sync.value s) (eligible e s) ≤ b + e.a.1.joint e.a.2))

def census (b : Nat) : Bool :=
  (Sync.retained.filter (fun u => (atIndex u.1).fixed)).length == 113 &&
    Sync.retained.all (check b)

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

theorem checked {b i : Nat} {e : MatchRow} {s : List V} {P : Idx → Vec K} {y : K}
    (verified : census b = true) (h : (i,e,s) ∈ Sync.retained)
    (hf : (atIndex i).fixed = true)
    (hc : P5.Valid (atIndex i).red ((atIndex i).arg y))
    (ht : (atIndex i).arg y ≠ 0)
    (hz : ∀ q, eligible e s q = true → zeroRow P q →
      zeroRow ((atIndex i).out y (Sync.value s)) q) :
    e.a.1.level + e.b.1.level +
      count (fun r => eligible e s (row r) = true ∧
        Events.single near (fun j => zeroRow P (row j)) r) ≤ b + e.a.1.joint e.a.2 := by
  have he := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp verified).2 _ h
  simp only [check,hf,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at he
  exact Nat.le_trans (Nat.add_le_add_left (bound (eligible e s) he.1 hc ht hz) _) he.2

end Circles.Space.Coarse
/- SPDX-License-Identifier: MIT
An equivalent incidence lookup and helpers for segmented kernel replay. -/
namespace Circles.Space.Coarse
open Retained Classify.Twelve TwoCenters Buckets

def fastCheck (b : Nat) (u : Nat × MatchRow × List V) : Bool :=
  let (i,e,s) := u
  let D := atIndex i
  let c := splitAt i
  let f := Sync.value s
  let R := fastRemain e.a.1 e.b.1 e.a.2 f
  !D.fixed || (c.ok D && decide (e.a.1.level + e.b.1.level +
    budget c D f R ≤ b + e.a.1.joint e.a.2))

theorem fastCheck_eq (b : Nat) : fastCheck b = check b := by
  funext u
  obtain ⟨i,e,s⟩ := u
  simp only [fastCheck,check,fastRemain_eq,eligible]
  rfl

abbrev Batch := List (Nat × MatchRow × List V)

def batches (G : List Sync.Group) : Batch := G.flatMap Sync.Group.rows
def tail (L : Batch) (a : Nat) := (L.drop a).all (fastCheck 51)
def part (L : Batch) (a k : Nat) := ((L.drop a).take k).all (fastCheck 51)

theorem glue {L : Batch} {a k : Nat}
    (h : part L a k = true) (hr : tail L (a+k) = true) : tail L a = true := by
  unfold part at h
  unfold tail at hr ⊢
  rw [← List.drop_drop] at hr
  have hh : (((L.drop a).take k) ++ (L.drop a).drop k).all (fastCheck 51) = true := by
    rw [List.all_append,h,hr]
    rfl
  rwa [List.take_append_drop] at hh

theorem tail_zero {L : Batch} (h : tail L 0 = true) : L.all (fastCheck 51) = true := by
  simpa only [tail,List.drop_zero] using h

theorem combine {G : List Sync.Group} {L : List (List Sync.Group)}
    (h : (batches G).all (fastCheck 51) = true)
    (hr : (batches L.flatten).all (fastCheck 51) = true) :
    (batches (G::L).flatten).all (fastCheck 51) = true := by
  unfold batches at *
  rw [List.flatten_cons,List.flatMap_append,List.all_append,h,hr]
  rfl

end Circles.Space.Coarse
end
namespace Circles.Space.Coarse
open Retained
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem z0 : tail (batches Sync.group0) 80 = true := by decide +kernel
  private theorem h0_78 : part (batches Sync.group0) 78 2 = true := by decide +kernel
  private theorem h0_76 : part (batches Sync.group0) 76 2 = true := by decide +kernel
  private theorem h0_74 : part (batches Sync.group0) 74 2 = true := by decide +kernel
  private theorem h0_72 : part (batches Sync.group0) 72 2 = true := by decide +kernel
  private theorem h0_70 : part (batches Sync.group0) 70 2 = true := by decide +kernel
  private theorem h0_68 : part (batches Sync.group0) 68 2 = true := by decide +kernel
  private theorem h0_66 : part (batches Sync.group0) 66 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem h0_64 : part (batches Sync.group0) 64 2 = true := by decide +kernel
  private theorem h0_62 : part (batches Sync.group0) 62 2 = true := by decide +kernel
  private theorem h0_60 : part (batches Sync.group0) 60 2 = true := by decide +kernel
  private theorem h0_58 : part (batches Sync.group0) 58 2 = true := by decide +kernel
  private theorem h0_56 : part (batches Sync.group0) 56 2 = true := by decide +kernel
  private theorem h0_54 : part (batches Sync.group0) 54 2 = true := by decide +kernel
  private theorem h0_52 : part (batches Sync.group0) 52 2 = true := by decide +kernel
  private theorem h0_50 : part (batches Sync.group0) 50 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem h0_48 : part (batches Sync.group0) 48 2 = true := by decide +kernel
  private theorem h0_46 : part (batches Sync.group0) 46 2 = true := by decide +kernel
  private theorem h0_44 : part (batches Sync.group0) 44 2 = true := by decide +kernel
  private theorem h0_42 : part (batches Sync.group0) 42 2 = true := by decide +kernel
  private theorem h0_40 : part (batches Sync.group0) 40 2 = true := by decide +kernel
  private theorem h0_38 : part (batches Sync.group0) 38 2 = true := by decide +kernel
  private theorem h0_36 : part (batches Sync.group0) 36 2 = true := by decide +kernel
  private theorem h0_34 : part (batches Sync.group0) 34 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem h0_32 : part (batches Sync.group0) 32 2 = true := by decide +kernel
  private theorem h0_30 : part (batches Sync.group0) 30 2 = true := by decide +kernel
  private theorem h0_28 : part (batches Sync.group0) 28 2 = true := by decide +kernel
  private theorem h0_26 : part (batches Sync.group0) 26 2 = true := by decide +kernel
  private theorem h0_24 : part (batches Sync.group0) 24 2 = true := by decide +kernel
  private theorem h0_22 : part (batches Sync.group0) 22 2 = true := by decide +kernel
  private theorem h0_20 : part (batches Sync.group0) 20 2 = true := by decide +kernel
  private theorem h0_18 : part (batches Sync.group0) 18 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem h0_16 : part (batches Sync.group0) 16 2 = true := by decide +kernel
  private theorem h0_14 : part (batches Sync.group0) 14 2 = true := by decide +kernel
  private theorem h0_12 : part (batches Sync.group0) 12 2 = true := by decide +kernel
  private theorem h0_10 : part (batches Sync.group0) 10 2 = true := by decide +kernel
  private theorem h0_8 : part (batches Sync.group0) 8 2 = true := by decide +kernel
  private theorem h0_6 : part (batches Sync.group0) 6 2 = true := by decide +kernel
  private theorem h0_4 : part (batches Sync.group0) 4 2 = true := by decide +kernel
  private theorem h0_2 : part (batches Sync.group0) 2 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem h0_0 : part (batches Sync.group0) 0 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem chunk0 : (batches Sync.group0).all (fastCheck 51) = true :=
  tail_zero (glue h0_0 (glue h0_2 (glue h0_4 (glue h0_6 (glue h0_8 (glue h0_10 (glue h0_12 (glue h0_14 (glue h0_16 (glue h0_18 (glue h0_20 (glue h0_22 (glue h0_24 (glue h0_26 (glue h0_28 (glue h0_30 (glue h0_32 (glue h0_34 (glue h0_36 (glue h0_38 (glue h0_40 (glue h0_42 (glue h0_44 (glue h0_46 (glue h0_48 (glue h0_50 (glue h0_52 (glue h0_54 (glue h0_56 (glue h0_58 (glue h0_60 (glue h0_62 (glue h0_64 (glue h0_66 (glue h0_68 (glue h0_70 (glue h0_72 (glue h0_74 (glue h0_76 (glue h0_78 z0))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem z1 : tail (batches Sync.group1) 33 = true := by decide +kernel
  private theorem h1_32 : part (batches Sync.group1) 32 1 = true := by decide +kernel
  private theorem h1_30 : part (batches Sync.group1) 30 2 = true := by decide +kernel
  private theorem h1_28 : part (batches Sync.group1) 28 2 = true := by decide +kernel
  private theorem h1_26 : part (batches Sync.group1) 26 2 = true := by decide +kernel
  private theorem h1_24 : part (batches Sync.group1) 24 2 = true := by decide +kernel
  private theorem h1_22 : part (batches Sync.group1) 22 2 = true := by decide +kernel
  private theorem h1_20 : part (batches Sync.group1) 20 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem h1_18 : part (batches Sync.group1) 18 2 = true := by decide +kernel
  private theorem h1_16 : part (batches Sync.group1) 16 2 = true := by decide +kernel
  private theorem h1_14 : part (batches Sync.group1) 14 2 = true := by decide +kernel
  private theorem h1_12 : part (batches Sync.group1) 12 2 = true := by decide +kernel
  private theorem h1_10 : part (batches Sync.group1) 10 2 = true := by decide +kernel
  private theorem h1_8 : part (batches Sync.group1) 8 2 = true := by decide +kernel
  private theorem h1_6 : part (batches Sync.group1) 6 2 = true := by decide +kernel
  private theorem h1_4 : part (batches Sync.group1) 4 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem h1_2 : part (batches Sync.group1) 2 2 = true := by decide +kernel
  private theorem h1_0 : part (batches Sync.group1) 0 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem chunk1 : (batches Sync.group1).all (fastCheck 51) = true :=
  tail_zero (glue h1_0 (glue h1_2 (glue h1_4 (glue h1_6 (glue h1_8 (glue h1_10 (glue h1_12 (glue h1_14 (glue h1_16 (glue h1_18 (glue h1_20 (glue h1_22 (glue h1_24 (glue h1_26 (glue h1_28 (glue h1_30 (glue h1_32 z1)))))))))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem verifiedKernel : census 51 = true := by
  rw [census,Bool.and_eq_true]
  constructor
  · decide +kernel
  rw [← fastCheck_eq]
  exact (combine chunk0 (combine (L:=[]) chunk1 (show (batches ([] : List (List Sync.Group)).flatten).all (fastCheck 51) = true from rfl)))
end Circles.Space.Coarse

-- TwoCentersKernel.lean
section
/- SPDX-License-Identifier: MIT
   A uniform bound for two centers of valence at least eighteen.
   All numerical evaluation hypotheses are explicit in this module. -/

namespace Circles.TwoCenters.Kernel
open Lean.Grind Space Space.Retained Space.Buckets Classify.Twelve

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem mode_ok :
    ∀ n ∈ Sync.selectedIds, (atIndex n).fixed = true := by decide +kernel

theorem remainder (hr : allReduced = true)
    (hf : Coarse.census 51 = true)  :
    Sync.Remaining K 53 := by
  intro P i j T H e n h hv hm
  have q := original_replay H h hv
  have a := good_of_all hr hm
  let s := (List.finRange 12).map T.sync
  let Q := inferred e T
  have eq : Sync.value s = T.sync := funext (Sync.coordinate T)
  have hz : ∀ t, eligible e s t = true → zeroRow Q t →
      zeroRow ((atIndex n).out T.right.param (Sync.value s)) t := by
    unfold eligible
    rw [eq]
    exact Reduced.propagate a hv q
  have bound : e.a.1.level + e.b.1.level +
      count (fun r => eligible e s (row r) = true ∧
        Events.single near (fun j => zeroRow Q (row j)) r) ≤ 53 + e.a.1.joint e.a.2 := by
    have t : (atIndex n).fixed = true := mode_ok n (Sync.retained_id hm)
    obtain ⟨hc,ht,_⟩ := Reduced.specialize a t hv.2.2.2.2.2 (Sync.value s)
    exact Nat.le_trans (Coarse.checked hf hm t hc ht hz) (Nat.add_le_add_right (by decide : 51 ≤ 53) _)
  unfold eligible at bound
  rw [eq,hv.1,hv.2.1] at bound
  have anchors := T.tail_count h q.lines (labels_ok i T.left.labels) rfl
    (labels_ext i T.left.labels) q.det (Nat.le_refl _)
  rw [← q.count h]
  unfold Q at bound
  dsimp only at bound
  exact Nat.le_of_add_le_add_right (Nat.le_trans anchors bound)

end Circles.TwoCenters.Kernel
end

namespace Circles.Space.Retained.Sync
theorem tail {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] :
    FinishedOn K 53 [10] [10, 11] :=
  finish (TwoCenters.Kernel.remainder TwoCenters.Kernel.reduced_table Coarse.verifiedKernel)
end Circles.Space.Retained.Sync

/- SPDX-License-Identifier: MIT -/
namespace Circles.Space.Retained.Projected

theorem count_filter {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Circles.count p = (Finset.univ.filter p).card := by
  have hsum : ∀ {k : Nat} (f : Fin k → Nat), Circles.sum f = ∑ i, f i := by
    intro k f
    induction k with
    | zero => simp [Circles.sum]
    | succ k ih =>
      rw [Circles.sum, Fin.sum_univ_succ, ih]
  unfold Circles.count
  rw [hsum, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [Circles.bit,h]

noncomputable def realCard {n : Nat} (p : Fin n → Prop) : Nat :=
  (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card

theorem realCard_eq : @realCard = @Circles.count := by
  funext n p
  exact (@count_filter n p (fun i => Classical.propDecidable (p i))).symm

/-- A single replacement covers the support cardinalities and both valences. -/
def realSlice (C : {n : Nat} → (Fin n → Prop) → Nat) : Prop :=
  ∀ (P : Idx → Vec ℝ) (i j : Idx), Separates P → i ≠ j →
  let E := fun S : Idx → Prop =>
    C S = 4 ∧ ∃ n : Vec ℝ, n ≠ (0,0,0,0) ∧ ∀ u, dot4 n (P u) = 0 ↔ S u
  ∀ (m : Nat) (s : Idx → Fin m → Prop),
  (∀ t, E (fun u => s u t)) →
  (∀ t v, (∀ u, s u t ↔ s u v) → t = v) →
  (∀ S, E S → ∃ t, ∀ u, s u t ↔ S u) →
  let mark := fun i (r : Nat) =>
    C (s i) = levelOf r ∧ ∃ f : Fin 12 → Idx, Function.Injective f ∧
      (∀ u, f u ≠ i) ∧ ∀ a : Nat, a < levelOf r →
        E (fun u => u=i ∨ u=f (digit r a 8) ∨ u=f (digit r a 4) ∨ u=f (digit r a 0))
  ∀ x y : Nat, x ≤ y → y < 17 → x ∈ ([10] : List Nat) → y ∈ ([10,11] : List Nat) →
    mark i ranked[x]! → mark j ranked[y]! → m ≤ 53

end Circles.Space.Retained.Projected

open Circles.Space.Retained.Projected in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H4_R1_H1_R1.H3 := by
  change realSlice @realCard
  rw [realCard_eq]
  exact fun _ _ _ hsplit hne _ _ hs sep full _ _ hxy hy hxA hyB hi hj =>
    slice_bound hsplit hne hs sep full hxy hy hi hj hxA hyB
      (Circles.Space.Retained.KDD.branch (K:=ℝ)) (Circles.Space.Retained.dd_in_all) (Circles.Space.Retained.Sync.tail (K:=ℝ))
