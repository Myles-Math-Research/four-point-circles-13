import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H2_R1_H3_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/- SPDX-License-Identifier: MIT -/
/- Ranks [1] × [1], with the left rank at most the right rank. -/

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
theorem check_p18_5241 : Packing p18_5241 ∧ p18_5241.length = 18 := by
  unfold Packing
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def p18_5243 : List Tri := [(0,1,2),(0,3,4),(0,5,11),(0,6,8),(0,9,10),(1,3,5),(1,4,6),(1,7,10),(2,3,11),(2,4,5),(2,6,10),(2,7,9),(3,6,7),(3,8,10),(4,7,11),(4,8,9),(5,6,9),(5,7,8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_p18_5243 : Packing p18_5243 ∧ p18_5243.length = 18 := by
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
theorem check_p18_9772 : Packing p18_9772 ∧ p18_9772.length = 18 ∧
    checkLeave (leave p18_9772) [] = true := by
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

def activeSlice : List Nat := [1]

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
  · exact ⟨check_p18_5241.1,check_p18_5241.2,fun hact => False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_5243.1,check_p18_5243.2,fun hact => False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_5253.1,check_p18_5253.2,fun hact => False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_6056.1,check_p18_6056.2,fun hact => False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_8302.1,check_p18_8302.2,fun hact => False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_9099.1,check_p18_9099.2,fun hact => False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_9772.1,check_p18_9772.2.1,fun _ => check_p18_9772.2.2⟩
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
end C18_5241
namespace C18_5243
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
def T : List Row := [(0,1,3),(0,2,4),(0,5,11),(0,6,7),(0,8,10),(1,2,5),(1,4,11),(1,6,8),(1,7,10),(2,3,11),(2,6,10),(2,7,8),(3,4,8),(3,5,7),(3,6,9),(4,5,6),(4,7,9),(5,8,9)]
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def ops : List (Step I) := [.meet 0 1 3 2 4,.meet 11 1 4 2 3,.meet 5 11 0 1 2,.line 6 4 5 0,.meet 7 0 6 3 5,.meet 8 1 6 2 7,.meet 9 3 6 4 7,.meet 10 0 8 1 7]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pack : Classify.Twelve.Packing T := by
  unfold Classify.Twelve.Packing
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem base : Base T 1 3 2 4 := by
  exact ⟨0,by decide +kernel,by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem plan_ok : plan T [1,3,2,4] ops := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def q (x : K) := run (start 1 3 2) [x] ops

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def raw (x : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (0,1,0)
  | 4 => (1,1,1)
  | 5 => (-1,0,1)
  | 6 => (-x+1,1,x+1)
  | 7 => (x+1,1,-x-1)
  | 8 => (-x-1,-1,-x-1)
  | 9 => (-2*x^2+2,2,2*x^2+4*x+2)
  | 10 => (x^2-1,-x-1,x^2+2*x+1)
  | _ => (0,-1,-1)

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

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem raw_eq (x : K) (i : I) : q x i = raw x i := by
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [q,ops,run,start,Step.write,Step.supply,Step.out,Step.cost,
      e₁,e₂,e₃,ones,add,scale,raw,cross,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

variable [Lean.Grind.IsCharP K 0]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem table_eq (x : K) (_hx : x ≠ 0)
    (i : I) : ∃ u : K, u ≠ 0 ∧ table x i = scale u (q x i) := by
  rw [raw_eq]
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨1,by grind,?_⟩
  all_goals simp [raw,table,scale,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem covered : Claim (K:=K) T table (fun _ => True) := by
  intro p hh
  obtain ⟨us,M,hl,hu,hm,he,hZ⟩ := from_packing3 hh base plan_ok
  change us.length = 1 at hl
  obtain ⟨x,rfl⟩ := single hl
  refine ⟨x,M,trivial,hm,?_⟩
  intro i
  exact rescale (table_eq x (hu x (by simp))  i) (he i)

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
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) ha)
  · exact C18_9772.covered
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
private theorem test_c18_9772 : ∀ r, Model.c18_9772.test r := by decide +kernel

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
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact test_c18_9772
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
private theorem enum_c18_9772 : ∀ r, Model.c18_9772.enum r := by decide +kernel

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
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact enum_c18_9772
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

theorem SortedBound.of_slice (hm : m.rank ∈ ([1] : List Nat)) (hn : n.rank ∈ ([1] : List Nat)) (ho : m.rank ≤ n.rank)
    (hb : SliceBranch table K ([1] : List Nat) ([1] : List Nat)) (inc : ∀ z ∈ table, z ∈ allMatches)
    (ht : FinishedOn K 53 ([1] : List Nat) ([1] : List Nat)) : SortedBound K m n := by
  have ha : ∀ i ∈ ([1] : List Nat), i ∈ activeSlice := by
    intro i hi
    simp [activeSlice] at hi ⊢ <;> omega
  have hb' : ∀ i ∈ ([1] : List Nat), i ∈ activeSlice := by
    intro i hi
    simp [activeSlice] at hi ⊢ <;> omega
  refine ⟨ha _ hm,hb' _ hn,?_⟩
  intro Q u v q T H hc hs hr
  have e : T.left.m.rank = m.rank ∧ T.right.m.rank = n.rank := by
    have := Twins.orderedRank hs
    rcases hr with h|h
    · exact h
    · omega
  have l : T.left.m.rank ∈ ([1] : List Nat) := e.1.symm ▸ hm
  have r : T.right.m.rank ∈ ([1] : List Nat) := e.2.symm ▸ hn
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
    (hxA : x ∈ ([1] : List Nat)) (hyB : y ∈ ([1] : List Nat))
    (branch : SliceBranch tbl K ([1] : List Nat) ([1] : List Nat))
    (inc : ∀ z ∈ tbl, z ∈ allMatches) (tail : FinishedOn K 53 ([1] : List Nat) ([1] : List Nat)) :
    m ≤ 53 := by
  apply ranked_bound hsplit hne hs sep full hxy hy hi hj
  intro a b ha hb
  exact SortedBound.of_slice (ha.symm ▸ hxA) (hb.symm ▸ hyB)
    (by rw [ha,hb]; exact hxy) branch inc tail

end Circles.Space.Retained.Projected
end
end

-- From exactFFBad.lean
section
/- SPDX-License-Identifier: MIT
  Nonvanishing polynomials shared by every root of a free model. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Audit.Rows

def Model.bad : Model → List Int
  | .c18_4701 => [0,1,6,16,25,24,14,4]
  | .c18_9772 | .c19_491 => [0,-2,-5,0,5,2]
  | .c19_488 => [0,4,14,24,25,16,6,1]
  | _ => [1]

set_option synthInstance.maxSize 4096 in
local instance appDec (T : List Tri) (a b c : V) :
    Decidable (Orchard.Appears T a b c) := by
  change Decidable ((a,b,c) ∈ T ∨ (b,a,c) ∈ T ∨ (a,c,b) ∈ T ∨
    (c,a,b) ∈ T ∨ (b,c,a) ∈ T ∨ (c,b,a) ∈ T)
  infer_instance
set_option synthInstance.maxSize 4096 in
local instance dec3 (a b c : V) : Decidable (distinct3 a b c) := by
  unfold distinct3; infer_instance

variable {K : Type} [Lean.Grind.Field K] {m : Model} {t : K}

set_option synthInstance.maxSize 4096 in
def det (m : Model) (t : K) (i j k : V) :=
  d3 (m.points t i) (m.points t j) (m.points t k)

set_option synthInstance.maxSize 4096 in
private theorem ne (h : m.admissible t) (i j k : V)
    (ht : distinct3 i j k)
    (hx : ¬ (Orchard.Appears m.table i j k ∨ (i ∈ m.extra ∧ j ∈ m.extra ∧ k ∈ m.extra))) :
    det m t i j k ≠ 0 := fun e => hx ((h.2.1 i j k ht).mp e)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1500000 in
theorem Model.free_bad_ne (hf : m.free = true) (h : m.admissible t) :
    ev m.bad t ≠ 0 := by
  cases m <;> first | contradiction | skip
  case c18_4701 =>
    have h0 := ne h 8 10 11 (by decide +kernel) (by decide +kernel)
    have eq : det .c18_4701 t 8 10 11 =
        -(t^3) * ev Model.c18_4701.bad t := by
      simp [det,Model.points,C18_4701.table,Model.bad,d3,d2,ev,show (8:V).val=8 from rfl,show (10:V).val=10 from rfl,show (11:V).val=11 from rfl]
      grind
    grind
  case c18_9772 =>
    have h0 := ne h 0 6 9 (by decide +kernel) (by decide +kernel)
    have h1 := ne h 9 10 11 (by decide +kernel) (by decide +kernel)
    have eq : det .c18_9772 t 0 6 9 * det .c18_9772 t 9 10 11 =
        4*(1+t) * ev Model.c18_9772.bad t := by
      simp [det,Model.points,C18_9772.table,Model.bad,d3,d2,ev,show (6:V).val=6 from rfl,show (9:V).val=9 from rfl,show (10:V).val=10 from rfl,show (11:V).val=11 from rfl]
      grind
    grind
  case c19_488 =>
    have h0 := ne h 0 1 9 (by decide +kernel) (by decide +kernel)
    have h1 := ne h 4 9 10 (by decide +kernel) (by decide +kernel)
    have eq : det .c19_488 t 0 1 9 * det .c19_488 t 4 9 10 =
        -(t^4) * ev Model.c19_488.bad t := by
      simp [det,Model.points,C19_488.table,Model.bad,d3,d2,ev,show (9:V).val=9 from rfl,show (4:V).val=4 from rfl,show (10:V).val=10 from rfl]
      grind
    grind
  case c19_491 =>
    have h0 := ne h 0 5 8 (by decide +kernel) (by decide +kernel)
    have h1 := ne h 1 4 6 (by decide +kernel) (by decide +kernel)
    have h2 := ne h 2 3 7 (by decide +kernel) (by decide +kernel)
    have eq : det .c19_491 t 0 5 8 * det .c19_491 t 1 4 6 * det .c19_491 t 2 3 7 =
        -1 * ev Model.c19_491.bad t := by
      simp [det,Model.points,C19_491.table,Model.bad,d3,d2,ev,show (5:V).val=5 from rfl,show (8:V).val=8 from rfl,show (4:V).val=4 from rfl,show (6:V).val=6 from rfl,show (3:V).val=3 from rfl,show (7:V).val=7 from rfl]
      grind
    grind

end Circles.Space.Retained
end

-- From exactFFDefs.lean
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

/-- The pivot constraint is linear in the first parameter. -/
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

/- SPDX-License-Identifier: MIT
   Exact polynomial identities from one integer evaluation with a certified
   bound on the sum of absolute coefficient values. -/
namespace Circles.FreeFree.Encoded

def base : Int := 1000000000000000

def code : Z → Int
  | [] => 0
  | a :: p => a + base * code p

def mass : Z → Nat
  | [] => 0
  | a :: p => a.natAbs + mass p

theorem code_zero (p : Z) (hz : code p = 0) (hm : mass p < base.natAbs) :
    p.all (· == 0) = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [code] at hz
    rw [mass] at hm
    have h : base ∣ a := by
      refine ⟨-code p, ?_⟩
      rw [Int.mul_neg]
      omega
    have ha := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    rw [ha, Int.zero_add] at hz
    have ht : code p = 0 := (Int.mul_eq_zero.mp hz).resolve_left (by decide)
    simp only [List.all_cons, ih ht (by omega), ha, beq_self_eq_true, Bool.and_true]

theorem code_add (p q : Z) : code (add p q) = code p + code q := by
  induction p generalizing q with
  | nil => exact (Int.zero_add (code q)).symm
  | cons a p ih =>
    cases q with
    | nil => exact (Int.add_zero (code (a :: p))).symm
    | cons b q =>
      rw [add, code, code, code, ih, Int.mul_add]
      omega

theorem mass_add (p q : Z) : mass (add p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => exact Nat.le_of_eq (Nat.zero_add (mass q)).symm
  | cons a p ih =>
    cases q with
    | nil => exact Nat.le_of_eq (Nat.add_zero (mass (a :: p))).symm
    | cons b q =>
      rw [add, mass, mass, mass]
      have hab := Int.natAbs_add_le a b
      have hpq := ih q
      omega

theorem code_scale (a : Int) (q : Z) : code (scale a q) = a * code q := by
  induction q with
  | nil => change (0 : Int) = a * 0; rw [Int.mul_zero]
  | cons b q ih =>
    change code (a*b :: scale a q) = _
    rw [code, code, ih, Int.mul_add, Int.mul_left_comm base a]

theorem mass_scale (a : Int) (q : Z) : mass (scale a q) = a.natAbs * mass q := by
  induction q with
  | nil => change (0 : Nat) = a.natAbs * 0; rw [Nat.mul_zero]
  | cons b q ih =>
    change mass (a*b :: scale a q) = _
    rw [mass, mass, ih, Int.natAbs_mul, Nat.mul_add]

theorem code_mul (p q : Z) : code (mul p q) = code p * code q := by
  induction p with
  | nil => rw [mul, code, Int.zero_mul]
  | cons a p ih =>
    rw [mul, code_add, code_scale, code, code, ih, Int.zero_add, Int.add_mul, Int.mul_assoc]

theorem mass_mul (p q : Z) : mass (mul p q) ≤ mass p * mass q := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    rw [mul, mass, Nat.add_mul]
    apply Nat.le_trans (mass_add _ _)
    rw [mass_scale, mass, Int.natAbs_zero, Nat.zero_add]
    exact Nat.add_le_add_left ih _

abbrev Code := Int × Nat
def pack (p : Z) : Code := (code p, mass p)
def plus (a b : Code) : Code := (a.1 + b.1, a.2 + b.2)
def minus (a b : Code) : Code := (a.1 - b.1, a.2 + b.2)
def times (a b : Code) : Code := (a.1 * b.1, a.2 * b.2)
def scaled (a : Int) (b : Code) : Code := (a * b.1, a.natAbs * b.2)
def power (a : Code) (n : Nat) : Code := (a.1 ^ n, a.2 ^ n)
def matches' (a b : Code) : Bool := a.1 == b.1 && a.2 + b.2 < base.natAbs
def represents (a : Code) (p : Z) : Prop := code p = a.1 ∧ mass p ≤ a.2

variable {a b : Code} {p q : Z}

theorem packed (p : Z) : represents (pack p) p := ⟨rfl, Nat.le_refl _⟩

theorem represents.plus' (ha : represents a p) (hb : represents b q) :
    represents (plus a b) (add p q) :=
  ⟨by rw [code_add,ha.1,hb.1]; rfl, Nat.le_trans (mass_add _ _) (Nat.add_le_add ha.2 hb.2)⟩

theorem represents.minus' (ha : represents a p) (hb : represents b q) :
    represents (minus a b) (sub p q) := by
  constructor
  · rw [sub,code_add,code_scale,ha.1,hb.1,Int.neg_mul,Int.one_mul,← Int.sub_eq_add_neg]
    rfl
  · apply Nat.le_trans (mass_add p (scale (-1) q))
    rw [mass_scale,Int.natAbs_neg,Int.natAbs_one,Nat.one_mul]
    exact Nat.add_le_add ha.2 hb.2

theorem represents.times' (ha : represents a p) (hb : represents b q) :
    represents (times a b) (mul p q) :=
  ⟨by rw [code_mul,ha.1,hb.1]; rfl, Nat.le_trans (mass_mul _ _) (Nat.mul_le_mul ha.2 hb.2)⟩

theorem represents.scaled' (ha : represents a p) (z : Int) :
    represents (scaled z a) (scale z p) :=
  ⟨by rw [code_scale,ha.1]; rfl, by rw [mass_scale]; exact Nat.mul_le_mul_left _ ha.2⟩

theorem represents.power' (ha : represents a p) (n : Nat) :
    represents (power a n) (pow p n) := by
  induction n with
  | zero => exact ⟨by simp [code,pow,power,Int.mul_zero,Int.pow_zero],
                    by simp [mass,pow,power,Nat.pow_zero]⟩
  | succ n ih =>
    rw [pow, show power a (n + 1) = times (power a n) a by
      simp [power,times,Int.pow_succ,Nat.pow_succ]]
    exact ih.times' ha

theorem same_of_matches (ha : represents a p) (hb : represents b q)
    (he : matches' a b = true) : same p q = true := by
  simp only [matches',Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at he
  have e := ha.minus' hb
  unfold same
  apply code_zero _ _ (Nat.lt_of_le_of_lt e.2 he.2)
  rw [e.1]
  change a.1 - b.1 = 0
  rw [he.1,Int.sub_self]

def homogenize (u v : Code) : Z → Code
  | [] => (0,0)
  | a :: p => plus (scaled a (power v p.length)) (times u (homogenize u v p))

theorem represents_hom (u v p : Z) :
    represents (homogenize (pack u) (pack v) p) (hom u v p) := by
  induction p with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons a p ih =>
    rw [homogenize,hom]
    exact (((packed v).power' _).scaled' _).plus' ((packed u).times' ih)

def test (A : Data) (u v : Code) (t : Term) : Code :=
  let r := A.cr t.i
  minus (times (homogenize u v r.1) (pack t.data.r.2))
        (times (homogenize u v r.2) (pack t.data.r.1))

def combine (A : Data) (u v : Code) : List Term → Code
  | [] => (0,0)
  | t::ts => plus (times (pack t.weight) (test A u v t)) (combine A u v ts)

def target (e : Cert) (A B : Data) : Code :=
  times (scaled e.scalar (pack e.g)) (times (power (pack B.bad) e.rightPow)
    (power (homogenize (pack e.U) (pack e.V) A.bad) e.leftPow))

theorem represents_combine (A : Data) (u v : Z) (ts : List Term) :
    represents (combine A (pack u) (pack v) ts) (combination A u v ts) := by
  induction ts with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons t ts ih =>
    rw [combine,combination]
    have eq : represents (test A (pack u) (pack v) t) (t.test A u v) := by
      exact ((represents_hom u v _).times' (packed _)).minus'
        ((represents_hom u v _).times' (packed _))
    exact ((packed _).times' eq).plus' ih

theorem represents_target (e : Cert) (A B : Data) :
    represents (target e A B) (e.goal A B) :=
  ((packed _).scaled' _).times' (((packed _).power' _).times'
    ((represents_hom _ _ _).power' _))

def check (A B : Data) (s : List Nat) (e : Cert) : Bool :=
  3 < s.length && e.pivot.ok (sample B s 3) &&
    checkPivot (A.cr 3) e.pivot.r e.c e.U e.V &&
    e.scalar != 0 && e.terms.all (Term.ok A B s) &&
    matches' (target e A B) (combine A (pack e.U) (pack e.V) e.terms)

theorem check_sound {A B : Data} {s : List Nat} {e : Cert} (h : check A B s e = true) :
    e.ok A B s = true := by
  rw [check,Bool.and_eq_true_iff] at h
  rw [Cert.ok,Bool.and_eq_true_iff]
  exact ⟨h.1, same_of_matches (represents_target _ _ _) (represents_combine _ _ _ _) h.2⟩

end Circles.FreeFree.Encoded

/- SPDX-License-Identifier: MIT
   Evaluate the pivot identities and auxiliary cross-ratios by the same
   coefficient bound as the elimination identity. -/
namespace Circles.FreeFree.Encoded

def ratioTest (B : Data) (s : List Nat) (i : Nat) (q : Guess) : Bool :=
  let j := fun k : Nat => s[k]?.getD 0
  let br := fun u v => pack (B.br (j u) (j v))
  let f := pack q.factor
  matches' (times f (pack q.r.1)) (times (br i 0) (br 2 1)) &&
    matches' (times f (pack q.r.2)) (times (br i 1) (br 2 0))

theorem ratioTest_sound {B : Data} {s : List Nat} {i : Nat} {q : Guess}
    (h : ratioTest B s i q = true) : q.ok (sample B s i) = true := by
  unfold ratioTest at h
  dsimp only at h
  rw [Bool.and_eq_true_iff] at h
  rw [Guess.ok, Bool.and_eq_true_iff]
  exact ⟨same_of_matches ((packed _).times' (packed _)) ((packed _).times' (packed _)) h.1,
         same_of_matches ((packed _).times' (packed _)) ((packed _).times' (packed _)) h.2⟩

def pivotTest (L q : Ratio) (c : Int) (U V : Z) : Bool :=
  match L with
  | ([a,b],[d,e]) =>
    c != 0 && a*e != b*d &&
    matches' (scaled c (pack U)) (minus (scaled d (pack q.1)) (scaled a (pack q.2))) &&
    matches' (scaled c (pack V)) (minus (scaled b (pack q.2)) (scaled e (pack q.1)))
  | _ => false

theorem pivotTest_sound {L q : Ratio} {c : Int} {U V : Z}
    (h : pivotTest L q c U V = true) : checkPivot L q c U V = true := by
  unfold pivotTest at h
  split at h
  next a b d e =>
    rw [checkPivot]
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at h ⊢
    exact ⟨⟨h.1.1, same_of_matches ((packed _).scaled' _)
      (((packed _).scaled' _).minus' ((packed _).scaled' _)) h.1.2⟩,
      same_of_matches ((packed _).scaled' _)
      (((packed _).scaled' _).minus' ((packed _).scaled' _)) h.2⟩
  next => contradiction

def termTest (A B : Data) (s : List Nat) (p : Term) : Bool :=
  3 ≤ p.i && p.i < s.length && ratioTest B s p.i p.data &&
    (A.cr p.i).1.length == (A.cr p.i).2.length

theorem terms_sound {A B : Data} {s : List Nat} {ts : List Term}
    (h : ts.all (termTest A B s) = true) : ts.all (Term.ok A B s) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have w := List.all_eq_true.mp h t ht
  rw [termTest,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at w
  rw [Term.ok,Bool.and_eq_true_iff,Bool.and_eq_true_iff]
  exact ⟨⟨w.1.1,ratioTest_sound w.1.2⟩,w.2⟩

def fullCheck (A B : Data) (s : List Nat) (e : Cert) : Bool :=
  3 < s.length && ratioTest B s 3 e.pivot &&
    pivotTest (A.cr 3) e.pivot.r e.c e.U e.V &&
    e.scalar != 0 && e.terms.all (termTest A B s) &&
    matches' (target e A B) (combine A (pack e.U) (pack e.V) e.terms)

theorem fullCheck_sound {A B : Data} {s : List Nat} {e : Cert}
    (h : fullCheck A B s e = true) : e.ok A B s = true := by
  apply check_sound
  simp only [fullCheck, check, Bool.and_eq_true_iff] at h ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩ := h
  exact ⟨⟨⟨⟨⟨a,ratioTest_sound b⟩,pivotTest_sound c⟩,d⟩,terms_sound f⟩,g⟩

end Circles.FreeFree.Encoded

-- From exactFFData.lean
section
namespace Circles.FreeFree


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
abbrev Entry := List Nat × Cert
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def check (A B : Data) (r : Entry) := Encoded.fullCheck A B r.1 r.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem join {A B : Data} {p q : List Entry} (h : p.all (check A B) = true)
    (k : q.all (check A B) = true) : (p ++ q).all (check A B) = true := by
  rw [List.all_append,h,k]; rfl

structure Batch where
  A : Data
  B : Data
  rows : List Entry

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def Batch.ok (b : Batch) := b.rows.all (check b.A b.B) = true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def m3 : Data := ⟨3,[0,-2,-5,0,5,2],[[[],[1,2,1],[0,0,1],[0,-1,-1],[-1,-2],[0,1,3,2]],[[-1,-2,-1],[],[-1],[-1,-1],[-1],[-1,-1]],[[0,0,-1],[1],[],[0,-1],[-1],[0,1]],[[0,1,1],[1,1],[0,1],[],[-1],[0,2,2]],[[1,2],[1],[1],[1],[],[1,2]],[[0,-1,-3,-2],[1,1],[0,-1],[0,-2,-2],[-1,-2],[]]],[([],[]),([],[]),([],[]),([-1,0],[0,1]),([-1,-2,0],[0,0,1]),([1,2],[0,1])]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def m4 : Data := ⟨4,[0,-2,-5,0,5,2],[[[],[-1,-2,-1],[0,-1,-3,-2],[0,0,-1],[0,0,-1],[1,2],[1,2,1],[1,2]],[[1,2,1],[],[-2,-3,-1],[0,2,1],[-1],[0,2,1],[1,2,1],[-1]],[[0,1,3,2],[2,3,1],[],[0,0,4,2],[0,-1,1],[-2,-3,3,2],[-2,-2,2,2],[-2,-4]],[[0,0,1],[0,-2,-1],[0,0,-4,-2],[],[0,0,-1],[0,2,1],[0,2,2],[0,2]],[[0,0,1],[1],[0,1,-1],[0,0,1],[],[-1,0,1],[-1,0,1],[-1]],[[-1,-2],[0,-2,-1],[2,3,-3,-2],[0,-2,-1],[1,0,-1],[],[-1,0,1],[1,2]],[[-1,-2,-1],[-1,-2,-1],[2,2,-2,-2],[0,-2,-2],[1,0,-1],[1,0,-1],[],[2,2]],[[-1,-2],[1],[2,4],[0,-2],[1],[-1,-2],[-2,-2],[]]],[([],[]),([],[]),([],[]),([-1,0],[1,2]),([0,2,1],[1,2,0]),([1,0,0],[0,0,1]),([2,1,0],[0,1,2]),([-2,-1],[0,1])]⟩
end Circles.FreeFree
end

-- From exactFFPoly.lean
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

-- From exactFFCheck.lean
section
/- SPDX-License-Identifier: MIT
   Proof checker for pairs of free models. -/
namespace Circles.FreeFree
open Lean.Grind Space Space.Retained Classify.Twelve

variable {K : Type} [Lean.Grind.Field K]

def aligns (L R : Ratio) (x y : K) : Prop :=
  ev R.2 y ≠ 0 ∧ ev L.1 x * ev R.2 y = ev L.2 x * ev R.1 y

def consistent (A B : Data) (s : List Nat) (x y : K) : Prop :=
  ev A.bad x ≠ 0 ∧ ev B.bad y ≠ 0 ∧
  ∀ i, 3 ≤ i → i < s.length → aligns (A.cr i) (sample B s i) x y

theorem Guess.sound {q : Guess} {L R : Ratio} {x y : K}
    (h : q.ok R = true) (a : aligns L R x y) : aligns L q.r x y := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  have e := eval_same u y
  have f := eval_same v y
  rw [eval_mul] at e f
  unfold aligns at *
  rw [← e, ← f] at a
  grind

theorem cast_ne [Lean.Grind.IsCharP K 0] {a b : Int} (h : a ≠ b) : (@Int.cast K Lean.Grind.Ring.intCast a) ≠ (@Int.cast K Lean.Grind.Ring.intCast b) := by
  have hn : a - b ≠ 0 := by omega
  have e : (@Int.cast K Lean.Grind.Ring.intCast (a-b:Int)) ≠ 0 := by rw [Ne,Lean.Grind.IsCharP.intCast_eq_zero_iff 0]; simpa
  grind

theorem pivot_sound [Lean.Grind.IsCharP K 0] {L q : Ratio} {c : Int} {U V : Z} {x y : K}
    (h : checkPivot L q c U V = true) (a : aligns L q x y) :
    ev V y ≠ 0 ∧ x * ev V y = ev U y := by
  unfold checkPivot at h
  split at h
  next a₀ a₁ b₀ b₁ =>
    simp only [Bool.and_eq_true_iff,bne_iff_ne] at h
    obtain ⟨⟨⟨hc,hd⟩,hu⟩,hv⟩ := h
    have hn := cast_ne (K:=K) hc
    have det := cast_ne (K:=K) hd
    have e := eval_same hu y
    have f := eval_same hv y
    simp only [eval_scale,eval_sub] at e f
    simp only [aligns,ev] at a
    grind
  next => contradiction

theorem test_sound {A B : Data} {s : List Nat} {x y : K} {U V : Z} {p : Term}
    (h : consistent A B s x y) (ok : p.ok A B s = true)
    (hv : ev V y ≠ 0) (eq : x * ev V y = ev U y) : ev (p.test A U V) y = 0 := by
  simp only [Term.ok,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨hl,hr⟩,ho⟩,he⟩ := ok
  have f := (Guess.sound ho (h.2.2 p.i hl hr)).2
  have u := eval_hom eq (A.cr p.i).1
  have v := eval_hom eq (A.cr p.i).2
  rw [he] at u
  simp only [Term.test,eval_sub,eval_mul]
  grind

theorem combination_sound {A B : Data} {s : List Nat} {x y : K} {U V : Z}
    (h : consistent A B s x y) (hv : ev V y ≠ 0) (eq : x * ev V y = ev U y)
    (ps : List Term) (ok : ps.all (Term.ok A B s) = true) :
    ev (combination A U V ps) y = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true_iff] at ok
    rw [combination,eval_add,eval_mul,test_sound h ok.1 hv eq,ih ok.2]
    grind

theorem Cert.sound [Lean.Grind.IsCharP K 0] {A B : Data} {s : List Nat} {x y : K} {e : Cert}
    (h : consistent A B s x y) (ok : e.ok A B s = true) :
    ev e.V y ≠ 0 ∧ x * ev e.V y = ev e.U y ∧ ev e.g y = 0 := by
  simp only [Cert.ok,Bool.and_eq_true_iff,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨h3,hp⟩,hl⟩,hs⟩,ht⟩,he⟩ := ok
  obtain ⟨hv,eq⟩ := pivot_sound hl (Guess.sound hp (h.2.2 3 (by decide) h3))
  refine ⟨hv,eq,?_⟩
  have hz := eval_same he y
  rw [combination_sound h hv eq _ ht] at hz
  have hm : ev (hom e.U e.V A.bad) y ≠ 0 := by
    have hx := pow_ne hv A.bad.length
    have hy := h.1
    have := eval_hom eq A.bad
    grind
  have a := pow_ne hm e.leftPow
  have b := pow_ne h.2.1 e.rightPow
  have c := cast_ne (K:=K) hs
  simp only [goal,eval_mul,eval_pow,eval_scale] at hz
  grind

end Circles.FreeFree
end

-- From exactFFBridge.lean
section
/- SPDX-License-Identifier: MIT
  The determinant polynomials refer to the chart rows after removal of
  common polynomial factors. The scalars below relate them to the original
  rows. They need not be nonzero until the corresponding pivot is used. -/
namespace Circles.FreeFree
open Lean.Grind Space Space.Retained Classify.Twelve

abbrev PointZ := Z × Z × Z
abbrev Points := List PointZ

def pts (q : Points) (i : V) := q[i.val]?.getD ([],[],[])
def area (p q r : PointZ) :=
  add (sub (mul p.2.2 (sub (mul q.1 r.2.1) (mul q.2.1 r.1)))
           (mul q.2.2 (sub (mul p.1 r.2.1) (mul p.2.1 r.1))))
      (mul r.2.2 (sub (mul p.1 q.2.1) (mul p.2.1 q.1)))

def raw (A : Data) (i a b c : Nat) : Ratio :=
  (mul (A.br i a) (A.br c b),mul (A.br i b) (A.br c a))

def rowOK (q : Points) (m : Model) (r : V) (A : Data) (i j : Nat) : Bool :=
  same (A.br i j) (area (pts q r) (pts q (m.pivot r i)) (pts q (m.pivot r j)))

def ratioOK (A : Data) (i : Nat) :=
  let f := A.cr i
  let t := raw A i 0 1 2
  same (mul f.1 t.2) (mul f.2 t.1)

def assertChart (q : Points) (m : Model) (r : V) (A : Data) : Bool :=
  let L := List.range (m.blocks r).length
  A.bad == m.bad && L.all (fun i => L.all (rowOK q m r A i)) &&
    L.all (fun i => decide (i<3) || ratioOK A i)

variable {K : Type} [Lean.Grind.Field K] {m : Model} {r : V} {A : Data}
def ev3 (q : PointZ) (t : K) : Triple K := (ev q.1 t, ev q.2.1 t, ev q.2.2 t)

theorem eval_area (p q r : PointZ) (t : K) :
    ev (area p q r) t = d3 (ev3 p t) (ev3 q t) (ev3 r t) := by
  simp only [area,eval_add,eval_mul,eval_sub,ev3,d3,d2]
  grind

def represents (q : Points) (m : Model) (K : Type) [Lean.Grind.Field K] : Prop :=
  ∀ (t : K) (i : V), ∃ l, m.points t i = ExactNormalize.scalar l (ev3 (pts q i) t)

def rawRep (A : Data) (m : Model) (r : V) (t : K) : Prop :=
  ∀ i a b c, i < (m.blocks r).length → a < (m.blocks r).length →
    b < (m.blocks r).length → c < (m.blocks r).length → ∃ l : K,
      m.br r t i a * m.br r t c b = l * ev (raw A i a b c).1 t ∧
      m.br r t i b * m.br r t c a = l * ev (raw A i a b c).2 t

structure Chart (A : Data) (m : Model) (r : V) (K : Type) [Lean.Grind.Field K] : Prop where
  bad : A.bad = m.bad
  right : ∀ t : K, rawRep A m r t
  left : ∀ t : K, ∀ i, 3 ≤ i → i < (m.blocks r).length →
    ev (A.cr i).1 t * m.den r t i = ev (A.cr i).2 t * m.num r t i

theorem chart {q : Points} (hq : represents q m K) (h : assertChart q m r A = true) :
    Chart A m r K := by
  simp only [assertChart,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at h
  have hr (t : K) : rawRep A m r t := by
    obtain ⟨k,hk⟩ := Classical.skolem.mp (hq t)
    let w := fun i => k (m.pivot r i)
    have e (i j : Nat) (hi : i < (m.blocks r).length) (hj : j < (m.blocks r).length) :
        m.br r t i j = k r * w i * w j * ev (A.br i j) t := by
      rw [eval_same (h.1.2 i hi j hj) t,eval_area]
      simp only [Model.br,hk,w,ExactNormalize.scalar,d3,d2]
      grind
    intro i a b c hi ha hb hc
    refine ⟨k r * k r * w i * w a * w b * w c,?_⟩
    rw [e i a hi ha,e i b hi hb,e c a hc ha,e c b hc hb]
    simp only [raw,eval_mul]
    grind
  refine ⟨h.1.1,hr,?_⟩
  intro t i hi hl
  obtain ⟨l,hn,hd⟩ := hr t i 0 1 2 hl (by omega) (by omega) (by omega)
  have ht := (h.2 i hl).resolve_left (by omega)
  unfold ratioOK at ht
  dsimp only at ht
  have he := eval_same ht t
  rw [eval_mul,eval_mul] at he
  rw [Model.den,Model.num,hn,hd]
  grind

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

theorem rightSample {B : Data} (H : T.Pairing) (hr : Chart B T.right.m T.right.root K)
    (k : T.left.Slot) :
    let f := T.left.m.pair T.left.root H.rightTable k
    ∃ l : K, f.1 = l * ev (sample B H.sigma k.val).1 T.right.param ∧
             f.2 = l * ev (sample B H.sigma k.val).2 T.right.param := by
  let a := T.left.m.idx T.left.root 0
  let b := T.left.m.idx T.left.root 1
  let c := T.left.m.idx T.left.root 2
  have ha : H.sigma[0]? = some (H.perm a).val := H.sigma_at a
  have hb : H.sigma[1]? = some (H.perm b).val := H.sigma_at b
  have hc : H.sigma[2]? = some (H.perm c).val := H.sigma_at c
  simp only [sample,H.sigma_at k,ha,hb,hc,Option.getD]
  exact hr.right T.right.param (H.perm k).val (H.perm a).val (H.perm b).val (H.perm c).val
    (H.perm k).isLt (H.perm a).isLt (H.perm b).isLt (H.perm c).isLt

theorem to_consistent {B : Data} (H : T.Pairing) (hc : Reduction.Compatible H)
    (hf : T.left.m.free = true) (hg : T.right.m.free = true)
    (hl : Chart A T.left.m T.left.root K) (hr : Chart B T.right.m T.right.root K) :
    consistent A B H.sigma T.left.param T.right.param := by
  refine ⟨hl.bad.symm ▸ Model.free_bad_ne hf T.left.allowed,
    hr.bad.symm ▸ Model.free_bad_ne hg T.right.allowed,?_⟩
  intro k hk hv
  have hlen : H.sigma.length = (T.left.m.blocks T.left.root).length := by
    simp [Twins.Pairing.sigma]
  rw [hlen] at hv
  let w : T.left.Slot := ⟨k,hv⟩
  obtain ⟨hD,hN,eq⟩ := hc.cross w hk
  obtain ⟨l,hu,hd⟩ := rightSample H hr w
  rw [hd] at hD
  rw [hu,hd] at eq
  have he := hl.left T.left.param w.val hk hv
  change aligns (A.cr w.val) (sample B H.sigma w.val) T.left.param T.right.param
  unfold aligns
  grind

end Circles.FreeFree
end

-- From exactFFFrames.lean
section
-- Generated by exactFFBridge.py. Projective representatives of each chart.
namespace Circles.FreeFree
open Lean.Grind Space Space.Retained Classify.Twelve Audit.Rows

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
abbrev Tag := Model × V
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def name (A : Data) : Tag := (marks true)[A.mark]?.getD (.c18_4701,0)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def Correct (A : Data) (K : Type) [Lean.Grind.Field K] := Chart A (name A).1 (name A).2 K

variable {K : Type} [Lean.Grind.Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cases12 (i : V) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
    i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
  revert i
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def q3 : Points := [⟨[1],[1],[]⟩,⟨[1],[],[]⟩,⟨[],[],[1]⟩,⟨[],[1],[]⟩,⟨[1],[1],[1]⟩,⟨[-1],[],[1]⟩,⟨[1,-1],[1],[1,1]⟩,⟨[-1,-1],[-1],[1,1]⟩,⟨[1,1],[1],[1,1]⟩,⟨[1,0,-1],[1],[1,2,1]⟩,⟨[-1,1],[-1],[1,1]⟩,⟨[],[1],[1]⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem source3 : represents q3 .c18_9772 K := by
  intro t i
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨ev [-1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev,show (3:V).val=3 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev,show (4:V).val=4 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev,show (5:V).val=5 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev,show (6:V).val=6 from rfl] <;> grind
  · refine ⟨ev [-1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev,show (7:V).val=7 from rfl] <;> grind
  · refine ⟨ev [-1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev,show (8:V).val=8 from rfl] <;> grind
  · refine ⟨ev [2] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev,show (9:V).val=9 from rfl] <;> grind
  · refine ⟨ev [1,1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev,show (10:V).val=10 from rfl] <;> grind
  · refine ⟨ev [-1] t, ?_⟩
    simp [Model.points,C18_9772.table,ExactNormalize.scalar,ev3,pts,q3,ev,show (11:V).val=11 from rfl] <;> grind



set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame3 : assertChart q3 .c18_9772 0 m3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem good3 : Correct m3 K := chart source3 frame3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame4 : assertChart q3 .c18_9772 9 m4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem good4 : Correct m4 K := chart source3 frame4





end Circles.FreeFree
end

-- From exactFFParts.lean
section
namespace Circles.FreeFree
def cg0 : Guess := ⟨([0,0,1],[-1,0,1]),[2,7,7,2]⟩
def cg1 : Guess := ⟨([1,2,1],[0,2,1]),[0,-1,-1,2]⟩
def cg2 : Guess := ⟨([-1,0,1],[0,0,1]),[2,7,7,2]⟩
def cg3 : Guess := ⟨([0,2,1],[1,2,1]),[0,-1,-1,2]⟩
def cg4 : Guess := ⟨([-1],[-1,0,1]),[-2,-7,-7,-2]⟩
def cg5 : Guess := ⟨([-1],[0,2,1]),[0,1,1,-2]⟩
def cg6 : Guess := ⟨([1],[0,0,1]),[-2,-7,-7,-2]⟩
def cg7 : Guess := ⟨([0,0,1],[1]),[-2,-7,-7,-2]⟩
def cg8 : Guess := ⟨([1],[1,2,1]),[0,1,1,-2]⟩
def cg9 : Guess := ⟨([1,2,1],[1]),[0,1,1,-2]⟩
def cg10 : Guess := ⟨([1,0,-1],[1]),[2,7,7,2]⟩
def cg11 : Guess := ⟨([0,-2,-1],[1]),[0,-1,-1,2]⟩
def cg12 : Guess := ⟨([1],[2,2]),[0,0,-2,-3,-1]⟩
def cg13 : Guess := ⟨([-1],[0,2]),[0,1,1,-1,-1]⟩
def cg14 : Guess := ⟨([0,-1],[2]),[1,1,-1,-1]⟩
def cg15 : Guess := ⟨([1,2],[0,2]),[-2,-3,1,3,1]⟩
def cg16 : Guess := ⟨([1,2],[1]),[2,3,-1,-3,-1]⟩
def cg17 : Guess := ⟨([2,2],[1,2]),[0,0,2,3,1]⟩
def cg18 : Guess := ⟨([-2],[-1,1]),[0,0,2,1]⟩
def cg19 : Guess := ⟨([0,2],[1,2]),[-2,-3,1,3,1]⟩
def cg20 : Guess := ⟨([0,2],[1,2]),[0,-1,-1,1,1]⟩
def cg21 : Guess := ⟨([2],[2,1]),[-1,-1,1,1]⟩
def cg22 : Guess := ⟨([2,2],[1,2]),[0,0,-2,1,1]⟩
def cg23 : Guess := ⟨([0,-2],[1]),[-2,-3,1,3,1]⟩
def cg24 : Guess := ⟨([2,2],[1]),[0,0,2,-1,-1]⟩
def cg25 : Guess := ⟨([1,1],[2]),[0,0,2,1]⟩
def cg26 : Guess := ⟨([1,2],[2,2]),[0,0,-2,1,1]⟩
def cg27 : Guess := ⟨([-1,-2],[1]),[0,0,-2,1,1]⟩
def cg28 : Guess := ⟨([-1],[0,2,1]),[0,0,-1]⟩
def cg29 : Guess := ⟨([1],[0,0,1]),[-1,-2,-1]⟩
def cg30 : Guess := ⟨([1,-1],[2]),[0,0,2,5,2]⟩
def cg31 : Guess := ⟨([2,1],[2]),[-1,-3,-1,3,2]⟩
def cg32 : Guess := ⟨([1],[1,2,1]),[0,0,-1]⟩
def cg33 : Guess := ⟨([-1],[-1,0,1]),[-1,-2,-1]⟩
def cg34 : Guess := ⟨([0,-2,-1],[1]),[0,0,1]⟩
def cg35 : Guess := ⟨([0,0,1],[1,2,1]),[2,-1,-1]⟩
def cg36 : Guess := ⟨([1,2,1],[0,0,1]),[2,-1,-1]⟩
def cg37 : Guess := ⟨([1,0,-1],[1]),[0,2,1]⟩
def cg38 : Guess := ⟨([1,2,1],[1]),[1,0,-1]⟩
def cg39 : Guess := ⟨([2,2],[2,1]),[1,3,2]⟩
def cg40 : Guess := ⟨([0,2],[-1,1]),[0,1,2]⟩
def cg41 : Guess := ⟨([-2],[-1,1]),[0,0,-2,-5,-2]⟩
def cg42 : Guess := ⟨([2],[2,1]),[-1,-3,-1,3,2]⟩
def cg43 : Guess := ⟨([2],[1,1]),[0,0,-2,-5,-2]⟩
def cg44 : Guess := ⟨([-2],[0,1]),[-1,-3,-1,3,2]⟩
def cg45 : Guess := ⟨([0,2],[1,1]),[2,5,2]⟩
def cg46 : Guess := ⟨([2,2],[0,1]),[-1,-1,2]⟩
def cg47 : Guess := ⟨([1,0,-1],[1]),[1,2,1]⟩
def cg48 : Guess := ⟨([0,0,1],[1]),[0,-2,-1]⟩
def cg49 : Guess := ⟨([0,-2,-1],[1]),[-1,0,1]⟩
def cg50 : Guess := ⟨([-1],[-1,0,1]),[0,-2,-1]⟩
def cg51 : Guess := ⟨([1,1],[0,0,2]),[0,-4,-4,-1]⟩
def cg52 : Guess := ⟨([0,-1],[2,4,2]),[-1,1,1,-1]⟩
def cg53 : Guess := ⟨([-1],[0,2,1]),[1,0,-1]⟩
def cg54 : Guess := ⟨([-1],[1,2]),[0,0,-2,-3,-1]⟩
def cg55 : Guess := ⟨([0,0,-1],[1,2]),[0,2,1]⟩
def cg56 : Guess := ⟨([0,-2,-1],[1]),[-1,-2]⟩
def cg57 : Guess := ⟨([1],[1,2]),[0,1,1,-1,-1]⟩
def cg58 : Guess := ⟨([1,2,1],[1,2]),[-1,0,1]⟩
def cg59 : Guess := ⟨([1,0,-1],[1]),[-1,-2]⟩
def cg60 : Guess := ⟨([-1,1],[1,1]),[0,0,2,5,2]⟩
def cg61 : Guess := ⟨([2,1],[0,1]),[1,3,1,-3,-2]⟩
def cg62 : Guess := ⟨([0,0,1],[1]),[-1,-2,-1]⟩
def cg63 : Guess := ⟨([0,0,-1],[1,2]),[-1]⟩
def cg64 : Guess := ⟨([1,2],[0,2,1]),[1,2,1]⟩
def cg65 : Guess := ⟨([1,2],[2,2]),[0,0,2,3,1]⟩
def cg66 : Guess := ⟨([0,1,2],[-2,0,2]),[1,3,3,1]⟩
def cg67 : Guess := ⟨([1,-1],[2]),[0,0,-2,-1]⟩
def cg68 : Guess := ⟨([0,2,1],[1,2,1]),[0,0,1]⟩
def cg69 : Guess := ⟨([0,0,1],[-1,0,1]),[1,2,1]⟩
def cg70 : Guess := ⟨([-1,0,1],[0,0,1]),[0,2,1]⟩
def cg71 : Guess := ⟨([1,2,1],[0,2,1]),[-1,0,1]⟩
def cg72 : Guess := ⟨([1,2],[1,2,1]),[0,-2,-1]⟩
def cg73 : Guess := ⟨([-1,-2],[-1,0,1]),[1,2,1]⟩
def cg74 : Guess := ⟨([1,-1],[1,1]),[-2,-5,-2]⟩
def cg75 : Guess := ⟨([1,0,-1],[1,2]),[-1]⟩
def cg76 : Guess := ⟨([2,2],[1]),[0,0,-2,-3,-1]⟩
def cg77 : Guess := ⟨([2,0,-2],[2,1]),[1,3,3,1]⟩
def cg78 : Guess := ⟨([0,4,2],[-1,1]),[0,0,0,-1]⟩
def cg79 : Guess := ⟨([0,-2],[1]),[0,-1,-1,1,1]⟩
def cg80 : Guess := ⟨([-2,0,2],[0,1,2]),[1,3,3,1]⟩
def cg81 : Guess := ⟨([-2],[0,1]),[-1,-1,1,1]⟩
def cg82 : Guess := ⟨([0,4,2],[1,3,2]),[0,0,0,1]⟩
def cg83 : Guess := ⟨([2],[1,1]),[0,0,2,1]⟩
def cg84 : Guess := ⟨([1,2,1],[1]),[0,0,-1]⟩
def cg85 : Guess := ⟨([1,2,1],[1,2]),[1]⟩
def cg86 : Guess := ⟨([-1,-2],[-1,0,1]),[0,0,-1]⟩
def cg87 : Guess := ⟨([1,2,1],[0,2,1]),[0,0,1]⟩
def cg88 : Guess := ⟨([-1,0,1],[0,0,1]),[1,2,1]⟩
def cg89 : Guess := ⟨([0,0,1],[-1,0,1]),[0,2,1]⟩
def cg90 : Guess := ⟨([0,2,1],[1,2,1]),[-1,0,1]⟩
def cg91 : Guess := ⟨([1,3,2],[0,4,2]),[0,0,0,1]⟩
def cg92 : Guess := ⟨([1,2],[0,2]),[0,-1,-1,1,1]⟩
def cg93 : Guess := ⟨([2,1],[2]),[-1,-1,1,1]⟩
def cg94 : Guess := ⟨([1,2],[0,2,1]),[0,0,-1]⟩
def cg95 : Guess := ⟨([-1,-2],[0,0,1]),[-1,0,1]⟩
def cg96 : Guess := ⟨([0,2,1],[1,2]),[1]⟩
def cg97 : Guess := ⟨([-2,-1],[0,1]),[1,1,-2]⟩
def cg98 : Guess := ⟨([-1,0,1],[0,2,1]),[-1,-2,-1]⟩
def cg99 : Guess := ⟨([0,2,1],[-1,0,1]),[0,0,1]⟩
def cg100 : Guess := ⟨([1,2,1],[1,2]),[0,-2,-1]⟩
def cg101 : Guess := ⟨([-1],[0,2]),[2,3,-1,-3,-1]⟩
def cg102 : Guess := ⟨([1],[2,2]),[0,0,2,-1,-1]⟩
def cg103 : Guess := ⟨([0,0,-1],[1,2]),[1,0,-1]⟩
def cg104 : Guess := ⟨([0,2,1],[1,2]),[1,2,1]⟩
def cg105 : Guess := ⟨([-2,-1],[-2,0,2]),[-1,-3,-3,-1]⟩
def cg106 : Guess := ⟨([2,1],[2,2]),[1,3,2]⟩
def cg107 : Guess := ⟨([-1,1],[0,4,2]),[0,0,0,-1]⟩
def cg108 : Guess := ⟨([-1,1],[0,2]),[0,1,2]⟩
def cg109 : Guess := ⟨([1,0,-1],[1,2]),[0,0,1]⟩
def cg110 : Guess := ⟨([-1,-2],[1]),[0,0,2,3,1]⟩
def cg111 : Guess := ⟨([-1,-2],[0,0,1]),[0,-2,-1]⟩
def cg112 : Guess := ⟨([-1],[0,2,1]),[1,2]⟩
def cg113 : Guess := ⟨([-1,1],[1,1]),[0,0,-2,-1]⟩
def cg114 : Guess := ⟨([1,2],[1]),[0,1,1,-1,-1]⟩
def cg115 : Guess := ⟨([-1],[-1,0,1]),[1,2]⟩
def cg116 : Guess := ⟨([1,2],[1,2,1]),[-1,0,1]⟩
def cg117 : Guess := ⟨([2,1],[0,1]),[1,1,-1,-1]⟩
def cg118 : Guess := ⟨([1,1],[-1,1]),[0,0,2,5,2]⟩
def cg119 : Guess := ⟨([0,1],[2,1]),[1,3,1,-3,-2]⟩
def cg120 : Guess := ⟨([1,0,-1],[1,2]),[-1,-2,-1]⟩
def cg121 : Guess := ⟨([1,2,1],[1]),[1,2]⟩
def cg122 : Guess := ⟨([-1,-1],[-1,1]),[2,5,2]⟩
def cg123 : Guess := ⟨([1],[1,2]),[2,3,-1,-3,-1]⟩
def cg124 : Guess := ⟨([1],[1,2,1]),[1,0,-1]⟩
def cg125 : Guess := ⟨([1,1],[2]),[0,0,-2,-5,-2]⟩
def cg126 : Guess := ⟨([0,-1],[2]),[1,3,1,-3,-2]⟩
def cg127 : Guess := ⟨([0,2,1],[1,2]),[0,0,-1]⟩
def cg128 : Guess := ⟨([0,0,1],[1]),[1,2]⟩
def cg129 : Guess := ⟨([1],[0,0,1]),[0,-2,-1]⟩
def cg130 : Guess := ⟨([-1],[1,2]),[0,0,2,-1,-1]⟩
def cg131 : Guess := ⟨([0,-1],[2,1]),[-1,-1,2]⟩
def cg132 : Guess := ⟨([0,2,1],[-1,0,1]),[0,-1,-1]⟩
def cg133 : Guess := ⟨([-1,0,1],[0,2,1]),[0,-1,-1]⟩
def cg134 : Guess := ⟨([0,0,1],[1,2,1]),[0,2,1]⟩
def cg135 : Guess := ⟨([0,2,1],[1,2,1]),[-1,-2]⟩
def cg136 : Guess := ⟨([0,2,1],[-1,0,1]),[-1,-2,-1]⟩
def cg137 : Guess := ⟨([-1,0,1],[0,2,1]),[0,0,1]⟩
def cg138 : Guess := ⟨([-1,0,1],[0,0,1]),[-1,-2]⟩
def cg139 : Guess := ⟨([1,2,1],[0,0,1]),[1,0,-1]⟩
def cg140 : Guess := ⟨([0,-1],[2,1]),[-1,-3,-2]⟩
def cg141 : Guess := ⟨([0,1],[2,2]),[-1,-3,-2]⟩
def cg142 : Guess := ⟨([0,0,-1],[1,2]),[2,-1,-1]⟩
def cg143 : Guess := ⟨([-1,-1,2],[0,0,2]),[0,4,4,1]⟩
def cg144 : Guess := ⟨([-1,1],[0,2]),[-2,-5,-2]⟩
def cg145 : Guess := ⟨([0,0,1],[1,2,1]),[-1]⟩
def cg146 : Guess := ⟨([0,1],[2,1]),[1,1,-1,-1]⟩
def cg147 : Guess := ⟨([-1,0,1],[0,2,1]),[-1]⟩
def cg148 : Guess := ⟨([1],[1,2,1]),[1,2]⟩
def cg149 : Guess := ⟨([1,2,1],[1,2]),[-2,1,1]⟩
def cg150 : Guess := ⟨([0,0,2],[-1,-1,2]),[0,4,4,1]⟩
def cg151 : Guess := ⟨([0,2],[-1,1]),[-2,-5,-2]⟩
def cg152 : Guess := ⟨([2,2],[2,1]),[1,1,-2]⟩
def cg153 : Guess := ⟨([2,4,2],[2,5,2]),[1,-1,-1,1]⟩
def cg154 : Guess := ⟨([0,0,2],[1,1]),[0,-4,-4,-1]⟩
def cg155 : Guess := ⟨([-2,-4,-2],[0,1]),[1,-1,-1,1]⟩
def cg156 : Guess := ⟨([-1,-1],[-1,1]),[0,-1,-2]⟩
def cg157 : Guess := ⟨([1,2,1],[0,0,1]),[-1]⟩
def cg158 : Guess := ⟨([1,1],[-1,1]),[0,0,-2,-1]⟩
def cg159 : Guess := ⟨([0,2,1],[-1,0,1]),[-1]⟩
def cg160 : Guess := ⟨([1,1],[0,2]),[0,-1,-2]⟩
def cg161 : Guess := ⟨([2,1],[2,2]),[1,1,-2]⟩
def cg162 : Guess := ⟨([2,5,2],[2,4,2]),[1,-1,-1,1]⟩
def cg163 : Guess := ⟨([1],[0,0,1]),[1,2]⟩
def cg164 : Guess := ⟨([1,2,1],[0,2,1]),[-1,-2]⟩
def cg165 : Guess := ⟨([0,0,1],[-1,0,1]),[-1,-2]⟩
def cg166 : Guess := ⟨([-1,-2],[-1,0,1]),[1]⟩
def cg167 : Guess := ⟨([0,1,1],[2]),[1,4,4]⟩
def cg168 : Guess := ⟨([1,1],[0,2]),[2,5,2]⟩
def cg169 : Guess := ⟨([0,1],[2,2]),[-1,-1,2]⟩
def cg170 : Guess := ⟨([1,2],[0,2,1]),[1]⟩
def cg171 : Guess := ⟨([-2,-1],[0,1]),[1,3,2]⟩
def cg172 : Guess := ⟨([1,2],[0,2,1]),[0,1,1]⟩
def cg173 : Guess := ⟨([-1,-2],[-1,0,1]),[0,1,1]⟩
def cg174 : Guess := ⟨([1,-1],[1,1]),[0,1,2]⟩
def cg175 : Guess := ⟨([0,1,-1],[2,4]),[1]⟩
def cg176 : Guess := ⟨([-1,-2],[0,0,1]),[-2,1,1]⟩
def cg177 : Guess := ⟨([1,2],[1,2,1]),[-2,1,1]⟩
def cg178 : Guess := ⟨([2,3,1],[2,4]),[-1]⟩
def cg179 : Guess := ⟨([0,-1],[1]),[0,1,1]⟩
def cg180 : Guess := ⟨([0,1],[1,2]),[1,1]⟩
def cg181 : Guess := ⟨([1,1],[1]),[0,-1,-1]⟩
def cg182 : Guess := ⟨([1,1],[1,2]),[0,1]⟩
def cg183 : Guess := ⟨([0,1],[1,1]),[0,1,1]⟩
def cg184 : Guess := ⟨([1,1],[0,1]),[0,1,1]⟩
def cg185 : Guess := ⟨([1,1],[1,2]),[-1,-1]⟩
def cg186 : Guess := ⟨([0,1],[1,2]),[0,-1]⟩
def cg187 : Guess := ⟨([2],[1]),[0,-1,-3,-2]⟩
def cg188 : Guess := ⟨([0,-1],[1,1]),[1,1]⟩
def cg189 : Guess := ⟨([-1,-1],[0,1]),[0,1]⟩
def cg190 : Guess := ⟨([-1,-1],[0,1]),[-1,-1]⟩
def cg191 : Guess := ⟨([0,-1],[1,1]),[0,-1]⟩
def cg192 : Guess := ⟨([1,1],[0,1]),[1,3,2]⟩
def cg193 : Guess := ⟨([0,1],[1,1]),[0,1,2]⟩
def cg194 : Guess := ⟨([2],[1]),[0,1,3,2]⟩
def cg195 : Guess := ⟨([1,1],[1]),[-1,-3,-2]⟩
def cg196 : Guess := ⟨([0,-1],[1]),[0,1,2]⟩
def cg197 : Guess := ⟨([1,2],[0,0,0,2,1]),[-1]⟩
def cg198 : Guess := ⟨([-1,-2],[0,0,1]),[1]⟩
def cg199 : Guess := ⟨([1,2],[1,2,1]),[1]⟩
def cg200 : Guess := ⟨([-1,-2],[-1,-2,0,2,1]),[-1]⟩
def cg201 : Guess := ⟨([0,2,1],[1,2]),[0,1,1]⟩
def cg202 : Guess := ⟨([1,0,-1],[1,2]),[0,-1,-1]⟩
def cg203 : Guess := ⟨([2,2],[0,1]),[-1,-3,-2]⟩
def cg204 : Guess := ⟨([-2,-4],[0,-1,1]),[-1]⟩
def cg205 : Guess := ⟨([0,2],[1,1]),[0,-1,-2]⟩
def cg206 : Guess := ⟨([2,4],[2,3,1]),[-1]⟩
def cg207 : Guess := ⟨([2],[0,1,1]),[1,4,4]⟩
def cg208 : Guess := ⟨([1,2,1],[0,0,1]),[0,2,1]⟩
def cg209 : Guess := ⟨([0,1,1],[-2,1,1]),[-1,-4,-4]⟩
def cg210 : Guess := ⟨([0,0,1],[1,2,1]),[1,0,-1]⟩
def cg211 : Guess := ⟨([-1,-1],[-1,-1,2]),[0,-4,-4,-1]⟩
def cg212 : Guess := ⟨([0,1],[2,5,2]),[-1,1,1,-1]⟩
def cg213 : Guess := ⟨([-1,-2],[1]),[0,1,2,1]⟩
def cg214 : Guess := ⟨([-1],[0,1]),[-1,-3,-2]⟩
def cg215 : Guess := ⟨([-1],[1,2]),[0,-1,-2,-1]⟩
def cg216 : Guess := ⟨([1,2],[1]),[0,0,-1,-1]⟩
def cg217 : Guess := ⟨([1],[1,1]),[0,-1,-2]⟩
def cg218 : Guess := ⟨([1],[1,2]),[0,0,-1,-1]⟩
def cg219 : Guess := ⟨([1,2],[2,2]),[0,1,2,1]⟩
def cg220 : Guess := ⟨([1,2],[0,2]),[0,0,1,1]⟩
def cg221 : Guess := ⟨([1],[1,1]),[-1,-3,-2]⟩
def cg222 : Guess := ⟨([1],[2,2]),[0,-1,-2,-1]⟩
def cg223 : Guess := ⟨([-1],[0,1]),[0,-1,-2]⟩
def cg224 : Guess := ⟨([-1],[0,2]),[0,0,-1,-1]⟩
def cg225 : Guess := ⟨([2,1],[0,1,2]),[-1,-3,-3,-1]⟩
def cg226 : Guess := ⟨([1,-1],[1,3,2]),[0,0,0,-1]⟩
def cg227 : Guess := ⟨([0,1,2],[2,1]),[-1,-3,-3,-1]⟩
def cg228 : Guess := ⟨([-1,-3,-2],[-1,1]),[0,0,0,1]⟩
def cg229 : Guess := ⟨([-1],[0,1]),[0,-1,-1]⟩
def cg230 : Guess := ⟨([1,2],[0,1]),[0,-1,-1]⟩
def cg231 : Guess := ⟨([0,0,-1],[1,2]),[1]⟩
def cg232 : Guess := ⟨([0,-1],[1]),[1,3,2]⟩
def cg233 : Guess := ⟨([0,1],[1,2]),[0,-1,-1]⟩
def cg234 : Guess := ⟨([1],[1,1]),[0,-1,-1]⟩
def cg235 : Guess := ⟨([1,2],[1,1]),[0,1,1]⟩
def cg236 : Guess := ⟨([1,2,1],[1,2]),[-1]⟩
def cg237 : Guess := ⟨([1,1],[1]),[0,-1,-2]⟩
def cg238 : Guess := ⟨([1,1],[1,2]),[0,1,1]⟩
def cg239 : Guess := ⟨([1],[2]),[0,-1,-3,-2]⟩
def cg240 : Guess := ⟨([0,0,1],[1,2,1]),[1]⟩
def cg241 : Guess := ⟨([0,1],[1,1]),[1,3,2]⟩
def cg242 : Guess := ⟨([1,2,1],[0,0,1]),[1]⟩
def cg243 : Guess := ⟨([1,1],[0,1]),[0,1,2]⟩
def cg244 : Guess := ⟨([-1],[1]),[0,-1,-3,-2]⟩
def cg245 : Guess := ⟨([-1],[1]),[0,1,3,2]⟩
def cg246 : Guess := ⟨([0,-1],[1,1]),[0,-1,-1]⟩
def cg247 : Guess := ⟨([-1,-1],[0,1]),[0,1,1]⟩
def cg248 : Guess := ⟨([1],[2]),[0,1,3,2]⟩
def cg249 : Guess := ⟨([2,-1,-1],[2]),[-1,-4,-4]⟩
def cg250 : Guess := ⟨([-2,1,1],[0,1,1]),[-1,-4,-4]⟩
def cg251 : Guess := ⟨([0,-1,1],[2,3,1]),[1]⟩
def cg252 : Guess := ⟨([1,1,-2],[1,1]),[0,4,4,1]⟩
def cg253 : Guess := ⟨([-2],[-2,1,1]),[1,4,4]⟩
def cg254 : Guess := ⟨([2,3,1],[0,-1,1]),[1]⟩
def cg255 : Guess := ⟨([2,5,2],[0,1]),[-1,1,1,-1]⟩
def cg256 : Guess := ⟨([1,2],[0,1]),[1,1]⟩
def cg257 : Guess := ⟨([1,2],[1,1]),[0,1]⟩
def cg258 : Guess := ⟨([1,2],[1,1]),[-1,-1]⟩
def cg259 : Guess := ⟨([1,2],[0,1]),[0,-1]⟩
def cg260 : Guess := ⟨([2,2],[1,2]),[0,1,2,1]⟩
def cg261 : Guess := ⟨([0,2],[1,2]),[0,0,1,1]⟩
def cg262 : Guess := ⟨([2,2],[1]),[0,-1,-2,-1]⟩
def cg263 : Guess := ⟨([0,-2],[1]),[0,0,1,1]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair33_0 : List Entry := [
([0,1,2,3,4,5],⟨[0,1],[1],[],cg229,1,1,0,0,[]⟩),
([0,1,2,3,5,4],⟨[0,1],[1],[1],cg229,1,1,0,1,[⟨4,cg230,[2,-1,-1]⟩]⟩),
([0,1,2,4,3,5],⟨[0,0,1],[1,2],[1],⟨([-1,-2],[0,0,1]),[-1]⟩,1,1,0,1,[⟨5,cg230,[-2,-3,3,2]⟩]⟩),
([0,1,2,4,5,3],⟨[0,0,1],[1,2],[1],⟨([-1,-2],[0,0,1]),[-1]⟩,1,1,0,1,[⟨5,cg229,[-2,1,1]⟩]⟩),
([0,1,2,5,3,4],⟨[0,-1],[1,2],[1],cg230,-1,1,0,1,[⟨4,cg229,[2,3,-3,-2]⟩]⟩),
([0,1,2,5,4,3],⟨[0,-1],[1,2],[],cg230,-1,1,0,0,[]⟩),
([0,1,3,2,4,5],⟨[1],[0,1],[1],cg179,1,3,0,1,[⟨5,cg213,[0,-2,-3,3,2]⟩]⟩),
([0,1,3,2,5,4],⟨[1],[0,1],[1],cg179,1,1,0,1,[⟨4,cg213,[0,-2,-5,-2]⟩]⟩),
([0,1,3,4,2,5],⟨[0,-1],[1,2],[1],cg256,-1,5,0,1,[⟨4,cg179,[0,8,12,-12,-8]⟩,⟨5,cg213,[0,-2,1,9,-4,-4]⟩]⟩),
([0,1,3,4,5,2],⟨[0,-1],[1,2],[1],cg256,-1,1,0,1,[⟨5,cg179,[0,-2,-5,-2]⟩]⟩),
([0,1,3,5,2,4],⟨[1],[1,2],[1],cg213,1,5,0,1,[⟨4,cg179,[0,2,3,-3,-2]⟩,⟨5,cg256,[0,4,6,-6,-4]⟩]⟩),
([0,1,3,5,4,2],⟨[1],[1,2],[1],cg213,1,3,0,1,[⟨5,cg179,[0,-2,-3,3,2]⟩]⟩),
([0,1,4,2,3,5],⟨[1,2],[0,0,1],[1],cg231,1,10,0,1,[⟨4,cg180,[0,-162,-243,243,162]⟩,⟨5,cg232,[0,-10,-81,-390,-458,363,468,108]⟩]⟩),
([0,1,4,2,5,3],⟨[1,2],[0,0,1],[1],cg231,1,1,0,1,[⟨5,cg180,[0,-1,1]⟩]⟩),
([0,1,4,3,2,5],⟨[-1,-2],[0,1],[1],cg180,-1,2,0,2,[⟨5,cg232,[0,0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([0,1,4,3,5,2],⟨[-1,-2],[0,1],[1],cg180,-1,1,0,1,[⟨5,cg231,[0,1,-1]⟩]⟩),
([0,1,4,5,2,3],⟨[1],[0,1],[1],cg232,1,2,0,2,[⟨5,cg180,[0,0,4,12,-3,-26,-3,12,4]⟩]⟩),
([0,1,4,5,3,2],⟨[1],[0,1],[1],cg232,1,10,0,1,[⟨4,cg180,[0,-18,-27,27,18]⟩,⟨5,cg231,[0,-10,-27,-3,28,12]⟩]⟩),
([0,1,5,2,3,4],⟨[-1,-2],[0,1],[1],cg233,-1,1,1,1,[⟨5,cg214,[0,-4,-24,-47,-20,39,44,12]⟩]⟩),
([0,1,5,2,4,3],⟨[-1,-2],[0,1],[1],cg233,-1,3,0,1,[⟨5,cg215,[0,2,-1,-1]⟩]⟩),
([0,1,5,3,2,4],⟨[1,2],[1],[1],cg215,1,5,0,1,[⟨4,cg233,[0,8,12,-12,-8]⟩,⟨5,cg214,[0,14,29,-9,-26,-8]⟩]⟩),
([0,1,5,3,4,2],⟨[1,2],[1],[1],cg215,1,1,0,1,[⟨4,cg214,[0,-2,-3,3,2]⟩]⟩),
([0,1,5,4,2,3],⟨[0,1],[1],[1],cg214,1,5,0,1,[⟨4,cg233,[0,32,48,-48,-32]⟩,⟨5,cg215,[0,22,41,-21,-34,-8]⟩]⟩),
([0,1,5,4,3,2],⟨[0,1],[1],[1,3],cg214,1,1,0,1,[⟨4,cg215,[0,2,3,-3,-2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair33_0_ok : pair33_0.all (check m3 m3) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair33_24 : List Entry := [
([0,2,1,3,4,5],⟨[-1,-1],[1],[],cg234,-1,1,0,0,[]⟩),
([0,2,1,3,5,4],⟨[-1,-1],[1],[1],cg234,-1,1,0,1,[⟨4,cg235,[2,-1,-1]⟩]⟩),
([0,2,1,4,3,5],⟨[-1,-2,-1],[1,2],[1],⟨([1,2],[1,2,1]),[-1]⟩,-1,1,0,1,[⟨5,cg235,[-2,-3,3,2]⟩]⟩),
([0,2,1,4,5,3],⟨[-1,-2,-1],[1,2],[1],⟨([1,2],[1,2,1]),[-1]⟩,-1,1,0,1,[⟨5,cg234,[2,-1,-1]⟩]⟩),
([0,2,1,5,3,4],⟨[-1,-1],[1,2],[1],cg235,-1,1,0,1,[⟨4,cg234,[-2,-3,3,2]⟩]⟩),
([0,2,1,5,4,3],⟨[-1,-1],[1,2],[],cg235,-1,1,0,0,[]⟩),
([0,2,3,1,4,5],⟨[-1],[1,1],[1],cg181,-1,3,0,1,[⟨5,cg216,[-2,-5,0,5,2]⟩]⟩),
([0,2,3,1,5,4],⟨[-1],[1,1],[1],cg181,-1,1,0,1,[⟨4,cg216,[1,2,-1,-2]⟩]⟩),
([0,2,3,4,1,5],⟨[-1,-1],[1,2],[1],cg257,-1,5,0,1,[⟨4,cg181,[-8,-20,0,20,8]⟩,⟨5,cg216,[-6,-19,-10,15,16,4]⟩]⟩),
([0,2,3,4,5,1],⟨[-1,-1],[1,2],[1],cg257,-1,1,0,1,[⟨5,cg181,[-1,-2,1,2]⟩]⟩),
([0,2,3,5,1,4],⟨[-1],[1,2],[1],cg216,-1,5,0,1,[⟨4,cg181,[-2,-5,0,5,2]⟩,⟨5,cg257,[-4,-10,0,10,4]⟩]⟩),
([0,2,3,5,4,1],⟨[-1],[1,2],[1],cg216,-1,3,0,1,[⟨5,cg181,[-2,-5,0,5,2]⟩]⟩),
([0,2,4,1,3,5],⟨[-1,-2],[1,2,1],[1],cg236,-1,10,0,1,[⟨4,cg182,[-162,-405,0,405,162]⟩,⟨5,cg237,[142,577,537,-508,-967,-177,288,108]⟩]⟩),
([0,2,4,1,5,3],⟨[-1,-2],[1,2,1],[1],cg236,-1,1,0,1,[⟨5,cg182,[2,3,1]⟩]⟩),
([0,2,4,3,1,5],⟨[-1,-2],[1,1],[1],cg182,-1,2,0,2,[⟨5,cg237,[4,20,25,-20,-58,-20,25,20,4]⟩]⟩),
([0,2,4,3,5,1],⟨[-1,-2],[1,1],[1],cg182,-1,1,0,1,[⟨5,cg236,[2,3,1]⟩]⟩),
([0,2,4,5,1,3],⟨[-1],[1,1],[1],cg237,-1,2,0,2,[⟨5,cg182,[4,20,25,-20,-58,-20,25,20,4]⟩]⟩),
([0,2,4,5,3,1],⟨[-1],[1,1],[1],cg237,-1,10,0,1,[⟨4,cg182,[-18,-45,0,45,18]⟩,⟨5,cg236,[-2,-17,-30,5,32,12]⟩]⟩),
([0,2,5,1,3,4],⟨[-1,-2],[1,1],[1],cg238,-1,1,1,1,[⟨5,cg217,[0,2,15,37,25,-27,-40,-12]⟩]⟩),
([0,2,5,1,4,3],⟨[-1,-2],[1,1],[1],cg238,-1,3,0,1,[⟨5,cg218,[2,1,-2,-1]⟩]⟩),
([0,2,5,3,1,4],⟨[-1,-2],[1],[1],cg218,-1,5,0,1,[⟨4,cg238,[8,20,0,-20,-8]⟩,⟨5,cg217,[6,7,-20,-15,14,8]⟩]⟩),
([0,2,5,3,4,1],⟨[-1,-2],[1],[1],cg218,-1,1,0,1,[⟨4,cg217,[-2,-5,0,5,2]⟩]⟩),
([0,2,5,4,1,3],⟨[-1,-1],[1],[1],cg217,-1,5,0,1,[⟨4,cg238,[32,80,0,-80,-32]⟩,⟨5,cg218,[14,27,-20,-35,6,8]⟩]⟩),
([0,2,5,4,3,1],⟨[-1,-1],[1],[2,3],cg217,-1,1,0,1,[⟨4,cg218,[-2,-5,0,5,2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair33_24_ok : pair33_24.all (check m3 m3) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair33_48 : List Entry := [
([0,3,1,2,4,5],⟨[-1,-1],[0,1],[1],cg183,-1,3,0,1,[⟨5,cg219,[0,2,3,-3,-2]⟩]⟩),
([0,3,1,2,5,4],⟨[-1,-1],[0,1],[1],cg183,-1,1,0,1,[⟨4,cg219,[0,2,5,2]⟩]⟩),
([0,3,1,4,2,5],⟨[-1,-1],[1,2],[1],cg258,-1,5,0,1,[⟨4,cg183,[0,-8,-12,12,8]⟩,⟨5,cg219,[0,2,-1,-9,4,4]⟩]⟩),
([0,3,1,4,5,2],⟨[-1,-1],[1,2],[1],cg258,-1,1,0,1,[⟨5,cg183,[0,2,5,2]⟩]⟩),
([0,3,1,5,2,4],⟨[-2,-2],[1,2],[1],cg219,-1,5,0,1,[⟨4,cg183,[0,-2,-3,3,2]⟩,⟨5,cg258,[0,4,6,-6,-4]⟩]⟩),
([0,3,1,5,4,2],⟨[-2,-2],[1,2],[1],cg219,-1,3,0,1,[⟨5,cg183,[0,2,3,-3,-2]⟩]⟩),
([0,3,2,1,4,5],⟨[0,-1],[1,1],[1],cg184,-1,3,0,1,[⟨5,cg220,[-2,-5,0,5,2]⟩]⟩),
([0,3,2,1,5,4],⟨[0,-1],[1,1],[1],cg184,-1,1,0,1,[⟨4,cg220,[1,2,-1,-2]⟩]⟩),
([0,3,2,4,1,5],⟨[0,-1],[1,2],[1],cg259,-1,5,0,1,[⟨4,cg184,[-8,-20,0,20,8]⟩,⟨5,cg220,[-6,-19,-10,15,16,4]⟩]⟩),
([0,3,2,4,5,1],⟨[0,-1],[1,2],[1],cg259,-1,1,0,1,[⟨5,cg184,[-1,-2,1,2]⟩]⟩),
([0,3,2,5,1,4],⟨[0,-2],[1,2],[1],cg220,-1,5,0,1,[⟨4,cg184,[-2,-5,0,5,2]⟩,⟨5,cg259,[-4,-10,0,10,4]⟩]⟩),
([0,3,2,5,4,1],⟨[0,-2],[1,2],[1],cg220,-1,3,0,1,[⟨5,cg184,[-2,-5,0,5,2]⟩]⟩),
([0,3,4,1,2,5],⟨[-1,-2],[1,1],[1],cg185,-1,5,0,0,[⟨4,cg186,[32]⟩,⟨5,cg239,[27,52,16]⟩]⟩),
([0,3,4,1,5,2],⟨[-1,-2],[1,1],[1],cg185,-1,1,0,2,[⟨5,cg186,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([0,3,4,2,1,5],⟨[-1,-2],[0,1],[1],cg186,-1,5,0,0,[⟨4,cg185,[-32]⟩,⟨5,cg239,[9,20,-16]⟩]⟩),
([0,3,4,2,5,1],⟨[-1,-2],[0,1],[1],cg186,-1,1,0,2,[⟨5,cg185,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([0,3,4,5,1,2],⟨[-2],[1],[1],cg239,-1,5,0,0,[⟨4,cg185,[-2]⟩,⟨5,cg186,[-1]⟩]⟩),
([0,3,4,5,2,1],⟨[-2],[1],[1],cg239,-1,5,0,0,[⟨4,cg186,[2]⟩,⟨5,cg185,[1]⟩]⟩),
([0,3,5,1,2,4],⟨[-1,-2],[2,2],[1],cg260,-1,2,0,1,[⟨5,cg187,[0,-2,-3,3,2]⟩]⟩),
([0,3,5,1,4,2],⟨[-1,-2],[2,2],[1,2,2],cg260,-1,2,0,0,[⟨4,cg187,[-1]⟩]⟩),
([0,3,5,2,1,4],⟨[-1,-2],[0,2],[1],cg261,-1,2,0,1,[⟨5,cg187,[-2,-5,0,5,2]⟩]⟩),
([0,3,5,2,4,1],⟨[-1,-2],[0,2],[1,2,2],cg261,-1,2,0,0,[⟨4,cg187,[-1]⟩]⟩),
([0,3,5,4,1,2],⟨[-1],[2],[1],cg187,-1,2,0,1,[⟨4,cg260,[0,2,3,-3,-2]⟩]⟩),
([0,3,5,4,2,1],⟨[-1],[2],[1],cg187,-1,2,0,1,[⟨4,cg261,[2,5,0,-5,-2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair33_48_ok : pair33_48.all (check m3 m3) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair33_72 : List Entry := [
([0,4,1,2,3,5],⟨[-1,-2,-1],[0,0,1],[1],cg240,-1,10,0,1,[⟨4,cg188,[0,162,243,-243,-162]⟩,⟨5,cg241,[0,10,81,390,458,-363,-468,-108]⟩]⟩),
([0,4,1,2,5,3],⟨[-1,-2,-1],[0,0,1],[1],cg240,-1,1,0,1,[⟨5,cg188,[0,1,-1]⟩]⟩),
([0,4,1,3,2,5],⟨[1,1],[0,1],[1],cg188,1,2,0,2,[⟨5,cg241,[0,0,4,12,-3,-26,-3,12,4]⟩]⟩),
([0,4,1,3,5,2],⟨[1,1],[0,1],[1],cg188,1,1,0,1,[⟨5,cg240,[0,-1,1]⟩]⟩),
([0,4,1,5,2,3],⟨[-1,-1],[0,1],[1],cg241,-1,2,0,2,[⟨5,cg188,[0,0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([0,4,1,5,3,2],⟨[-1,-1],[0,1],[1],cg241,-1,10,0,1,[⟨4,cg188,[0,18,27,-27,-18]⟩,⟨5,cg240,[0,10,27,3,-28,-12]⟩]⟩),
([0,4,2,1,3,5],⟨[0,0,-1],[1,2,1],[1],cg242,-1,10,0,1,[⟨4,cg189,[162,405,0,-405,-162]⟩,⟨5,cg243,[142,577,537,-508,-967,-177,288,108]⟩]⟩),
([0,4,2,1,5,3],⟨[0,0,-1],[1,2,1],[1],cg242,-1,1,0,1,[⟨5,cg189,[-2,-3,-1]⟩]⟩),
([0,4,2,3,1,5],⟨[0,1],[1,1],[1],cg189,1,2,0,2,[⟨5,cg243,[4,20,25,-20,-58,-20,25,20,4]⟩]⟩),
([0,4,2,3,5,1],⟨[0,1],[1,1],[1],cg189,1,1,0,1,[⟨5,cg242,[2,3,1]⟩]⟩),
([0,4,2,5,1,3],⟨[0,-1],[1,1],[1],cg243,-1,2,0,2,[⟨5,cg189,[-4,-20,-25,20,58,20,-25,-20,-4]⟩]⟩),
([0,4,2,5,3,1],⟨[0,-1],[1,1],[1],cg243,-1,10,0,1,[⟨4,cg189,[18,45,0,-45,-18]⟩,⟨5,cg242,[-2,-17,-30,5,32,12]⟩]⟩),
([0,4,3,1,2,5],⟨[0,1],[1,1],[1],cg190,1,5,0,0,[⟨4,cg191,[-32]⟩,⟨5,cg244,[-27,-52,-16]⟩]⟩),
([0,4,3,1,5,2],⟨[0,1],[1,1],[1],cg190,1,1,0,2,[⟨5,cg191,[0,0,4,4,-7,-8,2,4,1]⟩]⟩),
([0,4,3,2,1,5],⟨[1,1],[0,1],[1],cg191,1,5,0,0,[⟨4,cg190,[32]⟩,⟨5,cg244,[-9,-20,16]⟩]⟩),
([0,4,3,2,5,1],⟨[1,1],[0,1],[1],cg191,1,1,0,2,[⟨5,cg190,[0,0,4,4,-7,-8,2,4,1]⟩]⟩),
([0,4,3,5,1,2],⟨[1],[1],[1],cg244,1,5,0,0,[⟨4,cg190,[2]⟩,⟨5,cg191,[1]⟩]⟩),
([0,4,3,5,2,1],⟨[1],[1],[1],cg244,1,5,0,0,[⟨4,cg191,[-2]⟩,⟨5,cg190,[-1]⟩]⟩),
([0,4,5,1,2,3],⟨[0,-1],[1,1],[1],cg192,-1,5,0,0,[⟨4,cg193,[-4]⟩,⟨5,cg245,[1,-2]⟩]⟩),
([0,4,5,1,3,2],⟨[0,-1],[1,1],[1],cg192,-1,1,0,0,[⟨5,cg193,[1]⟩]⟩),
([0,4,5,2,1,3],⟨[-1,-1],[0,1],[1],cg193,-1,5,0,0,[⟨4,cg192,[4]⟩,⟨5,cg245,[-3,-2]⟩]⟩),
([0,4,5,2,3,1],⟨[-1,-1],[0,1],[1],cg193,-1,1,0,0,[⟨5,cg192,[1]⟩]⟩),
([0,4,5,3,1,2],⟨[1],[1],[1],cg245,1,5,0,0,[⟨4,cg192,[1]⟩,⟨5,cg193,[2]⟩]⟩),
([0,4,5,3,2,1],⟨[1],[1],[1],cg245,1,5,0,0,[⟨4,cg193,[-1]⟩,⟨5,cg192,[-2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair33_72_ok : pair33_72.all (check m3 m3) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair33_96 : List Entry := [
([0,5,1,2,3,4],⟨[1,1],[0,1],[1],cg246,1,1,1,1,[⟨5,cg221,[0,-4,-24,-47,-20,39,44,12]⟩]⟩),
([0,5,1,2,4,3],⟨[1,1],[0,1],[1],cg246,1,3,0,1,[⟨5,cg222,[0,-2,1,1]⟩]⟩),
([0,5,1,3,2,4],⟨[-2,-2],[1],[1],cg222,-1,5,0,1,[⟨4,cg246,[0,-8,-12,12,8]⟩,⟨5,cg221,[0,-14,-29,9,26,8]⟩]⟩),
([0,5,1,3,4,2],⟨[-2,-2],[1],[1],cg222,-1,1,0,1,[⟨4,cg221,[0,2,3,-3,-2]⟩]⟩),
([0,5,1,4,2,3],⟨[-1,-1],[1],[1],cg221,-1,5,0,1,[⟨4,cg246,[0,-32,-48,48,32]⟩,⟨5,cg222,[0,-22,-41,21,34,8]⟩]⟩),
([0,5,1,4,3,2],⟨[-1,-1],[1],[1,3],cg221,-1,1,0,1,[⟨4,cg222,[0,-2,-3,3,2]⟩]⟩),
([0,5,2,1,3,4],⟨[0,1],[1,1],[1],cg247,1,1,1,1,[⟨5,cg223,[0,2,15,37,25,-27,-40,-12]⟩]⟩),
([0,5,2,1,4,3],⟨[0,1],[1,1],[1],cg247,1,3,0,1,[⟨5,cg224,[-2,-1,2,1]⟩]⟩),
([0,5,2,3,1,4],⟨[0,2],[1],[1],cg224,1,5,0,1,[⟨4,cg247,[-8,-20,0,20,8]⟩,⟨5,cg223,[-6,-7,20,15,-14,-8]⟩]⟩),
([0,5,2,3,4,1],⟨[0,2],[1],[1],cg224,1,1,0,1,[⟨4,cg223,[2,5,0,-5,-2]⟩]⟩),
([0,5,2,4,1,3],⟨[0,1],[1],[1],cg223,1,5,0,1,[⟨4,cg247,[-32,-80,0,80,32]⟩,⟨5,cg224,[-14,-27,20,35,-6,-8]⟩]⟩),
([0,5,2,4,3,1],⟨[0,1],[1],[2,3],cg223,1,1,0,1,[⟨4,cg224,[2,5,0,-5,-2]⟩]⟩),
([0,5,3,1,2,4],⟨[-1],[2,2],[1],cg262,-1,2,0,1,[⟨5,cg194,[0,-2,-3,3,2]⟩]⟩),
([0,5,3,1,4,2],⟨[-1],[2,2],[1,2,2],cg262,-1,2,0,0,[⟨4,cg194,[-1]⟩]⟩),
([0,5,3,2,1,4],⟨[1],[0,2],[1],cg263,1,2,0,1,[⟨5,cg194,[-2,-5,0,5,2]⟩]⟩),
([0,5,3,2,4,1],⟨[1],[0,2],[1,2,2],cg263,1,2,0,0,[⟨4,cg194,[-1]⟩]⟩),
([0,5,3,4,1,2],⟨[-1],[2],[1],cg194,-1,2,0,1,[⟨4,cg262,[0,2,3,-3,-2]⟩]⟩),
([0,5,3,4,2,1],⟨[-1],[2],[1],cg194,-1,2,0,1,[⟨4,cg263,[-2,-5,0,5,2]⟩]⟩),
([0,5,4,1,2,3],⟨[-1],[1,1],[1],cg195,-1,5,0,0,[⟨4,cg196,[4]⟩,⟨5,cg248,[-1,2]⟩]⟩),
([0,5,4,1,3,2],⟨[-1],[1,1],[1],cg195,-1,1,0,0,[⟨5,cg196,[-1]⟩]⟩),
([0,5,4,2,1,3],⟨[1],[0,1],[1],cg196,1,5,0,0,[⟨4,cg195,[4]⟩,⟨5,cg248,[3,2]⟩]⟩),
([0,5,4,2,3,1],⟨[1],[0,1],[1],cg196,1,1,0,0,[⟨5,cg195,[1]⟩]⟩),
([0,5,4,3,1,2],⟨[-2],[1],[1],cg248,-1,5,0,0,[⟨4,cg195,[1]⟩,⟨5,cg196,[-2]⟩]⟩),
([0,5,4,3,2,1],⟨[-2],[1],[1],cg248,-1,5,0,0,[⟨4,cg196,[1]⟩,⟨5,cg195,[-2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair33_96_ok : pair33_96.all (check m3 m3) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair33 : Batch := ⟨m3,m3,pair33_0 ++ pair33_24 ++ pair33_48 ++ pair33_72 ++ pair33_96⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair33_ok : pair33.ok := join (join (join (join (pair33_0_ok) pair33_24_ok) pair33_48_ok) pair33_72_ok) pair33_96_ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_0 : List Entry := [
([0,1,2,3,4,5,6,7],⟨[0,1],[1],[],cg54,2,1,0,0,[]⟩),
([0,1,2,3,4,5,7,6],⟨[0,1],[1],[1],cg54,2,2,0,1,[⟨6,cg171,[-1,-1,2]⟩]⟩),
([0,1,2,3,5,4,6,7],⟨[0,1],[1],[1],cg54,2,1,0,3,[⟨4,cg6,[0,0,0,8,44,62,-43,-142,-43,62,44,8]⟩]⟩),
([0,1,2,3,5,4,7,6],⟨[0,1],[1],[1],cg54,2,2,0,1,[⟨6,cg171,[-1,-1,2]⟩]⟩),
([0,1,2,6,4,5,3,7],⟨[-1,-1,-1],[2,1],[1],cg225,-2,6,0,1,[⟨6,cg54,[0,-2,1,1]⟩]⟩),
([0,1,2,6,4,5,7,3],⟨[-1,-1,-1],[2,1],[1],cg225,-2,1,0,1,[⟨5,cg6,[0,2,1]⟩]⟩),
([0,1,2,6,5,4,3,7],⟨[-1,-1,-1],[2,1],[1],cg225,-2,6,0,1,[⟨6,cg54,[0,-2,1,1]⟩]⟩),
([0,1,2,6,5,4,7,3],⟨[-1,-1,-1],[2,1],[1],cg225,-2,48,0,1,[⟨6,cg171,[0,16,18,-33,-7,6]⟩,⟨7,cg54,[0,24,44,-16,-18,-11,-17,-6]⟩]⟩),
([0,1,2,7,4,5,3,6],⟨[-1],[2,1],[1],cg171,2,4,0,1,[⟨6,cg54,[0,0,-2,-3,3,2]⟩,⟨7,cg225,[0,-4,-8,3,7,2]⟩]⟩),
([0,1,2,7,4,5,6,3],⟨[-1],[2,1],[1],cg171,2,4,0,2,[⟨7,cg54,[0,0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([0,1,2,7,5,4,3,6],⟨[-1],[2,1],[1],cg171,2,2,0,2,[⟨4,cg6,[0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([0,1,2,7,5,4,6,3],⟨[-1],[2,1],[1],cg171,2,4,0,2,[⟨7,cg54,[0,0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([0,1,4,3,2,5,6,7],⟨[-1,2,1],[2],[1],cg28,1,4,0,1,[⟨6,cg29,[-2,-5,-2]⟩]⟩),
([0,1,4,3,2,5,7,6],⟨[-1,2,1],[2],[1],cg28,1,8,0,1,[⟨5,cg197,[0,-250,-471,157,283,207,74]⟩,⟨7,cg29,[0,-266,-543,449,1029,-33,-488,-148]⟩]⟩),
([0,1,4,3,5,2,6,7],⟨[-1,2,1],[2],[1],cg28,1,4,0,1,[⟨6,cg29,[-2,-5,-2]⟩]⟩),
([0,1,4,3,5,2,7,6],⟨[-1,2,1],[2],[1],cg28,1,632,0,1,[⟨5,cg172,[0,-562,-1063,339,631,481,174]⟩,⟨7,cg29,[0,-1826,-2255,4775,3413,-1927,-1832,-348]⟩]⟩),
([0,1,4,6,2,5,3,7],⟨[-1,0,-1],[2],[1],cg29,-1,16,0,1,[⟨6,cg28,[0,2,11,7,-17,-5,2]⟩,⟨7,cg198,[0,32,40,-60,-20,8]⟩]⟩),
([0,1,4,6,2,5,7,3],⟨[-1,0,-1],[2],[1],cg29,-1,40,0,1,[⟨5,cg197,[0,86,101,-193,-77,61,22]⟩,⟨7,cg28,[0,-6,-37,65,151,-185,-32,44]⟩]⟩),
([0,1,4,6,5,2,3,7],⟨[-1,0,-1],[2],[1],cg29,-1,16,0,1,[⟨6,cg28,[0,2,11,7,-17,-5,2]⟩,⟨7,cg198,[0,32,40,-60,-20,8]⟩]⟩),
([0,1,4,6,5,2,7,3],⟨[-1,0,-1],[2],[1],cg29,-1,1480,0,1,[⟨5,cg172,[0,1138,1563,-2129,-1231,453,206]⟩,⟨7,cg28,[0,1822,1733,-3903,-239,-113,288,412]⟩]⟩),
([0,1,4,7,2,5,3,6],⟨[-1,-2,1],[2,4],[1],cg198,1,80,0,1,[⟨6,cg28,[0,194,-53,-881,211,455,74]⟩,⟨7,cg29,[0,-160,-2408,-5276,-280,5120,2708,296]⟩]⟩),
([0,1,4,7,2,5,6,3],⟨[-1,-2,1],[2,4],[1],cg198,1,64,0,1,[⟨6,cg29,[0,-1158,-3113,-529,2919,1679,202]⟩,⟨7,cg28,[0,128,-704,-5424,-5424,5516,5100,808]⟩]⟩),
([0,1,4,7,5,2,3,6],⟨[-1,-2,1],[2,4],[1],cg198,1,1480,0,1,[⟨5,cg172,[0,6878,-1931,-31323,7543,16199,2634]⟩,⟨7,cg29,[0,3918,-30923,-128771,-44991,146243,59792,-5268]⟩]⟩),
([0,1,4,7,5,2,6,3],⟨[-1,-2,1],[2,4],[1],cg198,1,448,0,1,[⟨5,cg172,[0,1126,2873,257,-2647,-1439,-170]⟩,⟨7,cg28,[0,-230,3459,10313,577,-10707,-3752,340]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_0_ok : pair44_0.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_24 : List Entry := [
([0,1,5,3,2,4,6,7],⟨[1,2,-1],[0,0,2],[1],cg55,1,1,0,2,[⟨7,cg56,[0,0,-4,-20,-33,-20,-4]⟩]⟩),
([0,1,5,3,2,4,7,6],⟨[1,2,-1],[0,0,2],[1],cg55,1,552,0,1,[⟨4,cg7,[0,3250,19191,14677,-27607,-11433,1922]⟩,⟨7,cg104,[0,4354,8827,5731,-9947,-38587,14246,15376]⟩]⟩),
([0,1,5,3,4,2,6,7],⟨[1,2,-1],[0,0,2],[1],cg55,1,1,0,2,[⟨7,cg56,[0,0,-4,-20,-33,-20,-4]⟩]⟩),
([0,1,5,3,4,2,7,6],⟨[1,2,-1],[0,0,2],[1],cg55,1,144,0,1,[⟨6,cg56,[0,-1354,-5919,-3271,7981,3093,-530]⟩,⟨7,cg104,[0,288,-6424,-15668,4688,17464,1772,-2120]⟩]⟩),
([0,1,5,6,2,4,3,7],⟨[-1,-4,-1],[0,4,2],[1],cg104,-1,4968,0,1,[⟨4,cg7,[0,-15130,-32811,5555,27355,13065,1966]⟩,⟨7,cg56,[0,5194,39135,19243,-97911,-24963,43574,15728]⟩]⟩),
([0,1,5,6,2,4,7,3],⟨[-1,-4,-1],[0,4,2],[1],cg104,-1,1272,0,1,[⟨4,cg7,[0,-10330,-35991,-17483,37723,23847,2234]⟩,⟨7,cg55,[0,7786,45203,15381,-110783,-25493,50034,17872]⟩]⟩),
([0,1,5,6,4,2,3,7],⟨[-1,-4,-1],[0,4,2],[1],cg104,-1,1296,0,1,[⟨6,cg55,[0,11522,24987,-4225,-20825,-9957,-1502]⟩,⟨7,cg56,[0,-2592,24056,121004,97508,-104696,-111248,-24032]⟩]⟩),
([0,1,5,6,4,2,7,3],⟨[-1,-4,-1],[0,4,2],[1],cg104,-1,336,0,1,[⟨6,cg56,[0,-274,-771,-167,757,417,38]⟩,⟨7,cg55,[0,-672,-3024,-3152,1840,3492,1364,152]⟩]⟩),
([0,1,5,7,2,4,3,6],⟨[1,-2,-1],[0,4,2],[1],cg56,1,424,0,1,[⟨4,cg7,[0,-1818,-3439,1881,3219,379,-222]⟩,⟨7,cg104,[0,-970,1109,6855,-545,-4895,-1554]⟩]⟩),
([0,1,5,7,2,4,6,3],⟨[1,-2,-1],[0,4,2],[1],cg56,1,64,0,1,[⟨4,cg7,[0,-1158,-3113,-529,2919,1679,202]⟩,⟨7,cg55,[0,-1030,815,6499,-389,-4481,-1414]⟩]⟩),
([0,1,5,7,4,2,3,6],⟨[1,-2,-1],[0,4,2],[1],cg56,1,112,0,1,[⟨6,cg55,[0,2486,4617,-2683,-4247,-459,286]⟩,⟨7,cg104,[0,224,8264,22636,7936,-19400,-16228,-3432]⟩]⟩),
([0,1,5,7,4,2,6,3],⟨[1,-2,-1],[0,4,2],[1],cg56,1,448,0,1,[⟨6,cg104,[0,-1126,-2873,-257,2647,1439,170]⟩,⟨7,cg55,[0,896,-4928,-18160,-4640,14324,10468,2040]⟩]⟩),
([0,2,1,3,4,5,6,7],⟨[-3,-2],[2],[1],cg12,-1,20,0,1,[⟨6,cg105,[0,-2,1,1]⟩]⟩),
([0,2,1,3,4,5,7,6],⟨[-3,-2],[2],[1],cg12,-1,15,0,0,[⟨5,cg4,[51,44,8]⟩,⟨6,cg106,[12,8]⟩]⟩),
([0,2,1,3,5,4,6,7],⟨[-3,-2],[2],[1],cg12,-1,20,0,1,[⟨6,cg105,[0,-2,1,1]⟩]⟩),
([0,2,1,3,5,4,7,6],⟨[-3,-2],[2],[1],cg12,-1,60,0,0,[⟨6,cg106,[-147,-182,104]⟩,⟨7,cg105,[720,988,208]⟩]⟩),
([0,2,1,6,4,5,3,7],⟨[-4,-1,2],[4,2],[1],cg105,1,1728,0,0,[⟨6,cg12,[108,-181,-6]⟩,⟨7,cg106,[556,-1212,-40]⟩]⟩),
([0,2,1,6,4,5,7,3],⟨[-4,-1,2],[4,2],[1],cg105,1,3312,0,0,[⟨5,cg4,[3313,4652,1940]⟩,⟨7,cg12,[-828,-3935,3484,3880]⟩]⟩),
([0,2,1,6,5,4,3,7],⟨[-4,-1,2],[4,2],[1],cg105,1,1728,0,0,[⟨6,cg12,[108,-181,-6]⟩,⟨7,cg106,[556,-1212,-40]⟩]⟩),
([0,2,1,6,5,4,7,3],⟨[-4,-1,2],[4,2],[1],cg105,1,2880,0,0,[⟨6,cg106,[-1307,-1636,-604]⟩,⟨7,cg12,[-720,-13344,-10700,252,1208]⟩]⟩),
([0,2,1,7,4,5,3,6],⟨[-4,-3],[4,2],[1],cg106,-1,320,0,0,[⟨6,cg12,[20,-357,-78]⟩,⟨7,cg105,[-644,-480,-156]⟩]⟩),
([0,2,1,7,4,5,6,3],⟨[-4,-3],[4,2],[1],cg106,-1,256,0,0,[⟨4,cg132,[1289,462]⟩,⟨7,cg12,[5092,8405,4724,1155]⟩]⟩),
([0,2,1,7,5,4,3,6],⟨[-4,-3],[4,2],[1],cg106,-1,320,0,0,[⟨6,cg12,[20,-357,-78]⟩,⟨7,cg105,[-644,-480,-156]⟩]⟩),
([0,2,1,7,5,4,6,3],⟨[-4,-3],[4,2],[1],cg106,-1,16,0,0,[⟨4,cg4,[529,190]⟩,⟨7,cg12,[-4,-1051,-1316,-285]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_24_ok : pair44_24.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_48 : List Entry := [
([0,2,4,3,1,5,6,7],⟨[1,-5,-2],[-2,2],[1],cg107,-1,1728,0,0,[⟨6,cg13,[-283,-169,6]⟩,⟨7,cg108,[1728,1132,-40]⟩]⟩),
([0,2,4,3,1,5,7,6],⟨[1,-5,-2],[-2,2],[1],cg107,-1,3312,0,0,[⟨5,cg5,[601,-772,1940]⟩,⟨7,cg13,[2711,-737,-8156,-3880]⟩]⟩),
([0,2,4,3,5,1,6,7],⟨[1,-5,-2],[-2,2],[1],cg107,-1,1728,0,0,[⟨6,cg13,[-283,-169,6]⟩,⟨7,cg108,[1728,1132,-40]⟩]⟩),
([0,2,4,3,5,1,7,6],⟨[1,-5,-2],[-2,2],[1],cg107,-1,2880,0,0,[⟨6,cg108,[275,-428,604]⟩,⟨7,cg13,[2880,-3980,-4208,4580,1208]⟩]⟩),
([0,2,4,6,1,5,3,7],⟨[-1,2],[2],[1],cg13,1,20,0,1,[⟨6,cg107,[-2,-1,2,1]⟩]⟩),
([0,2,4,6,1,5,7,3],⟨[-1,2],[2],[1],cg13,1,15,0,0,[⟨5,cg5,[15,-28,8]⟩,⟨6,cg108,[-4,8]⟩]⟩),
([0,2,4,6,5,1,3,7],⟨[-1,2],[2],[1],cg13,1,20,0,1,[⟨6,cg107,[-2,-1,2,1]⟩]⟩),
([0,2,4,6,5,1,7,3],⟨[-1,2],[2],[1],cg13,1,60,0,0,[⟨6,cg108,[-139,-390,-104]⟩,⟨7,cg107,[-60,-572,208]⟩]⟩),
([0,2,4,7,1,5,3,6],⟨[1,-3],[-2,2],[1],cg108,-1,256,0,0,[⟨4,cg133,[827,-462]⟩,⟨7,cg13,[256,-2422,1259,-1155]⟩]⟩),
([0,2,4,7,1,5,6,3],⟨[1,-3],[-2,2],[1],cg108,-1,320,0,0,[⟨6,cg13,[-299,-201,78]⟩,⟨7,cg107,[320,-168,156]⟩]⟩),
([0,2,4,7,5,1,3,6],⟨[1,-3],[-2,2],[1],cg108,-1,16,0,0,[⟨4,cg5,[339,-190]⟩,⟨7,cg13,[16,-726,-461,285]⟩]⟩),
([0,2,4,7,5,1,6,3],⟨[1,-3],[-2,2],[1],cg108,-1,320,0,0,[⟨6,cg13,[-299,-201,78]⟩,⟨7,cg107,[320,-168,156]⟩]⟩),
([0,2,5,3,1,4,6,7],⟨[3,-1],[-2,2],[1],cg30,1,5120,0,0,[⟨4,cg10,[-1100,688]⟩,⟨6,cg31,[-531,593,-344]⟩]⟩),
([0,2,5,3,1,4,7,6],⟨[3,-1],[-2,2],[1],cg30,1,1024,0,0,[⟨4,cg10,[-2628,349]⟩,⟨7,cg31,[-3541,5319,-2792]⟩]⟩),
([0,2,5,3,4,1,6,7],⟨[3,-1],[-2,2],[1],cg30,1,448,0,0,[⟨4,cg11,[404,-208]⟩,⟨6,cg31,[-83,-7,104]⟩]⟩),
([0,2,5,3,4,1,7,6],⟨[3,-1],[-2,2],[1],cg30,1,1456,0,0,[⟨4,cg11,[3412,-453]⟩,⟨7,cg31,[-2923,337,3624]⟩]⟩),
([0,2,5,6,1,4,3,7],⟨[-4,-1],[4,2],[1],cg31,-1,448,0,0,[⟨4,cg10,[612,208]⟩,⟨6,cg30,[28,215,104]⟩]⟩),
([0,2,5,6,1,4,7,3],⟨[-4,-1],[4,2],[1],cg31,-1,1456,0,0,[⟨4,cg10,[3865,453]⟩,⟨7,cg30,[-364,-6911,-3624]⟩]⟩),
([0,2,5,6,4,1,3,7],⟨[-4,-1],[4,2],[1],cg31,-1,5120,0,0,[⟨4,cg11,[-1788,-688]⟩,⟨6,cg30,[-1468,-1281,-344]⟩]⟩),
([0,2,5,6,4,1,7,3],⟨[-4,-1],[4,2],[1],cg31,-1,1024,0,0,[⟨4,cg11,[-2977,-349]⟩,⟨7,cg30,[11652,10903,2792]⟩]⟩),
([0,2,5,7,1,4,3,6],⟨[4,-1,-1],[-4,2,2],[1],cg249,1,13120,0,0,[⟨6,cg30,[820,503,-144]⟩,⟨7,cg31,[-1044,-4024,2028,1728]⟩]⟩),
([0,2,5,7,1,4,6,3],⟨[4,-1,-1],[-4,2,2],[1],cg249,1,1184,0,0,[⟨4,cg10,[258,393,61]⟩,⟨7,cg30,[296,-442,257,305]⟩]⟩),
([0,2,5,7,4,1,3,6],⟨[4,-1,-1],[-4,2,2],[1],cg249,1,1184,0,0,[⟨4,cg11,[-74,-271,61]⟩,⟨7,cg31,[690,41,-658,-305]⟩]⟩),
([0,2,5,7,4,1,6,3],⟨[4,-1,-1],[-4,2,2],[1],cg249,1,13120,0,0,[⟨6,cg31,[173,-791,-144]⟩,⟨7,cg30,[3280,2896,-3156,-1728]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_48_ok : pair44_48.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_72 : List Entry := [
([0,4,1,3,2,5,6,7],⟨[-2,-2,-1],[2],[1],cg32,-1,16,0,1,[⟨6,cg33,[8,32,32,-15,-38,-17,-2]⟩,⟨7,cg199,[-40,-108,-20,100,60,8]⟩]⟩),
([0,4,1,3,2,5,7,6],⟨[-2,-2,-1],[2],[1],cg32,-1,40,0,1,[⟨5,cg200,[-92,-214,62,285,52,-71,-22]⟩,⟨7,cg33,[-164,-766,-1120,-209,944,931,340,44]⟩]⟩),
([0,4,1,3,5,2,6,7],⟨[-2,-2,-1],[2],[1],cg32,-1,16,0,1,[⟨6,cg33,[8,32,32,-15,-38,-17,-2]⟩,⟨7,cg199,[-40,-108,-20,100,60,8]⟩]⟩),
([0,4,1,3,5,2,7,6],⟨[-2,-2,-1],[2],[1],cg32,-1,1480,0,1,[⟨5,cg173,[-1076,-2422,876,3205,406,-783,-206]⟩,⟨7,cg33,[-3564,-11806,-8806,4583,9774,6811,2596,412]⟩]⟩),
([0,4,1,6,2,5,3,7],⟨[-2,0,1],[2],[1],cg33,1,4,0,1,[⟨6,cg32,[-1,-1,2]⟩]⟩),
([0,4,1,6,2,5,7,3],⟨[-2,0,1],[2],[1],cg33,1,8,0,1,[⟨5,cg200,[228,622,204,-385,-358,-237,-74]⟩,⟨7,cg32,[4,-222,-402,583,946,-213,-548,-148]⟩]⟩),
([0,4,1,6,5,2,3,7],⟨[-2,0,1],[2],[1],cg33,1,4,0,1,[⟨6,cg32,[-1,-1,2]⟩]⟩),
([0,4,1,6,5,2,7,3],⟨[-2,0,1],[2],[1],cg33,1,632,0,1,[⟨5,cg173,[516,1418,494,-855,-836,-563,-174]⟩,⟨7,cg32,[1348,2278,-2996,-3687,2252,1757,-604,-348]⟩]⟩),
([0,4,1,7,2,5,3,6],⟨[-2,-4,-1],[2,4],[1],cg199,-1,64,0,1,[⟨6,cg32,[-16,-1012,-2228,545,2446,467,-202]⟩,⟨7,cg33,[-2056,-9596,-12604,2288,15216,8116,-556,-808]⟩]⟩),
([0,4,1,7,2,5,6,3],⟨[-2,-4,-1],[2,4],[1],cg199,-1,80,0,1,[⟨6,cg33,[-464,-1356,-416,1345,954,11,-74]⟩,⟨7,cg32,[40,-1372,-5056,-3244,4380,4912,636,-296]⟩]⟩),
([0,4,1,7,5,2,3,6],⟨[-2,-4,-1],[2,4],[1],cg199,-1,448,0,1,[⟨5,cg173,[-112,564,1940,-145,-1998,-419,170]⟩,⟨7,cg33,[568,7160,19632,12125,-14068,-18945,-6132,-340]⟩]⟩),
([0,4,1,7,5,2,6,3],⟨[-2,-4,-1],[2,4],[1],cg199,-1,1480,0,1,[⟨5,cg173,[-16492,-48210,-14816,47815,33942,395,-2634]⟩,⟨7,cg32,[-32244,-195002,-369478,-133403,305054,323137,96668,5268]⟩]⟩),
([0,4,2,3,1,5,6,7],⟨[1,1,1],[-1,1],[1],cg226,2,6,0,1,[⟨6,cg57,[2,1,-2,-1]⟩]⟩),
([0,4,2,3,1,5,7,6],⟨[1,1,1],[-1,1],[1],cg226,2,1,0,1,[⟨5,cg8,[1,0,-1]⟩]⟩),
([0,4,2,3,5,1,6,7],⟨[1,1,1],[-1,1],[1],cg226,2,6,0,1,[⟨6,cg57,[2,1,-2,-1]⟩]⟩),
([0,4,2,3,5,1,7,6],⟨[1,1,1],[-1,1],[1],cg226,2,48,0,1,[⟨6,cg174,[22,61,15,-55,-37,-6]⟩,⟨7,cg57,[-18,-35,35,76,8,-35,-25,-6]⟩]⟩),
([0,4,2,6,1,5,3,7],⟨[-1,-1],[1],[],cg57,-2,1,0,0,[]⟩),
([0,4,2,6,1,5,7,3],⟨[-1,-1],[1],[1],cg57,-2,2,0,1,[⟨6,cg174,[2,5,2]⟩]⟩),
([0,4,2,6,5,1,3,7],⟨[-1,-1],[1],[1],cg57,-2,1,0,3,[⟨4,cg8,[-4,-28,-61,-2,163,166,-83,-206,-59,62,44,8]⟩]⟩),
([0,4,2,6,5,1,7,3],⟨[-1,-1],[1],[1],cg57,-2,2,0,1,[⟨6,cg174,[2,5,2]⟩]⟩),
([0,4,2,7,1,5,3,6],⟨[1],[-1,1],[1],cg174,2,4,0,2,[⟨7,cg57,[-4,-20,-25,20,58,20,-25,-20,-4]⟩]⟩),
([0,4,2,7,1,5,6,3],⟨[1],[-1,1],[1],cg174,2,4,0,1,[⟨6,cg57,[2,7,5,-5,-7,-2]⟩,⟨7,cg226,[-2,-3,5,5,-3,-2]⟩]⟩),
([0,4,2,7,5,1,3,6],⟨[1],[-1,1],[1],cg174,2,4,0,2,[⟨7,cg57,[-4,-20,-25,20,58,20,-25,-20,-4]⟩]⟩),
([0,4,2,7,5,1,6,3],⟨[1],[-1,1],[1],cg174,2,2,0,2,[⟨4,cg8,[4,16,9,-29,-29,9,16,4]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_72_ok : pair44_72.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_96 : List Entry := [
([0,4,5,3,1,2,6,7],⟨[2,2,-1],[-2,0,2],[1],cg109,1,1296,0,1,[⟨6,cg58,[5320,8600,-10248,-9545,6430,945,-1502]⟩,⟨7,cg59,[-20632,-101940,-129004,67852,206612,58120,-56976,-24032]⟩]⟩),
([0,4,5,3,1,2,7,6],⟨[2,2,-1],[-2,0,2],[1],cg109,1,336,0,1,[⟨6,cg59,[-48,-404,-672,215,758,189,-38]⟩,⟨7,cg58,[360,1100,-180,-2448,-480,1500,300,-152]⟩]⟩),
([0,4,5,3,2,1,6,7],⟨[2,2,-1],[-2,0,2],[1],cg109,1,4968,0,1,[⟨4,cg9,[6980,11266,-13494,-12535,8480,1269,-1966]⟩,⟨7,cg59,[30404,100134,33108,-159743,-130034,43881,66522,15728]⟩]⟩),
([0,4,5,3,2,1,7,6],⟨[2,2,-1],[-2,0,2],[1],cg109,1,1272,0,1,[⟨4,cg9,[-7932,-35858,-37836,25415,48002,10443,-2234]⟩,⟨7,cg58,[-31092,-104090,-35510,171577,141672,-49615,-75070,-17872]⟩]⟩),
([0,4,5,6,1,2,3,7],⟨[-2,-4,-1],[2,4,2],[1],cg58,-1,1,0,2,[⟨7,cg59,[-1,-4,-2,8,7,-4,-4]⟩]⟩),
([0,4,5,6,1,2,7,3],⟨[-2,-4,-1],[2,4,2],[1],cg58,-1,144,0,1,[⟨6,cg59,[-3064,-12608,-12900,6335,15434,6273,530]⟩,⟨7,cg109,[72,-9228,-34832,-30580,18148,37688,16612,2120]⟩]⟩),
([0,4,5,6,2,1,3,7],⟨[-2,-4,-1],[2,4,2],[1],cg58,-1,1,0,2,[⟨7,cg59,[-1,-4,-2,8,7,-4,-4]⟩]⟩),
([0,4,5,6,2,1,7,3],⟨[-2,-4,-1],[2,4,2],[1],cg58,-1,552,0,1,[⟨4,cg9,[12988,50630,47322,-27665,-58388,-22965,-1922]⟩,⟨7,cg109,[26252,127098,208616,87111,-141482,-198833,-93386,-15376]⟩]⟩),
([0,4,5,7,1,2,3,6],⟨[2,0,-1],[-2,0,2],[1],cg59,1,448,0,1,[⟨6,cg109,[-112,564,1940,-145,-1998,-419,170]⟩,⟨7,cg58,[1800,2076,-7348,-5680,9360,5644,-3812,-2040]⟩]⟩),
([0,4,5,7,1,2,6,3],⟨[2,0,-1],[-2,0,2],[1],cg59,1,112,0,1,[⟨6,cg58,[1312,1820,-3936,-3995,2338,2175,286]⟩,⟨7,cg109,[-56,3796,10624,-1332,-18364,-5896,7796,3432]⟩]⟩),
([0,4,5,7,2,1,3,6],⟨[2,0,-1],[-2,0,2],[1],cg59,1,64,0,1,[⟨4,cg9,[-16,-1012,-2228,545,2446,467,-202]⟩,⟨7,cg58,[-1976,-4472,2584,8475,806,-4003,-1414]⟩]⟩),
([0,4,5,7,2,1,6,3],⟨[2,0,-1],[-2,0,2],[1],cg59,1,424,0,1,[⟨4,cg9,[884,1054,-3112,-2765,2006,1711,222]⟩,⟨7,cg109,[-1980,-4406,2914,8835,620,-4429,-1554]⟩]⟩),
([0,5,1,3,2,4,6,7],⟨[-1,-2,-2],[0,0,2],[1],cg134,-1,7,0,0,[⟨4,cg0,[-40,-68,-40]⟩,⟨7,cg135,[-33,-30,12,96,80]⟩]⟩),
([0,5,1,3,2,4,7,6],⟨[-1,-2,-2],[0,0,2],[1],cg134,-1,19,0,0,[⟨4,cg0,[56,-144,-208]⟩,⟨7,cg136,[-75,-80,16,248,208]⟩]⟩),
([0,5,1,3,4,2,6,7],⟨[-1,-2,-2],[0,0,2],[1],cg134,-1,11,0,0,[⟨5,cg0,[-504,-812,-456]⟩,⟨7,cg135,[11,-66,-196,-1168,-912]⟩]⟩),
([0,5,1,3,4,2,7,6],⟨[-1,-2,-2],[0,0,2],[1],cg134,-1,5,0,0,[⟨5,cg0,[-24,16,48]⟩,⟨7,cg136,[-5,0,-16,40,48]⟩]⟩),
([0,5,1,6,2,4,3,7],⟨[1,-2,-2],[0,4,2],[1],cg136,-1,81,0,0,[⟨4,cg0,[-244,-308,-104]⟩,⟨7,cg135,[163,-346,-332,304,208]⟩]⟩),
([0,5,1,6,2,4,7,3],⟨[1,-2,-2],[0,4,2],[1],cg136,-1,99,0,0,[⟨4,cg0,[1288,3408,1840]⟩,⟨7,cg134,[-1387,2536,3176,-2488,-1840]⟩]⟩),
([0,5,1,6,4,2,3,7],⟨[1,-2,-2],[0,4,2],[1],cg136,-1,171,0,0,[⟨5,cg0,[-980,-1348,-472]⟩,⟨7,cg135,[-171,1710,1612,-1280,-944]⟩]⟩),
([0,5,1,6,4,2,7,3],⟨[1,-2,-2],[0,4,2],[1],cg136,-1,171,0,0,[⟨5,cg0,[-536,-1200,-560]⟩,⟨7,cg134,[-171,1368,904,-920,-560]⟩]⟩),
([0,5,1,7,2,4,3,6],⟨[-1,-4,-2],[0,4,2],[1],cg135,-1,57,0,0,[⟨4,cg0,[-56,-228,-88]⟩,⟨7,cg136,[-1,222,456,176]⟩]⟩),
([0,5,1,7,2,4,6,3],⟨[-1,-4,-2],[0,4,2],[1],cg135,-1,19,0,0,[⟨4,cg0,[44,44,8]⟩,⟨7,cg134,[63,170,104,16]⟩]⟩),
([0,5,1,7,4,2,3,6],⟨[-1,-4,-2],[0,4,2],[1],cg135,-1,217,0,0,[⟨5,cg0,[-536,-652,-184]⟩,⟨7,cg136,[-217,-1302,-1304,-368]⟩]⟩),
([0,5,1,7,4,2,6,3],⟨[-1,-4,-2],[0,4,2],[1],cg135,-1,103,0,0,[⟨5,cg0,[-76,-12,40]⟩,⟨7,cg134,[103,206,-56,-80]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_96_ok : pair44_96.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_120 : List Entry := [
([0,5,2,3,1,4,6,7],⟨[0,-1],[-1,1],[1],cg60,-2,6,0,2,[⟨6,cg61,[-4,-20,-25,20,58,20,-25,-20,-4]⟩]⟩),
([0,5,2,3,1,4,7,6],⟨[0,-1],[-1,1],[1],cg60,-2,4,0,1,[⟨7,cg61,[-2,-5,0,5,2]⟩]⟩),
([0,5,2,3,4,1,6,7],⟨[0,-1],[-1,1],[1],cg60,-2,6,0,2,[⟨6,cg61,[-4,-20,-25,20,58,20,-25,-20,-4]⟩]⟩),
([0,5,2,3,4,1,7,6],⟨[0,-1],[-1,1],[1],cg60,-2,4,0,1,[⟨7,cg61,[-2,-5,0,5,2]⟩]⟩),
([0,5,2,6,1,4,3,7],⟨[-1,-1],[2,1],[1],cg61,-2,6,0,2,[⟨6,cg60,[0,0,4,12,-3,-26,-3,12,4]⟩]⟩),
([0,5,2,6,1,4,7,3],⟨[-1,-1],[2,1],[1],cg61,-2,4,0,1,[⟨7,cg60,[0,2,3,-3,-2]⟩]⟩),
([0,5,2,6,4,1,3,7],⟨[-1,-1],[2,1],[1],cg61,-2,6,0,2,[⟨6,cg60,[0,0,4,12,-3,-26,-3,12,4]⟩]⟩),
([0,5,2,6,4,1,7,3],⟨[-1,-1],[2,1],[1],cg61,-2,4,0,1,[⟨7,cg60,[0,2,3,-3,-2]⟩]⟩),
([0,5,2,7,1,4,3,6],⟨[1,-1,-1],[-2,1,1],[1],cg250,-2,6,0,0,[⟨4,cg2,[10,4]⟩,⟨7,cg61,[-3,4,-1,-2]⟩]⟩),
([0,5,2,7,1,4,6,3],⟨[1,-1,-1],[-2,1,1],[1],cg250,-2,8,0,0,[⟨4,cg2,[0,2]⟩,⟨7,cg60,[2,0,0,1]⟩]⟩),
([0,5,2,7,4,1,3,6],⟨[1,-1,-1],[-2,1,1],[1],cg250,-2,8,0,0,[⟨4,cg3,[-2,-2]⟩,⟨7,cg61,[-1,3,3,1]⟩]⟩),
([0,5,2,7,4,1,6,3],⟨[1,-1,-1],[-2,1,1],[1],cg250,-2,6,0,0,[⟨4,cg3,[6,-4]⟩,⟨7,cg60,[6,0,-5,-2]⟩]⟩),
([0,5,4,3,1,2,6,7],⟨[1,-2,-2],[-2,0,2],[1],cg137,-1,171,0,0,[⟨5,cg1,[-104,404,-472]⟩,⟨7,cg138,[67,1578,-212,-2496,-944]⟩]⟩),
([0,5,4,3,1,2,7,6],⟨[1,-2,-2],[-2,0,2],[1],cg137,-1,171,0,0,[⟨5,cg1,[104,80,-560]⟩,⟨7,cg139,[-275,960,304,-1320,-560]⟩]⟩),
([0,5,4,3,2,1,6,7],⟨[1,-2,-2],[-2,0,2],[1],cg137,-1,81,0,0,[⟨4,cg1,[-40,100,-104]⟩,⟨7,cg138,[81,-398,4,528,208]⟩]⟩),
([0,5,4,3,2,1,7,6],⟨[1,-2,-2],[-2,0,2],[1],cg137,-1,99,0,0,[⟨4,cg1,[-280,272,1840]⟩,⟨7,cg139,[-99,3920,-400,-4872,-1840]⟩]⟩),
([0,5,4,6,1,2,3,7],⟨[-1,-2,-2],[2,4,2],[1],cg139,-1,11,0,0,[⟨5,cg1,[-148,-100,-456]⟩,⟨7,cg138,[137,-470,-2164,-2480,-912]⟩]⟩),
([0,5,4,6,1,2,7,3],⟨[-1,-2,-2],[2,4,2],[1],cg139,-1,5,0,0,[⟨5,cg1,[8,80,48]⟩,⟨7,cg137,[-13,40,152,152,48]⟩]⟩),
([0,5,4,6,2,1,3,7],⟨[-1,-2,-2],[2,4,2],[1],cg139,-1,7,0,0,[⟨4,cg1,[-12,-12,-40]⟩,⟨7,cg138,[-7,86,204,224,80]⟩]⟩),
([0,5,4,6,2,1,7,3],⟨[-1,-2,-2],[2,4,2],[1],cg139,-1,19,0,0,[⟨4,cg1,[-8,-272,-208]⟩,⟨7,cg137,[-19,200,520,584,208]⟩]⟩),
([0,5,4,7,1,2,3,6],⟨[1,0,-2],[-2,0,2],[1],cg138,-1,103,0,0,[⟨5,cg1,[-24,92,40]⟩,⟨7,cg139,[-79,-78,184,80]⟩]⟩),
([0,5,4,7,1,2,6,3],⟨[1,0,-2],[-2,0,2],[1],cg138,-1,217,0,0,[⟨5,cg1,[-68,284,-184]⟩,⟨7,cg137,[149,-202,-200,368]⟩]⟩),
([0,5,4,7,2,1,3,6],⟨[1,0,-2],[-2,0,2],[1],cg138,-1,19,0,0,[⟨4,cg1,[8,-28,8]⟩,⟨7,cg139,[-19,-10,56,-16]⟩]⟩),
([0,5,4,7,2,1,6,3],⟨[1,0,-2],[-2,0,2],[1],cg138,-1,57,0,0,[⟨4,cg1,[84,52,-88]⟩,⟨7,cg137,[57,162,-72,-176]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_120_ok : pair44_120.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_144 : List Entry := [
([1,0,2,3,4,5,6,7],⟨[0,-1],[1,2],[1],cg110,2,4,0,2,[⟨7,cg140,[0,0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([1,0,2,3,4,5,7,6],⟨[0,-1],[1,2],[1],cg110,2,16,0,1,[⟨6,cg140,[0,16,18,-33,-7,6]⟩,⟨7,cg227,[0,24,54,-9,-51,-18]⟩]⟩),
([1,0,2,3,5,4,6,7],⟨[0,-1],[1,2],[1],cg110,2,4,0,2,[⟨7,cg140,[0,0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([1,0,2,3,5,4,7,6],⟨[0,-1],[1,2],[1],cg110,2,2,0,2,[⟨4,cg7,[0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([1,0,2,6,4,5,3,7],⟨[-1,-1,-1],[0,1,2],[1],cg227,-2,1,0,3,[⟨5,cg7,[-4,-28,-65,-30,98,136,15,-70,-44,-8]⟩]⟩),
([1,0,2,6,4,5,7,3],⟨[-1,-1,-1],[0,1,2],[1],cg227,-2,2,0,1,[⟨7,cg110,[1,1,-2]⟩]⟩),
([1,0,2,6,5,4,3,7],⟨[-1,-1,-1],[0,1,2],[1],cg227,-2,6,0,1,[⟨6,cg110,[0,-2,-5,0,5,2]⟩,⟨7,cg140,[0,-4,-8,-1,1,8,4]⟩]⟩),
([1,0,2,6,5,4,7,3],⟨[-1,-1,-1],[0,1,2],[1],cg227,-2,2,0,1,[⟨7,cg110,[1,1,-2]⟩]⟩),
([1,0,2,7,4,5,3,6],⟨[1],[0,1],[1],cg140,2,2,0,1,[⟨6,cg110,[0,-2,1,1]⟩]⟩),
([1,0,2,7,4,5,6,3],⟨[1],[0,1],[],cg140,2,1,0,0,[]⟩),
([1,0,2,7,5,4,3,6],⟨[1],[0,1],[1],cg140,2,2,0,1,[⟨6,cg110,[0,-2,1,1]⟩]⟩),
([1,0,2,7,5,4,6,3],⟨[1],[0,1],[1],cg140,2,1,0,3,[⟨4,cg7,[0,0,0,-8,-44,-62,43,142,43,-62,-44,-8]⟩]⟩),
([1,0,4,3,2,5,6,7],⟨[1,-2,-1],[0,4,2],[1],cg34,1,64,0,1,[⟨6,cg62,[0,1158,3113,529,-2919,-1679,-202]⟩,⟨7,cg63,[0,128,3928,7028,-3308,-6160,-1616]⟩]⟩),
([1,0,4,3,2,5,7,6],⟨[1,-2,-1],[0,4,2],[1],cg34,1,40,0,1,[⟨4,cg201,[0,118,157,-229,-121,53,22]⟩,⟨7,cg62,[0,198,-123,-1465,-507,1029,736,132]⟩]⟩),
([1,0,4,3,5,2,6,7],⟨[1,-2,-1],[0,4,2],[1],cg34,1,64,0,1,[⟨6,cg62,[0,1158,3113,529,-2919,-1679,-202]⟩,⟨7,cg63,[0,128,3928,7028,-3308,-6160,-1616]⟩]⟩),
([1,0,4,3,5,2,7,6],⟨[1,-2,-1],[0,4,2],[1],cg34,1,80,0,1,[⟨6,cg63,[0,-1022,-1373,1971,1079,-457,-198]⟩,⟨7,cg62,[0,160,-4648,-15036,-6400,12520,11028,2376]⟩]⟩),
([1,0,4,6,2,5,3,7],⟨[-1,0,-1],[0,0,2],[1],cg62,-1,80,0,1,[⟨6,cg34,[0,14,-131,-279,169,197,30]⟩,⟨7,cg63,[0,-160,-136,156,-356,256,240]⟩]⟩),
([1,0,4,6,2,5,7,3],⟨[-1,0,-1],[0,0,2],[1],cg62,-1,1144,0,1,[⟨4,cg201,[0,-1718,-3241,1079,1961,1417,502]⟩,⟨7,cg34,[0,-570,-183,-679,-1239,7659,-1976,-3012]⟩]⟩),
([1,0,4,6,5,2,3,7],⟨[-1,0,-1],[0,0,2],[1],cg62,-1,80,0,1,[⟨6,cg34,[0,14,-131,-279,169,197,30]⟩,⟨7,cg63,[0,-160,-136,156,-356,256,240]⟩]⟩),
([1,0,4,6,5,2,7,3],⟨[-1,0,-1],[0,0,2],[1],cg62,-1,16,0,1,[⟨6,cg63,[0,2402,4523,-1513,-2717,-1985,-710]⟩,⟨7,cg34,[0,-32,-144,-416,8216,13356,-12460,-8520]⟩]⟩),
([1,0,4,7,2,5,3,6],⟨[1,2,-1],[0,0,2],[1],cg63,1,1144,0,1,[⟨4,cg201,[0,934,1105,-1839,-481,287,-6]⟩,⟨7,cg62,[0,3222,5985,-6991,-10695,4803,3760,-84]⟩]⟩),
([1,0,4,7,2,5,6,3],⟨[1,2,-1],[0,0,2],[1],cg63,1,1,0,2,[⟨7,cg34,[0,0,-4,-20,-33,-20,-4]⟩]⟩),
([1,0,4,7,5,2,3,6],⟨[1,2,-1],[0,0,2],[1],cg63,1,16,0,1,[⟨6,cg34,[0,6,1,-19,9,5,-2]⟩,⟨7,cg62,[0,32,40,-84,-48,56,12,-8]⟩]⟩),
([1,0,4,7,5,2,6,3],⟨[1,2,-1],[0,0,2],[1],cg63,1,1,0,2,[⟨7,cg34,[0,0,-4,-20,-33,-20,-4]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_144_ok : pair44_144.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_168 : List Entry := [
([1,0,5,3,2,4,6,7],⟨[-1,-2,1],[2,4],[1],cg111,1,448,0,1,[⟨6,cg64,[0,1126,2873,257,-2647,-1439,-170]⟩,⟨7,cg112,[0,896,8584,16316,-1556,-17440,-6800]⟩]⟩),
([1,0,5,3,2,4,7,6],⟨[-1,-2,1],[2,4],[1],cg111,1,112,0,1,[⟨6,cg112,[0,-138,209,881,-411,-491,-50]⟩,⟨7,cg64,[0,-224,648,3276,1144,-2880,-1764,-200]⟩]⟩),
([1,0,5,3,4,2,6,7],⟨[-1,-2,1],[2,4],[1],cg111,1,64,0,1,[⟨5,cg6,[0,128,-9960,-32140,-9980,35232,16720]⟩,⟨6,cg64,[0,-814,-2221,5991,11719,-8405,-6270]⟩]⟩),
([1,0,5,3,4,2,7,6],⟨[-1,-2,1],[2,4],[1],cg111,1,616,0,1,[⟨5,cg6,[0,1534,-407,-6697,2027,3209,334]⟩,⟨7,cg64,[0,302,3253,-1263,-12017,4715,5010]⟩]⟩),
([1,0,5,6,2,4,3,7],⟨[-1,-4,-1],[2,4],[1],cg64,-1,336,0,1,[⟨6,cg111,[0,4686,8717,-5039,-8031,-875,542]⟩,⟨7,cg112,[0,672,13704,39716,12804,-45216,-21680]⟩]⟩),
([1,0,5,6,2,4,7,3],⟨[-1,-4,-1],[2,4],[1],cg64,-1,1296,0,1,[⟨6,cg112,[0,-1822,-10149,-7393,14443,5919,-998]⟩,⟨7,cg111,[0,2592,-38224,-80752,44024,68644,7708,-3992]⟩]⟩),
([1,0,5,6,4,2,3,7],⟨[-1,-4,-1],[2,4],[1],cg64,-1,1848,0,1,[⟨5,cg6,[0,12590,23409,-13553,-21557,-2343,1454]⟩,⟨7,cg112,[0,-8894,-25949,16239,60521,-20107,-21810]⟩]⟩),
([1,0,5,6,4,2,7,3],⟨[-1,-4,-1],[2,4],[1],cg64,-1,216,0,1,[⟨5,cg6,[0,586,4407,3943,-6583,-2823,470]⟩,⟨7,cg111,[0,-154,-7091,-3009,21019,-3715,-7050]⟩]⟩),
([1,0,5,7,2,4,3,6],⟨[-1,2,1],[2],[1],cg112,1,24,0,1,[⟨5,cg197,[0,78,169,-29,-141,-67,-10]⟩,⟨7,cg64,[0,30,73,-37,-143,-7,64,20]⟩]⟩),
([1,0,5,7,2,4,6,3],⟨[-1,2,1],[2],[1],cg112,1,1,0,2,[⟨7,cg111,[0,0,-4,-20,-33,-20,-4]⟩]⟩),
([1,0,5,7,4,2,3,6],⟨[-1,2,1],[2],[1],cg112,1,24,0,1,[⟨5,cg6,[0,110,237,-43,-197,-93,-14]⟩,⟨7,cg64,[0,62,49,-173,-17,65,14]⟩]⟩),
([1,0,5,7,4,2,6,3],⟨[-1,2,1],[2],[1],cg112,1,1,0,2,[⟨7,cg111,[0,0,-4,-20,-33,-20,-4]⟩]⟩),
([1,2,0,3,4,5,6,7],⟨[-3,-4],[2,4],[1],cg65,-1,8,0,0,[⟨5,cg0,[-15,-4]⟩,⟨7,cg141,[26,37,8]⟩]⟩),
([1,2,0,3,4,5,7,6],⟨[-3,-4],[2,4],[1],cg65,-1,56,0,0,[⟨5,cg0,[-37,8]⟩,⟨7,cg66,[-46,-27,8]⟩]⟩),
([1,2,0,3,5,4,6,7],⟨[-3,-4],[2,4],[1],cg65,-1,1,0,0,[⟨4,cg0,[-1,4]⟩,⟨7,cg141,[-2,5,8]⟩]⟩),
([1,2,0,3,5,4,7,6],⟨[-3,-4],[2,4],[1],cg65,-1,3,0,0,[⟨4,cg0,[5,-8]⟩,⟨7,cg66,[-6,5,8]⟩]⟩),
([1,2,0,6,4,5,3,7],⟨[2,-1,-4],[0,2,4],[1],cg66,-1,2880,0,0,[⟨6,cg65,[842,467,28]⟩,⟨7,cg141,[-2404,5436,5296,336]⟩]⟩),
([1,2,0,6,4,5,7,3],⟨[2,-1,-4],[0,2,4],[1],cg66,-1,144,0,0,[⟨5,cg0,[523,568]⟩,⟨7,cg65,[-24,52,-778,-187,568]⟩]⟩),
([1,2,0,6,5,4,3,7],⟨[2,-1,-4],[0,2,4],[1],cg66,-1,2880,0,0,[⟨6,cg65,[842,467,28]⟩,⟨7,cg141,[-2404,5436,5296,336]⟩]⟩),
([1,2,0,6,5,4,7,3],⟨[2,-1,-4],[0,2,4],[1],cg66,-1,5184,0,0,[⟨4,cg0,[-3459,-248]⟩,⟨7,cg65,[1442,-653,-4378,3149,248]⟩]⟩),
([1,2,0,7,4,5,3,6],⟨[-2,-3],[0,2],[1],cg141,-1,960,0,0,[⟨6,cg65,[-558,979,644]⟩,⟨7,cg66,[876,5056,3220]⟩]⟩),
([1,2,0,7,4,5,6,3],⟨[-2,-3],[0,2],[1],cg141,-1,20,0,2,[⟨6,cg66,[-2,-7,-1,15,7,-8,-4]⟩]⟩),
([1,2,0,7,5,4,3,6],⟨[-2,-3],[0,2],[1],cg141,-1,960,0,0,[⟨6,cg65,[-558,979,644]⟩,⟨7,cg66,[876,5056,3220]⟩]⟩),
([1,2,0,7,5,4,6,3],⟨[-2,-3],[0,2],[1],cg141,-1,20,0,2,[⟨6,cg66,[-2,-7,-1,15,7,-8,-4]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_168_ok : pair44_168.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_192 : List Entry := [
([1,2,4,3,0,5,6,7],⟨[3,-1],[-2,2],[1],cg67,1,320,0,0,[⟨6,cg14,[74,61,7]⟩,⟨7,cg175,[12,56]⟩]⟩),
([1,2,4,3,0,5,7,6],⟨[3,-1],[-2,2],[1],cg67,1,256,0,0,[⟨4,cg202,[38,9]⟩,⟨7,cg14,[33,103,18]⟩]⟩),
([1,2,4,3,5,0,6,7],⟨[3,-1],[-2,2],[1],cg67,1,64,0,0,[⟨4,cg142,[-4,-8]⟩,⟨6,cg14,[13,11,2]⟩]⟩),
([1,2,4,3,5,0,7,6],⟨[3,-1],[-2,2],[1],cg67,1,16,0,0,[⟨4,cg142,[6,1]⟩,⟨7,cg14,[17,15,2]⟩]⟩),
([1,2,4,6,0,5,3,7],⟨[2,-1],[0,2],[1],cg14,1,320,0,0,[⟨4,cg202,[44,24]⟩,⟨6,cg67,[-18,-11,-6]⟩]⟩),
([1,2,4,6,0,5,7,3],⟨[2,-1],[0,2],[1],cg14,1,20,0,2,[⟨6,cg175,[2,9,8,-14,-22,1,12,4]⟩]⟩),
([1,2,4,6,5,0,3,7],⟨[2,-1],[0,2],[1],cg14,1,1280,0,0,[⟨4,cg142,[124,56]⟩,⟨6,cg67,[-98,-31,-14]⟩]⟩),
([1,2,4,6,5,0,7,3],⟨[2,-1],[0,2],[1],cg14,1,20,0,2,[⟨6,cg175,[2,9,8,-14,-22,1,12,4]⟩]⟩),
([1,2,4,7,0,5,3,6],⟨[2,5,-1],[0,-2,2],[1],cg175,1,2880,0,0,[⟨6,cg67,[-14,7,2]⟩,⟨7,cg14,[-692,112,92,8]⟩]⟩),
([1,2,4,7,0,5,6,3],⟨[2,5,-1],[0,-2,2],[1],cg175,1,1728,0,0,[⟨6,cg14,[81,-13,14]⟩,⟨7,cg67,[-288,240,340,56]⟩]⟩),
([1,2,4,7,5,0,3,6],⟨[2,5,-1],[0,-2,2],[1],cg175,1,2880,0,0,[⟨6,cg67,[-14,7,2]⟩,⟨7,cg14,[-692,112,92,8]⟩]⟩),
([1,2,4,7,5,0,6,3],⟨[2,5,-1],[0,-2,2],[1],cg175,1,1728,0,0,[⟨6,cg14,[81,-13,14]⟩,⟨7,cg67,[-288,240,340,56]⟩]⟩),
([1,2,5,3,0,4,6,7],⟨[1,1,-4],[-2,-2,4],[1],cg143,-1,13120,0,0,[⟨6,cg15,[-11683,-3027,7836]⟩,⟨7,cg144,[13120,61476,-18528,-94032]⟩]⟩),
([1,2,5,3,0,4,7,6],⟨[1,1,-4],[-2,-2,4],[1],cg143,-1,256,0,0,[⟨4,cg2,[707,1992]⟩,⟨7,cg15,[-256,-768,-817,2779,-1992]⟩]⟩),
([1,2,5,3,4,0,6,7],⟨[1,1,-4],[-2,-2,4],[1],cg143,-1,13120,0,0,[⟨6,cg15,[-11683,-3027,7836]⟩,⟨7,cg144,[13120,61476,-18528,-94032]⟩]⟩),
([1,2,5,3,4,0,7,6],⟨[1,1,-4],[-2,-2,4],[1],cg143,-1,1840,0,0,[⟨5,cg2,[1763,-1336]⟩,⟨7,cg15,[-77,1959,-4463,4101,-1336]⟩]⟩),
([1,2,5,6,0,4,3,7],⟨[-1,-4],[2,4],[1],cg15,-1,91,0,0,[⟨4,cg2,[139,60]⟩,⟨7,cg144,[-91,-293,-120]⟩]⟩),
([1,2,5,6,0,4,7,3],⟨[-1,-4],[2,4],[1],cg15,-1,7,0,0,[⟨4,cg2,[3,-8]⟩,⟨7,cg143,[-7,11,8]⟩]⟩),
([1,2,5,6,4,0,3,7],⟨[-1,-4],[2,4],[1],cg15,-1,12,0,0,[⟨5,cg2,[41,20]⟩,⟨7,cg144,[29,87,40]⟩]⟩),
([1,2,5,6,4,0,7,3],⟨[-1,-4],[2,4],[1],cg15,-1,4,0,0,[⟨5,cg2,[11,56]⟩,⟨7,cg143,[7,109,56]⟩]⟩),
([1,2,5,7,0,4,3,6],⟨[1,-3],[-2,2],[1],cg144,-1,1024,0,0,[⟨4,cg2,[1079,692]⟩,⟨7,cg15,[-1024,1464,-181,-865]⟩]⟩),
([1,2,5,7,0,4,6,3],⟨[1,-3],[-2,2],[1],cg144,-1,448,0,0,[⟨6,cg15,[41,57,-12]⟩,⟨7,cg143,[448,240,-60]⟩]⟩),
([1,2,5,7,4,0,3,6],⟨[1,-3],[-2,2],[1],cg144,-1,1456,0,0,[⟨4,cg176,[1217,492]⟩,⟨7,cg15,[-1456,-456,1005,369]⟩]⟩),
([1,2,5,7,4,0,6,3],⟨[1,-3],[-2,2],[1],cg144,-1,448,0,0,[⟨6,cg15,[41,57,-12]⟩,⟨7,cg143,[448,240,-60]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_192_ok : pair44_192.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_216 : List Entry := [
([1,4,0,3,2,5,6,7],⟨[-1,-4,-2],[0,4,2],[1],cg68,-1,5,0,0,[⟨6,cg69,[-8,-12,-4]⟩,⟨7,cg145,[5,42,44,12]⟩]⟩),
([1,4,0,3,2,5,7,6],⟨[-1,-4,-2],[0,4,2],[1],cg68,-1,3,0,0,[⟨4,cg132,[2,4]⟩,⟨7,cg69,[-5,-24,-50,-36,-8]⟩]⟩),
([1,4,0,3,5,2,6,7],⟨[-1,-4,-2],[0,4,2],[1],cg68,-1,5,0,0,[⟨6,cg69,[-8,-12,-4]⟩,⟨7,cg145,[5,42,44,12]⟩]⟩),
([1,4,0,3,5,2,7,6],⟨[-1,-4,-2],[0,4,2],[1],cg68,-1,7,0,0,[⟨5,cg132,[-2,-4]⟩,⟨7,cg69,[-7,-24,-50,-36,-8]⟩]⟩),
([1,4,0,6,2,5,3,7],⟨[1,0,-2],[0,0,2],[1],cg69,-1,1,0,0,[⟨6,cg68,[-40,-28,-124]⟩,⟨7,cg145,[-1,162,-208,-372]⟩]⟩),
([1,4,0,6,2,5,7,3],⟨[1,0,-2],[0,0,2],[1],cg69,-1,1,0,2,[⟨7,cg68,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([1,4,0,6,5,2,3,7],⟨[1,0,-2],[0,0,2],[1],cg69,-1,1,0,0,[⟨6,cg68,[-40,-28,-124]⟩,⟨7,cg145,[-1,162,-208,-372]⟩]⟩),
([1,4,0,6,5,2,7,3],⟨[1,0,-2],[0,0,2],[1],cg69,-1,1,0,2,[⟨7,cg68,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([1,4,0,7,2,5,3,6],⟨[-1,-2,-2],[0,0,2],[1],cg145,-1,5,0,0,[⟨4,cg132,[-28,28,40]⟩,⟨7,cg69,[23,38,-52,-232,-160]⟩]⟩),
([1,4,0,7,2,5,6,3],⟨[-1,-2,-2],[0,0,2],[1],cg145,-1,143,0,0,[⟨4,cg132,[-664,-1100,-648]⟩,⟨7,cg68,[-521,-630,908,3752,2592]⟩]⟩),
([1,4,0,7,5,2,3,6],⟨[-1,-2,-2],[0,0,2],[1],cg145,-1,185,0,0,[⟨5,cg132,[1316,-1212,-1816]⟩,⟨7,cg69,[-185,-2262,-5636,-10296,-7264]⟩]⟩),
([1,4,0,7,5,2,6,3],⟨[-1,-2,-2],[0,0,2],[1],cg145,-1,79,0,0,[⟨5,cg132,[736,1212,696]⟩,⟨7,cg68,[79,998,2428,4152,2784]⟩]⟩),
([1,4,2,3,0,5,6,7],⟨[0,-1],[-1,1],[1],cg113,-2,2,0,0,[⟨4,cg133,[1]⟩,⟨5,cg35,[1]⟩]⟩),
([1,4,2,3,0,5,7,6],⟨[0,-1],[-1,1],[1],cg113,-2,4,0,0,[⟨7,cg146,[1]⟩]⟩),
([1,4,2,3,5,0,6,7],⟨[0,-1],[-1,1],[1],cg113,-2,2,0,1,[⟨4,cg35,[-2,-3,3,2]⟩]⟩),
([1,4,2,3,5,0,7,6],⟨[0,-1],[-1,1],[1],cg113,-2,4,0,0,[⟨7,cg146,[1]⟩]⟩),
([1,4,2,6,0,5,3,7],⟨[-1,-1],[0,1],[1],cg146,-2,2,0,1,[⟨6,cg113,[0,-2,-5,-2]⟩]⟩),
([1,4,2,6,0,5,7,3],⟨[-1,-1],[0,1],[],cg146,-2,1,0,0,[]⟩),
([1,4,2,6,5,0,3,7],⟨[-1,-1],[0,1],[1],cg146,-2,1,0,1,[⟨4,cg35,[0,-2,-1,2,1]⟩]⟩),
([1,4,2,6,5,0,7,3],⟨[-1,-1],[0,1],[1],cg146,-2,1,0,1,[⟨4,cg35,[0,-2,-1,2,1]⟩]⟩),
([1,4,2,7,0,5,3,6],⟨[-1,-1,-1],[0,-1,1],[1],cg251,-2,48,0,0,[⟨6,cg113,[41,11]⟩,⟨7,cg146,[-17,-25,13,33]⟩]⟩),
([1,4,2,7,0,5,6,3],⟨[-1,-1,-1],[0,-1,1],[1],cg251,-2,2,0,1,[⟨7,cg113,[-1,-2,1,2]⟩]⟩),
([1,4,2,7,5,0,3,6],⟨[-1,-1,-1],[0,-1,1],[1],cg251,-2,48,0,0,[⟨6,cg113,[41,11]⟩,⟨7,cg146,[-17,-25,13,33]⟩]⟩),
([1,4,2,7,5,0,6,3],⟨[-1,-1,-1],[0,-1,1],[1],cg251,-2,2,0,1,[⟨7,cg113,[-1,-2,1,2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_216_ok : pair44_216.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_240 : List Entry := [
([1,4,5,3,0,2,6,7],⟨[1,0,-2],[-2,0,2],[1],cg70,-1,7,0,0,[⟨6,cg71,[-8,-20,20]⟩,⟨7,cg147,[7,54,-20,-60]⟩]⟩),
([1,4,5,3,0,2,7,6],⟨[1,0,-2],[-2,0,2],[1],cg70,-1,3,0,0,[⟨5,cg36,[-2,-4]⟩,⟨7,cg71,[-1,4,6,-4,-8]⟩]⟩),
([1,4,5,3,2,0,6,7],⟨[1,0,-2],[-2,0,2],[1],cg70,-1,7,0,0,[⟨6,cg71,[-8,-20,20]⟩,⟨7,cg147,[7,54,-20,-60]⟩]⟩),
([1,4,5,3,2,0,7,6],⟨[1,0,-2],[-2,0,2],[1],cg70,-1,1,0,0,[⟨4,cg36,[-2,-4]⟩,⟨7,cg71,[-1,-4,-6,4,8]⟩]⟩),
([1,4,5,6,0,2,3,7],⟨[-1,-4,-2],[2,4,2],[1],cg71,-1,9,0,0,[⟨6,cg70,[-56,-76,-28]⟩,⟨7,cg147,[-9,-134,-200,-84]⟩]⟩),
([1,4,5,6,0,2,7,3],⟨[-1,-4,-2],[2,4,2],[1],cg71,-1,1,0,2,[⟨7,cg70,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([1,4,5,6,2,0,3,7],⟨[-1,-4,-2],[2,4,2],[1],cg71,-1,9,0,0,[⟨6,cg70,[-56,-76,-28]⟩,⟨7,cg147,[-9,-134,-200,-84]⟩]⟩),
([1,4,5,6,2,0,7,3],⟨[-1,-4,-2],[2,4,2],[1],cg71,-1,1,0,2,[⟨7,cg70,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([1,4,5,7,0,2,3,6],⟨[1,-2,-2],[-2,0,2],[1],cg147,-1,231,0,0,[⟨5,cg36,[-108,-2164,-920]⟩,⟨7,cg71,[-123,1210,1188,-4056,-3680]⟩]⟩),
([1,4,5,7,0,2,6,3],⟨[1,-2,-2],[-2,0,2],[1],cg147,-1,27,0,0,[⟨5,cg36,[40,-100,104]⟩,⟨7,cg70,[67,-46,-228,328,416]⟩]⟩),
([1,4,5,7,2,0,3,6],⟨[1,-2,-2],[-2,0,2],[1],cg147,-1,159,0,0,[⟨4,cg36,[404,-3708,-1688]⟩,⟨7,cg71,[-159,-4186,-6652,6392,6752]⟩]⟩),
([1,4,5,7,2,0,6,3],⟨[1,-2,-2],[-2,0,2],[1],cg147,-1,621,0,0,[⟨4,cg36,[224,-884,1144]⟩,⟨7,cg70,[621,3034,4148,-4472,-4576]⟩]⟩),
([1,5,0,3,2,4,6,7],⟨[-2,-4,-1],[2,4],[1],cg72,-1,2960,0,1,[⟨6,cg73,[-19768,-57740,-17654,57285,40568,455,-3146]⟩,⟨7,cg148,[-38056,-253116,-520780,-219460,432996,472576,125840]⟩]⟩),
([1,5,0,3,2,4,7,6],⟨[-2,-4,-1],[2,4],[1],cg72,-1,208,0,1,[⟨6,cg148,[-1344,-4880,-3578,3915,5144,965,-222]⟩,⟨7,cg73,[-2584,-11156,-13380,3248,16544,8796,-580,-888]⟩]⟩),
([1,5,0,3,4,2,6,7],⟨[-2,-4,-1],[2,4],[1],cg72,-1,224,0,1,[⟨5,cg4,[-20040,-124108,-238540,-83700,205060,207808,53520]⟩,⟨6,cg73,[-56,20208,73616,57005,-50814,-77213,-22746]⟩]⟩),
([1,5,0,3,4,2,7,6],⟨[-2,-4,-1],[2,4],[1],cg72,-1,1736,0,1,[⟨5,cg4,[14780,46734,22926,-40785,-39240,-5949,1534]⟩,⟨7,cg73,[868,29126,93468,63025,-68258,-92151,-26078]⟩]⟩),
([1,5,0,6,2,4,3,7],⟨[-2,-2,1],[2,4],[1],cg73,1,1440,0,1,[⟨6,cg72,[60656,193520,110486,-137175,-165356,-56345,-5786]⟩,⟨7,cg148,[121672,660172,1121420,274420,-1011652,-934592,-231440]⟩]⟩),
([1,5,0,6,2,4,7,3],⟨[-2,-2,1],[2,4],[1],cg73,1,432,0,1,[⟨6,cg148,[4712,18964,18726,-9865,-22672,-9099,-766]⟩,⟨7,cg72,[28488,118388,140528,-11636,-138748,-103688,-30268,-3064]⟩]⟩),
([1,5,0,6,4,2,3,7],⟨[-2,-2,1],[2,4],[1],cg73,1,288,0,1,[⟨5,cg4,[13368,72052,122420,31180,-109948,-103232,-25840]⟩,⟨6,cg72,[6648,17708,-8262,-44075,-9368,26367,10982]⟩]⟩),
([1,5,0,6,4,2,7,3],⟨[-2,-2,1],[2,4],[1],cg73,1,1368,0,1,[⟨5,cg4,[-12124,-47018,-43536,25895,53894,21123,1766]⟩,⟨7,cg72,[24932,57322,-42542,-137385,-12412,80063,30022]⟩]⟩),
([1,5,0,7,2,4,3,6],⟨[-2,-2,-1],[2],[1],cg148,-1,80,0,1,[⟨5,cg200,[-36,-61,58,61,-22]⟩,⟨7,cg73,[-16,-103,-148,59,164,44]⟩]⟩),
([1,5,0,7,2,4,6,3],⟨[-2,-2,-1],[2],[1],cg148,-1,8,0,1,[⟨5,cg200,[-36,-142,-140,65,166,77,10]⟩,⟨7,cg72,[68,354,574,135,-478,-469,-164,-20]⟩]⟩),
([1,5,0,7,4,2,3,6],⟨[-2,-2,-1],[2],[1],cg148,-1,160,0,1,[⟨5,cg4,[192,504,34,-545,-252,41,26]⟩,⟨7,cg73,[232,660,226,-515,-432,-145,-26]⟩]⟩),
([1,5,0,7,4,2,6,3],⟨[-2,-2,-1],[2],[1],cg148,-1,88,0,1,[⟨5,cg4,[100,386,366,-185,-440,-201,-26]⟩,⟨7,cg72,[-244,-694,-236,545,454,149,26]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_240_ok : pair44_240.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_264 : List Entry := [
([1,5,2,3,0,4,6,7],⟨[1,1,-1],[-1,-1,2],[1],cg252,2,2,0,1,[⟨6,cg16,[2,3,-5,-5,3,2]⟩,⟨7,cg74,[0,6,11,-10,-15,4,4]⟩]⟩),
([1,5,2,3,0,4,7,6],⟨[1,1,-1],[-1,-1,2],[1],cg252,2,6,0,1,[⟨4,cg10,[48,100,-50,-120,2,20]⟩,⟨7,cg16,[6,27,2,-65,14,58,-22,-20]⟩]⟩),
([1,5,2,3,4,0,6,7],⟨[1,1,-1],[-1,-1,2],[1],cg252,2,2,0,1,[⟨6,cg16,[2,3,-5,-5,3,2]⟩,⟨7,cg74,[0,6,11,-10,-15,4,4]⟩]⟩),
([1,5,2,3,4,0,7,6],⟨[1,1,-1],[-1,-1,2],[1],cg252,2,16,0,1,[⟨6,cg74,[-34,-71,35,85,-1,-14]⟩,⟨7,cg16,[-18,5,143,48,-212,-95,87,42]⟩]⟩),
([1,5,2,6,0,4,3,7],⟨[-1,-1],[1,2],[1],cg16,-2,4,0,1,[⟨7,cg74,[2,3,-3,-2]⟩]⟩),
([1,5,2,6,0,4,7,3],⟨[-1,-1],[1,2],[1],cg16,-2,2,0,2,[⟨4,cg10,[0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([1,5,2,6,4,0,3,7],⟨[-1,-1],[1,2],[1],cg16,-2,4,0,1,[⟨7,cg74,[2,3,-3,-2]⟩]⟩),
([1,5,2,6,4,0,7,3],⟨[-1,-1],[1,2],[1],cg16,-2,6,0,2,[⟨6,cg74,[0,4,12,-3,-26,-3,12,4]⟩]⟩),
([1,5,2,7,0,4,3,6],⟨[1],[-1,1],[1],cg74,2,4,0,1,[⟨7,cg16,[2,5,0,-5,-2]⟩]⟩),
([1,5,2,7,0,4,6,3],⟨[1],[-1,1],[1],cg74,2,6,0,1,[⟨6,cg16,[2,5,0,-5,-2]⟩]⟩),
([1,5,2,7,4,0,3,6],⟨[1],[-1,1],[1],cg74,2,4,0,1,[⟨7,cg16,[2,5,0,-5,-2]⟩]⟩),
([1,5,2,7,4,0,6,3],⟨[1],[-1,1],[1],cg74,2,6,0,1,[⟨6,cg16,[2,5,0,-5,-2]⟩]⟩),
([1,5,4,3,0,2,6,7],⟨[2,0,-1],[-2,0,2],[1],cg37,1,208,0,1,[⟨6,cg38,[-1080,-1436,3406,3315,-2080,-1879,-246]⟩,⟨7,cg75,[-2264,-6372,188,10580,4044,-4208,-1968]⟩]⟩),
([1,5,4,3,0,2,7,6],⟨[2,0,-1],[-2,0,2],[1],cg37,1,2960,0,1,[⟨6,cg75,[-4656,-10552,3646,13955,1936,-3403,-926]⟩,⟨7,cg38,[-7832,-4916,42124,22128,-56608,-28324,22316,11112]⟩]⟩),
([1,5,4,3,2,0,6,7],⟨[2,0,-1],[-2,0,2],[1],cg37,1,208,0,1,[⟨6,cg38,[-1080,-1436,3406,3315,-2080,-1879,-246]⟩,⟨7,cg75,[-2264,-6372,188,10580,4044,-4208,-1968]⟩]⟩),
([1,5,4,3,2,0,7,6],⟨[2,0,-1],[-2,0,2],[1],cg37,1,152,0,1,[⟨4,cg149,[2436,5506,-1950,-7315,-976,1809,490]⟩,⟨7,cg38,[76,4986,10936,-5765,-19416,-2161,8404,2940]⟩]⟩),
([1,5,4,6,0,2,3,7],⟨[-2,-2,-1],[2,4,2],[1],cg38,-1,352,0,1,[⟨6,cg37,[-1136,-3696,-2262,2535,3276,1161,122]⟩,⟨7,cg75,[-2184,-7916,-7116,3020,8324,4896,976]⟩]⟩),
([1,5,4,6,0,2,7,3],⟨[-2,-2,-1],[2,4,2],[1],cg38,-1,176,0,1,[⟨6,cg75,[216,588,190,-365,-336,-223,-70]⟩,⟨7,cg37,[1384,6468,10336,4420,-6804,-10048,-4916,-840]⟩]⟩),
([1,5,4,6,2,0,3,7],⟨[-2,-2,-1],[2,4,2],[1],cg38,-1,352,0,1,[⟨6,cg37,[-1136,-3696,-2262,2535,3276,1161,122]⟩,⟨7,cg75,[-2184,-7916,-7116,3020,8324,4896,976]⟩]⟩),
([1,5,4,6,2,0,7,3],⟨[-2,-2,-1],[2,4,2],[1],cg38,-1,56,0,1,[⟨4,cg149,[-92,-250,-80,155,142,95,30]⟩,⟨7,cg37,[212,1002,1630,775,-942,-1597,-900,-180]⟩]⟩),
([1,5,4,7,0,2,3,6],⟨[2,2,-1],[-2,0,2],[1],cg75,1,1440,0,1,[⟨6,cg37,[2048,5496,626,-5905,-2988,409,314]⟩,⟨7,cg38,[-3736,-9428,5052,21264,816,-13092,-2132,1256]⟩]⟩),
([1,5,4,7,0,2,6,3],⟨[2,2,-1],[-2,0,2],[1],cg75,1,432,0,1,[⟨6,cg38,[-1360,-2192,2634,2435,-1660,-243,386]⟩,⟨7,cg37,[8376,28652,17936,-25844,-31516,-4352,5204,1544]⟩]⟩),
([1,5,4,7,2,0,3,6],⟨[2,2,-1],[-2,0,2],[1],cg75,1,3168,0,1,[⟨4,cg149,[29504,79368,9470,-85135,-43524,5767,4550]⟩,⟨7,cg38,[30296,154316,206702,-113785,-385986,-104231,148988,63700]⟩]⟩),
([1,5,4,7,2,0,6,3],⟨[2,2,-1],[-2,0,2],[1],cg75,1,648,0,1,[⟨4,cg149,[-772,-1250,1482,1385,-928,-135,218]⟩,⟨7,cg37,[-1220,-7094,-10256,5737,18960,4409,-7484,-3052]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_264_ok : pair44_264.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_288 : List Entry := [
([2,0,1,3,4,5,6,7],⟨[-3,-2],[4,4],[1],cg76,-1,68,0,0,[⟨6,cg77,[-45,-16]⟩,⟨7,cg39,[-332,-656,-256]⟩]⟩),
([2,0,1,3,4,5,7,6],⟨[-3,-2],[4,4],[1],cg76,-1,20,0,0,[⟨6,cg39,[19,22,8]⟩,⟨7,cg77,[128,156,48]⟩]⟩),
([2,0,1,3,5,4,6,7],⟨[-3,-2],[4,4],[1],cg76,-1,1,0,0,[⟨4,cg10,[89,32]⟩,⟨7,cg39,[-156,-228,-128]⟩]⟩),
([2,0,1,3,5,4,7,6],⟨[-3,-2],[4,4],[1],cg76,-1,133,0,0,[⟨4,cg10,[-1847,-3108,-1128]⟩,⟨6,cg39,[-457,-660,-376]⟩]⟩),
([2,0,1,6,4,5,3,7],⟨[4,1,-2],[-4,0,4],[1],cg77,1,960,0,0,[⟨6,cg76,[-60,2111,458]⟩,⟨7,cg39,[-3772,-11172,-1032,7328]⟩]⟩),
([2,0,1,6,4,5,7,3],⟨[4,1,-2],[-4,0,4],[1],cg77,1,2880,0,0,[⟨6,cg39,[7049,10044,-5548]⟩,⟨7,cg76,[-720,-82608,-61812,56244,33288]⟩]⟩),
([2,0,1,6,5,4,3,7],⟨[4,1,-2],[-4,0,4],[1],cg77,1,960,0,0,[⟨6,cg76,[-60,2111,458]⟩,⟨7,cg39,[-3772,-11172,-1032,7328]⟩]⟩),
([2,0,1,6,5,4,7,3],⟨[4,1,-2],[-4,0,4],[1],cg77,1,3312,0,0,[⟨4,cg10,[18341,31308,-16636]⟩,⟨7,cg76,[-828,38959,-39108,-12708,33272]⟩]⟩),
([2,0,1,7,4,5,3,6],⟨[-4,-3],[4,4],[1],cg39,-1,192,0,0,[⟨6,cg76,[-12,-131,-138]⟩,⟨7,cg77,[316,400,276]⟩]⟩),
([2,0,1,7,4,5,6,3],⟨[-4,-3],[4,4],[1],cg39,-1,12,0,2,[⟨6,cg77,[0,1,3,-1,-7,0,4]⟩]⟩),
([2,0,1,7,5,4,3,6],⟨[-4,-3],[4,4],[1],cg39,-1,192,0,0,[⟨6,cg76,[-12,-131,-138]⟩,⟨7,cg77,[316,400,276]⟩]⟩),
([2,0,1,7,5,4,6,3],⟨[-4,-3],[4,4],[1],cg39,-1,12,0,2,[⟨6,cg77,[0,1,3,-1,-7,0,4]⟩]⟩),
([2,0,4,3,1,5,6,7],⟨[1,-5,-2],[0,8,4],[1],cg78,-1,960,0,0,[⟨6,cg79,[-1713,-1195,458]⟩,⟨7,cg40,[960,12876,23016,7328]⟩]⟩),
([2,0,4,3,1,5,7,6],⟨[1,-5,-2],[0,8,4],[1],cg78,-1,2880,0,0,[⟨6,cg40,[8543,21140,5548]⟩,⟨7,cg79,[-2880,-76596,-30816,76908,33288]⟩]⟩),
([2,0,4,3,5,1,6,7],⟨[1,-5,-2],[0,8,4],[1],cg78,-1,960,0,0,[⟨6,cg79,[-1713,-1195,458]⟩,⟨7,cg40,[960,12876,23016,7328]⟩]⟩),
([2,0,4,3,5,1,7,6],⟨[1,-5,-2],[0,8,4],[1],cg78,-1,3312,0,0,[⟨4,cg11,[-29603,-64580,-16636]⟩,⟨7,cg79,[-32915,54037,198648,145796,33272]⟩]⟩),
([2,0,4,6,1,5,3,7],⟨[1,-2],[0,4],[1],cg79,1,68,0,0,[⟨6,cg78,[29,-16]⟩,⟨7,cg40,[68,144,-256]⟩]⟩),
([2,0,4,6,1,5,7,3],⟨[1,-2],[0,4],[1],cg79,1,20,0,0,[⟨6,cg40,[-5,6,-8]⟩,⟨7,cg78,[20,-60,48]⟩]⟩),
([2,0,4,6,5,1,3,7],⟨[1,-2],[0,4],[1],cg79,1,1,0,0,[⟨4,cg11,[57,-32]⟩,⟨7,cg40,[-56,-28,-128]⟩]⟩),
([2,0,4,6,5,1,7,3],⟨[1,-2],[0,4],[1],cg79,1,133,0,0,[⟨4,cg11,[133,852,-1128]⟩,⟨6,cg40,[173,92,376]⟩]⟩),
([2,0,4,7,1,5,3,6],⟨[1,-3],[0,4],[1],cg40,-1,12,0,2,[⟨6,cg78,[0,-4,-24,-53,-53,-24,-4]⟩]⟩),
([2,0,4,7,1,5,6,3],⟨[1,-3],[0,4],[1],cg40,-1,192,0,0,[⟨6,cg79,[-19,-145,-138]⟩,⟨7,cg78,[192,152,276]⟩]⟩),
([2,0,4,7,5,1,3,6],⟨[1,-3],[0,4],[1],cg40,-1,12,0,2,[⟨6,cg78,[0,-4,-24,-53,-53,-24,-4]⟩]⟩),
([2,0,4,7,5,1,6,3],⟨[1,-3],[0,4],[1],cg40,-1,192,0,0,[⟨6,cg79,[-19,-145,-138]⟩,⟨7,cg78,[192,152,276]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_288_ok : pair44_288.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_312 : List Entry := [
([2,0,5,3,1,4,6,7],⟨[-3,1],[4],[1],cg41,1,320,0,0,[⟨5,cg5,[-484]⟩,⟨6,cg42,[167,187]⟩]⟩),
([2,0,5,3,1,4,7,6],⟨[-3,1],[4],[1],cg41,1,560,0,0,[⟨5,cg5,[1084,127]⟩,⟨7,cg42,[2299,2159]⟩]⟩),
([2,0,5,3,4,1,6,7],⟨[-3,1],[4],[1],cg41,1,1792,0,0,[⟨5,cg4,[484]⟩,⟨6,cg42,[185,-187]⟩]⟩),
([2,0,5,3,4,1,7,6],⟨[-3,1],[4],[1],cg41,1,192,0,0,[⟨5,cg4,[-452,-53]⟩,⟨7,cg42,[743,-901]⟩]⟩),
([2,0,5,6,1,4,3,7],⟨[-4,-1],[4],[1],cg42,-1,1792,0,0,[⟨5,cg5,[484]⟩,⟨6,cg41,[-372,-187]⟩]⟩),
([2,0,5,6,1,4,7,3],⟨[-4,-1],[4],[1],cg42,-1,192,0,0,[⟨5,cg5,[-399,53]⟩,⟨7,cg41,[-1644,-901]⟩]⟩),
([2,0,5,6,4,1,3,7],⟨[-4,-1],[4],[1],cg42,-1,320,0,0,[⟨5,cg4,[-484]⟩,⟨6,cg41,[20,187]⟩]⟩),
([2,0,5,6,4,1,7,3],⟨[-4,-1],[4],[1],cg42,-1,560,0,0,[⟨5,cg4,[957,-127]⟩,⟨7,cg41,[-140,2159]⟩]⟩),
([2,0,5,7,1,4,3,6],⟨[-4,1,1],[4],[1],cg253,1,176,0,0,[⟨5,cg5,[11,7,1]⟩,⟨7,cg42,[47,6,4,1]⟩]⟩),
([2,0,5,7,1,4,6,3],⟨[-4,1,1],[4],[1],cg253,1,448,0,0,[⟨6,cg42,[-13,11,-4]⟩,⟨7,cg41,[-112,-128,4,16]⟩]⟩),
([2,0,5,7,4,1,3,6],⟨[-4,1,1],[4],[1],cg253,1,448,0,0,[⟨6,cg41,[28,19,4]⟩,⟨7,cg42,[-4,-88,44,16]⟩]⟩),
([2,0,5,7,4,1,6,3],⟨[-4,1,1],[4],[1],cg253,1,176,0,0,[⟨5,cg4,[5,-5,1]⟩,⟨7,cg41,[-44,1,-1,1]⟩]⟩),
([2,1,0,3,4,5,6,7],⟨[-3,-4],[4,4],[1],cg17,-1,12,0,2,[⟨6,cg80,[0,0,4,0,-7,-1,3,1]⟩]⟩),
([2,1,0,3,4,5,7,6],⟨[-3,-4],[4,4],[1],cg17,-1,9,0,0,[⟨5,cg2,[-43,-56]⟩,⟨7,cg80,[-66,-113,-56]⟩]⟩),
([2,1,0,3,5,4,6,7],⟨[-3,-4],[4,4],[1],cg17,-1,12,0,2,[⟨6,cg80,[0,0,4,0,-7,-1,3,1]⟩]⟩),
([2,1,0,3,5,4,7,6],⟨[-3,-4],[4,4],[1],cg17,-1,36,0,0,[⟨4,cg2,[75,56]⟩,⟨7,cg80,[-106,-145,-56]⟩]⟩),
([2,1,0,6,4,5,3,7],⟨[2,-1,-4],[-4,0,4],[1],cg80,-1,2880,0,0,[⟨6,cg17,[1634,-2877,-1852]⟩,⟨7,cg203,[9084,16332,-17856,-22224]⟩]⟩),
([2,1,0,6,4,5,7,3],⟨[2,-1,-4],[-4,0,4],[1],cg80,-1,2688,0,0,[⟨5,cg2,[-1,-2712]⟩,⟨7,cg17,[1346,-1981,86,3389,-2712]⟩]⟩),
([2,1,0,6,5,4,3,7],⟨[2,-1,-4],[-4,0,4],[1],cg80,-1,2880,0,0,[⟨6,cg17,[1634,-2877,-1852]⟩,⟨7,cg203,[9084,16332,-17856,-22224]⟩]⟩),
([2,1,0,6,5,4,7,3],⟨[2,-1,-4],[-4,0,4],[1],cg80,-1,144,0,0,[⟨4,cg2,[97,920]⟩,⟨7,cg17,[72,-784,150,1053,-920]⟩]⟩),
([2,1,0,7,4,5,3,6],⟨[-2,-3],[4,4],[1],cg203,-1,320,0,0,[⟨6,cg17,[-98,-63,-12]⟩,⟨7,cg80,[-668,-432,-84]⟩]⟩),
([2,1,0,7,4,5,6,3],⟨[-2,-3],[4,4],[1],cg203,-1,16,0,0,[⟨4,cg202,[7,36]⟩,⟨7,cg17,[-50,-195,-230,-72]⟩]⟩),
([2,1,0,7,5,4,3,6],⟨[-2,-3],[4,4],[1],cg203,-1,320,0,0,[⟨6,cg17,[-98,-63,-12]⟩,⟨7,cg80,[-668,-432,-84]⟩]⟩),
([2,1,0,7,5,4,6,3],⟨[-2,-3],[4,4],[1],cg203,-1,16,0,0,[⟨4,cg2,[-79,-260]⟩,⟨7,cg17,[-8,344,642,455]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_312_ok : pair44_312.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_336 : List Entry := [
([2,1,4,3,0,5,6,7],⟨[-3,1],[4],[1],cg18,1,576,0,0,[⟨5,cg176,[-4,-56]⟩,⟨6,cg81,[51,29,14]⟩]⟩),
([2,1,4,3,0,5,7,6],⟨[-3,1],[4],[1],cg18,1,12,0,2,[⟨6,cg204,[0,0,4,24,53,53,24,4]⟩]⟩),
([2,1,4,3,5,0,6,7],⟨[-3,1],[4],[1],cg18,1,2304,0,0,[⟨5,cg173,[-132,-56]⟩,⟨6,cg81,[115,61,14]⟩]⟩),
([2,1,4,3,5,0,7,6],⟨[-3,1],[4],[1],cg18,1,12,0,2,[⟨6,cg204,[0,0,4,24,53,53,24,4]⟩]⟩),
([2,1,4,6,0,5,3,7],⟨[-2,1],[4],[1],cg81,1,3584,0,0,[⟨5,cg176,[164,-8]⟩,⟨6,cg18,[-122,-35,2]⟩]⟩),
([2,1,4,6,0,5,7,3],⟨[-2,1],[4],[1],cg81,1,128,0,0,[⟨5,cg176,[13,1]⟩,⟨7,cg18,[38,29,2]⟩]⟩),
([2,1,4,6,5,0,3,7],⟨[-2,1],[4],[1],cg81,1,192,0,0,[⟨5,cg173,[36,-8]⟩,⟨6,cg18,[-26,-3,2]⟩]⟩),
([2,1,4,6,5,0,7,3],⟨[-2,1],[4],[1],cg81,1,16,0,0,[⟨5,cg173,[-3,1]⟩,⟨7,cg18,[-10,-3,2]⟩]⟩),
([2,1,4,7,0,5,3,6],⟨[-2,-5,1],[4,8],[1],cg204,1,2880,0,0,[⟨6,cg18,[-538,-335,-38]⟩,⟨7,cg81,[2508,48,-2196,-456]⟩]⟩),
([2,1,4,7,0,5,6,3],⟨[-2,-5,1],[4,8],[1],cg204,1,960,0,0,[⟨6,cg81,[55,-7,-2]⟩,⟨7,cg18,[480,320,-28,-24]⟩]⟩),
([2,1,4,7,5,0,3,6],⟨[-2,-5,1],[4,8],[1],cg204,1,2880,0,0,[⟨6,cg18,[-538,-335,-38]⟩,⟨7,cg81,[2508,48,-2196,-456]⟩]⟩),
([2,1,4,7,5,0,6,3],⟨[-2,-5,1],[4,8],[1],cg204,1,960,0,0,[⟨6,cg81,[55,-7,-2]⟩,⟨7,cg18,[480,320,-28,-24]⟩]⟩),
([2,1,5,3,0,4,6,7],⟨[1,1,-4],[0,0,4],[1],cg150,-1,448,0,0,[⟨6,cg19,[-41,-57,12]⟩,⟨7,cg151,[448,732,624,-144]⟩]⟩),
([2,1,5,3,0,4,7,6],⟨[1,1,-4],[0,0,4],[1],cg150,-1,112,0,0,[⟨4,cg0,[85,712]⟩,⟨7,cg19,[-197,103,-363,1161,-712]⟩]⟩),
([2,1,5,3,4,0,6,7],⟨[1,1,-4],[0,0,4],[1],cg150,-1,448,0,0,[⟨6,cg19,[-41,-57,12]⟩,⟨7,cg151,[448,732,624,-144]⟩]⟩),
([2,1,5,3,4,0,7,6],⟨[1,1,-4],[0,0,4],[1],cg150,-1,64,0,0,[⟨5,cg0,[-627,-2168]⟩,⟨7,cg19,[-64,320,-461,3167,-2168]⟩]⟩),
([2,1,5,6,0,4,3,7],⟨[-1,-4],[0,4],[1],cg19,-1,64,0,0,[⟨4,cg0,[-87,-52]⟩,⟨7,cg151,[23,213,104]⟩]⟩),
([2,1,5,6,0,4,7,3],⟨[-1,-4],[0,4],[1],cg19,-1,16,0,0,[⟨4,cg0,[-75,-136]⟩,⟨7,cg150,[59,313,136]⟩]⟩),
([2,1,5,6,4,0,3,7],⟨[-1,-4],[0,4],[1],cg19,-1,35,0,0,[⟨5,cg0,[-103,-52]⟩,⟨7,cg151,[-35,-245,-104]⟩]⟩),
([2,1,5,6,4,0,7,3],⟨[-1,-4],[0,4],[1],cg19,-1,115,0,0,[⟨5,cg0,[-107,-136]⟩,⟨7,cg150,[-115,-345,-136]⟩]⟩),
([2,1,5,7,0,4,3,6],⟨[1,-3],[0,4],[1],cg151,-1,1456,0,0,[⟨4,cg0,[-2859,-1276]⟩,⟨7,cg19,[1403,-5633,1893,2233]⟩]⟩),
([2,1,5,7,0,4,6,3],⟨[1,-3],[0,4],[1],cg151,-1,13120,0,0,[⟨6,cg19,[11683,3027,-7836]⟩,⟨7,cg150,[13120,-78720,-54852]⟩]⟩),
([2,1,5,7,4,0,3,6],⟨[1,-3],[0,4],[1],cg151,-1,16,0,0,[⟨4,cg142,[41,20]⟩,⟨7,cg19,[25,-41,-102,-40]⟩]⟩),
([2,1,5,7,4,0,6,3],⟨[1,-3],[0,4],[1],cg151,-1,13120,0,0,[⟨6,cg19,[11683,3027,-7836]⟩,⟨7,cg150,[13120,-78720,-54852]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_336_ok : pair44_336.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_360 : List Entry := [
([2,4,0,3,1,5,6,7],⟨[-1,-7,-4],[0,8,4],[1],cg82,-1,2880,0,0,[⟨6,cg20,[-2659,827,1852]⟩,⟨7,cg205,[2880,-14628,-48816,-22224]⟩]⟩),
([2,4,0,3,1,5,7,6],⟨[-1,-7,-4],[0,8,4],[1],cg82,-1,2688,0,0,[⟨5,cg3,[2711,2712]⟩,⟨7,cg20,[2688,18862,26353,14237,2712]⟩]⟩),
([2,4,0,3,5,1,6,7],⟨[-1,-7,-4],[0,8,4],[1],cg82,-1,2880,0,0,[⟨6,cg20,[-2659,827,1852]⟩,⟨7,cg205,[2880,-14628,-48816,-22224]⟩]⟩),
([2,4,0,3,5,1,7,6],⟨[-1,-7,-4],[0,8,4],[1],cg82,-1,144,0,0,[⟨4,cg3,[-823,-920]⟩,⟨7,cg20,[967,5755,8529,4733,920]⟩]⟩),
([2,4,0,6,1,5,3,7],⟨[-1,-4],[0,4],[1],cg20,-1,12,0,2,[⟨6,cg82,[0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([2,4,0,6,1,5,7,3],⟨[-1,-4],[0,4],[1],cg20,-1,9,0,0,[⟨5,cg3,[13,56]⟩,⟨7,cg82,[9,-1,56]⟩]⟩),
([2,4,0,6,5,1,3,7],⟨[-1,-4],[0,4],[1],cg20,-1,12,0,2,[⟨6,cg82,[0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([2,4,0,6,5,1,7,3],⟨[-1,-4],[0,4],[1],cg20,-1,36,0,0,[⟨4,cg3,[19,-56]⟩,⟨7,cg82,[17,-33,56]⟩]⟩),
([2,4,0,7,1,5,3,6],⟨[-1,-3],[0,4],[1],cg205,-1,16,0,0,[⟨4,cg201,[29,36]⟩,⟨7,cg20,[-13,-49,-14,72]⟩]⟩),
([2,4,0,7,1,5,6,3],⟨[-1,-3],[0,4],[1],cg205,-1,320,0,0,[⟨6,cg20,[47,-39,12]⟩,⟨7,cg82,[320,-264,84]⟩]⟩),
([2,4,0,7,5,1,3,6],⟨[-1,-3],[0,4],[1],cg205,-1,16,0,0,[⟨4,cg3,[181,260]⟩,⟨7,cg20,[-165,-425,-723,-455]⟩]⟩),
([2,4,0,7,5,1,6,3],⟨[-1,-3],[0,4],[1],cg205,-1,320,0,0,[⟨6,cg20,[47,-39,12]⟩,⟨7,cg82,[320,-264,84]⟩]⟩),
([2,4,1,3,0,5,6,7],⟨[-3,-1],[4],[1],cg83,-1,3584,0,0,[⟨5,cg177,[172,8]⟩,⟨6,cg21,[85,-39,-2]⟩]⟩),
([2,4,1,3,0,5,7,6],⟨[-3,-1],[4],[1],cg83,-1,128,0,0,[⟨5,cg177,[12,-1]⟩,⟨7,cg21,[-11,25,-2]⟩]⟩),
([2,4,1,3,5,0,6,7],⟨[-3,-1],[4],[1],cg83,-1,192,0,0,[⟨5,cg172,[44,8]⟩,⟨6,cg21,[21,-7,-2]⟩]⟩),
([2,4,1,3,5,0,7,6],⟨[-3,-1],[4],[1],cg83,-1,16,0,0,[⟨5,cg172,[-4,-1]⟩,⟨7,cg21,[5,-7,-2]⟩]⟩),
([2,4,1,6,0,5,3,7],⟨[-4,-1],[4],[1],cg21,-1,576,0,0,[⟨5,cg177,[52,56]⟩,⟨6,cg83,[-36,1,-14]⟩]⟩),
([2,4,1,6,0,5,7,3],⟨[-4,-1],[4],[1],cg21,-1,12,0,2,[⟨6,cg206,[0,-1,-4,-2,8,7,-4,-4]⟩]⟩),
([2,4,1,6,5,0,3,7],⟨[-4,-1],[4],[1],cg21,-1,2304,0,0,[⟨5,cg172,[-76,56]⟩,⟨6,cg83,[-68,33,-14]⟩]⟩),
([2,4,1,6,5,0,7,3],⟨[-4,-1],[4],[1],cg21,-1,12,0,2,[⟨6,cg206,[0,-1,-4,-2,8,7,-4,-4]⟩]⟩),
([2,4,1,7,0,5,3,6],⟨[-4,-7,-1],[4,8],[1],cg206,-1,960,0,0,[⟨6,cg83,[-60,-3,2]⟩,⟨7,cg21,[156,-304,44,24]⟩]⟩),
([2,4,1,7,0,5,6,3],⟨[-4,-7,-1],[4,8],[1],cg206,-1,2880,0,0,[⟨6,cg21,[241,-259,38]⟩,⟨7,cg83,[720,-3072,-828,456]⟩]⟩),
([2,4,1,7,5,0,3,6],⟨[-4,-7,-1],[4,8],[1],cg206,-1,960,0,0,[⟨6,cg83,[-60,-3,2]⟩,⟨7,cg21,[156,-304,44,24]⟩]⟩),
([2,4,1,7,5,0,6,3],⟨[-4,-7,-1],[4,8],[1],cg206,-1,2880,0,0,[⟨6,cg21,[241,-259,38]⟩,⟨7,cg83,[720,-3072,-828,456]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_360_ok : pair44_360.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_384 : List Entry := [
([2,4,5,3,0,1,6,7],⟨[-3,-4],[4,4],[1],cg22,-1,64,0,0,[⟨4,cg1,[-35,52]⟩,⟨7,cg152,[-86,-5,104]⟩]⟩),
([2,4,5,3,0,1,7,6],⟨[-3,-4],[4,4],[1],cg22,-1,16,0,0,[⟨4,cg1,[61,136]⟩,⟨7,cg153,[118,41,-136]⟩]⟩),
([2,4,5,3,1,0,6,7],⟨[-3,-4],[4,4],[1],cg22,-1,35,0,0,[⟨5,cg1,[-51,52]⟩,⟨7,cg152,[106,37,-104]⟩]⟩),
([2,4,5,3,1,0,7,6],⟨[-3,-4],[4,4],[1],cg22,-1,115,0,0,[⟨5,cg1,[29,136]⟩,⟨7,cg153,[-94,-73,136]⟩]⟩),
([2,4,5,6,0,1,3,7],⟨[-4,-9,-4],[4,8,4],[1],cg153,-1,448,0,0,[⟨6,cg22,[-28,-81,-12]⟩,⟨7,cg152,[-484,-948,-1056,-144]⟩]⟩),
([2,4,5,6,0,1,7,3],⟨[-4,-9,-4],[4,8,4],[1],cg153,-1,112,0,0,[⟨4,cg1,[-627,-712]⟩,⟨7,cg22,[2536,7160,8118,4009,712]⟩]⟩),
([2,4,5,6,1,0,3,7],⟨[-4,-9,-4],[4,8,4],[1],cg153,-1,448,0,0,[⟨6,cg22,[-28,-81,-12]⟩,⟨7,cg152,[-484,-948,-1056,-144]⟩]⟩),
([2,4,5,6,1,0,7,3],⟨[-4,-9,-4],[4,8,4],[1],cg153,-1,64,0,0,[⟨5,cg1,[1541,2168]⟩,⟨7,cg22,[6180,19415,22970,11839,2168]⟩]⟩),
([2,4,5,7,0,1,3,6],⟨[-4,-3],[4,4],[1],cg152,-1,13120,0,0,[⟨6,cg22,[-820,18699,7836]⟩,⟨7,cg153,[-36988,30984,54852]⟩]⟩),
([2,4,5,7,0,1,6,3],⟨[-4,-3],[4,4],[1],cg152,-1,1456,0,0,[⟨4,cg1,[-1583,1276]⟩,⟨7,cg22,[6696,2720,-4806,-2233]⟩]⟩),
([2,4,5,7,1,0,3,6],⟨[-4,-3],[4,4],[1],cg152,-1,13120,0,0,[⟨6,cg22,[-820,18699,7836]⟩,⟨7,cg153,[-36988,30984,54852]⟩]⟩),
([2,4,5,7,1,0,6,3],⟨[-4,-3],[4,4],[1],cg152,-1,16,0,0,[⟨4,cg149,[-21,20]⟩,⟨7,cg22,[4,-43,18,40]⟩]⟩),
([2,5,0,3,1,4,6,7],⟨[-3,-1],[4],[1],cg43,-1,2112,0,0,[⟨6,cg44,[14,39,-9]⟩,⟨7,cg207,[324]⟩]⟩),
([2,5,0,3,1,4,7,6],⟨[-3,-1],[4],[1],cg43,-1,4608,0,0,[⟨5,cg8,[-1014,131]⟩,⟨7,cg44,[-1951,-1965]⟩]⟩),
([2,5,0,3,4,1,6,7],⟨[-3,-1],[4],[1],cg43,-1,192,0,0,[⟨5,cg6,[-36]⟩,⟨6,cg44,[-11,15]⟩]⟩),
([2,5,0,3,4,1,7,6],⟨[-3,-1],[4],[1],cg43,-1,432,0,0,[⟨5,cg6,[86,-11]⟩,⟨7,cg44,[-201,165]⟩]⟩),
([2,5,0,6,1,4,3,7],⟨[-2,1],[4],[1],cg44,1,192,0,0,[⟨5,cg8,[-36]⟩,⟨6,cg43,[26,15]⟩]⟩),
([2,5,0,6,1,4,7,3],⟨[-2,1],[4],[1],cg44,1,432,0,0,[⟨5,cg8,[97,11]⟩,⟨7,cg43,[366,165]⟩]⟩),
([2,5,0,6,4,1,3,7],⟨[-2,1],[4],[1],cg44,1,2112,0,0,[⟨6,cg43,[34,57,9]⟩,⟨7,cg207,[324]⟩]⟩),
([2,5,0,6,4,1,7,3],⟨[-2,1],[4],[1],cg44,1,4608,0,0,[⟨5,cg6,[-1145,-131]⟩,⟨7,cg43,[-14,-1965]⟩]⟩),
([2,5,0,7,1,4,3,6],⟨[-2,-1,-1],[4],[1],cg207,-1,3264,0,0,[⟨6,cg43,[326,93,-52]⟩,⟨7,cg44,[1140,-744,-460,-208]⟩]⟩),
([2,5,0,7,1,4,6,3],⟨[-2,-1,-1],[4],[1],cg207,-1,48,0,0,[⟨5,cg8,[19,-14,-4]⟩,⟨7,cg43,[90,47,-6,-4]⟩]⟩),
([2,5,0,7,4,1,3,6],⟨[-2,-1,-1],[4],[1],cg207,-1,48,0,0,[⟨5,cg6,[29,6,-4]⟩,⟨7,cg44,[-41,47,-6,-4]⟩]⟩),
([2,5,0,7,4,1,6,3],⟨[-2,-1,-1],[4],[1],cg207,-1,3264,0,0,[⟨6,cg44,[-181,197,52]⟩,⟨7,cg43,[-1632,-448,-164,-208]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_384_ok : pair44_384.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_408 : List Entry := [
([2,5,1,3,0,4,6,7],⟨[-1,-1,-2],[0,0,4],[1],cg154,-1,3264,0,0,[⟨6,cg23,[-4253,2435,1886]⟩,⟨7,cg45,[3264,3956,1240,30176]⟩]⟩),
([2,5,1,3,0,4,7,6],⟨[-1,-1,-2],[0,0,4],[1],cg154,-1,2544,0,0,[⟨4,cg7,[-547,8028,4676]⟩,⟨7,cg23,[3091,-3843,-1488,-7324,9352]⟩]⟩),
([2,5,1,3,4,0,6,7],⟨[-1,-1,-2],[0,0,4],[1],cg154,-1,3264,0,0,[⟨6,cg23,[-4253,2435,1886]⟩,⟨7,cg45,[3264,3956,1240,30176]⟩]⟩),
([2,5,1,3,4,0,7,6],⟨[-1,-1,-2],[0,0,4],[1],cg154,-1,3264,0,0,[⟨6,cg45,[335,-5196,-3028]⟩,⟨7,cg23,[3264,4604,13952,-3924,-18168]⟩]⟩),
([2,5,1,6,0,4,3,7],⟨[1,-2],[0,4],[1],cg23,1,171,0,0,[⟨4,cg7,[439,100]⟩,⟨7,cg45,[268,-556,-400]⟩]⟩),
([2,5,1,6,0,4,7,3],⟨[1,-2],[0,4],[1],cg23,1,15,0,0,[⟨4,cg7,[15,-60,-48]⟩,⟨6,cg45,[13,-20,-16]⟩]⟩),
([2,5,1,6,4,0,3,7],⟨[1,-2],[0,4],[1],cg23,1,36,0,0,[⟨6,cg154,[-193,-44]⟩,⟨7,cg45,[-36,-448,-704]⟩]⟩),
([2,5,1,6,4,0,7,3],⟨[1,-2],[0,4],[1],cg23,1,132,0,0,[⟨6,cg45,[169,238,-112]⟩,⟨7,cg154,[-132,924,672]⟩]⟩),
([2,5,1,7,0,4,3,6],⟨[-1,-3],[0,4],[1],cg45,-1,2736,0,0,[⟨4,cg7,[4831,3858]⟩,⟨7,cg23,[-2095,-8861,5584,5144]⟩]⟩),
([2,5,1,7,0,4,6,3],⟨[-1,-3],[0,4],[1],cg45,-1,2112,0,0,[⟨6,cg23,[1043,291,-1290]⟩,⟨7,cg154,[2112,8448,2580]⟩]⟩),
([2,5,1,7,4,0,3,6],⟨[-1,-3],[0,4],[1],cg45,-1,2736,0,0,[⟨4,cg35,[3911,2370]⟩,⟨7,cg23,[-1175,-10595,-10817,-2765]⟩]⟩),
([2,5,1,7,4,0,6,3],⟨[-1,-3],[0,4],[1],cg45,-1,2112,0,0,[⟨6,cg23,[1043,291,-1290]⟩,⟨7,cg154,[2112,8448,2580]⟩]⟩),
([2,5,4,3,0,1,6,7],⟨[-3,-2],[4,4],[1],cg24,-1,171,0,0,[⟨4,cg9,[339,-100]⟩,⟨7,cg46,[424,-244,-400]⟩]⟩),
([2,5,4,3,0,1,7,6],⟨[-3,-2],[4,4],[1],cg24,-1,15,0,0,[⟨4,cg9,[27,-36,-48]⟩,⟨6,cg46,[-17,12,16]⟩]⟩),
([2,5,4,3,1,0,6,7],⟨[-3,-2],[4,4],[1],cg24,-1,36,0,0,[⟨6,cg155,[149,-44]⟩,⟨7,cg46,[-292,-960,-704]⟩]⟩),
([2,5,4,3,1,0,7,6],⟨[-3,-2],[4,4],[1],cg24,-1,132,0,0,[⟨6,cg46,[181,462,112]⟩,⟨7,cg155,[-384,420,672]⟩]⟩),
([2,5,4,6,0,1,3,7],⟨[-2,-3,-2],[4,8,4],[1],cg155,1,3264,0,0,[⟨6,cg24,[-4802,1337,1886]⟩,⟨7,cg46,[29628,92004,89288,30176]⟩]⟩),
([2,5,4,6,0,1,7,3],⟨[-2,-3,-2],[4,8,4],[1],cg155,1,2544,0,0,[⟨4,cg9,[-3899,1324,4676]⟩,⟨7,cg24,[22122,60247,76596,44732,9352]⟩]⟩),
([2,5,4,6,1,0,3,7],⟨[-2,-3,-2],[4,8,4],[1],cg155,1,3264,0,0,[⟨6,cg24,[-4802,1337,1886]⟩,⟨7,cg46,[29628,92004,89288,30176]⟩]⟩),
([2,5,4,6,1,0,7,3],⟨[-2,-3,-2],[4,8,4],[1],cg155,1,3264,0,0,[⟨6,cg46,[-2503,860,3028]⟩,⟨7,cg24,[-1632,-37600,-83284,-68748,-18168]⟩]⟩),
([2,5,4,7,0,1,3,6],⟨[-2,-3],[4,4],[1],cg46,-1,2112,0,0,[⟨6,cg24,[-538,-2871,-1290]⟩,⟨7,cg155,[-3756,-3288,2580]⟩]⟩),
([2,5,4,7,0,1,6,3],⟨[-2,-3],[4,4],[1],cg46,-1,2736,0,0,[⟨4,cg9,[973,-3858]⟩,⟨7,cg24,[-7206,-4597,9848,5144]⟩]⟩),
([2,5,4,7,1,0,3,6],⟨[-2,-3],[4,4],[1],cg46,-1,2112,0,0,[⟨6,cg24,[-538,-2871,-1290]⟩,⟨7,cg155,[-3756,-3288,2580]⟩]⟩),
([2,5,4,7,1,0,6,3],⟨[-2,-3],[4,4],[1],cg46,-1,2736,0,0,[⟨4,cg36,[1541,-2370]⟩,⟨7,cg24,[-1368,2744,2522,-2765]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_408_ok : pair44_408.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_432 : List Entry := [
([4,0,1,3,2,5,6,7],⟨[-2,-2,-1],[2,4,2],[1],cg84,-1,80,0,1,[⟨6,cg47,[-136,-432,-200,415,366,17,-30]⟩,⟨7,cg85,[-504,-1844,-1700,660,1964,1184,240]⟩]⟩),
([4,0,1,3,2,5,7,6],⟨[-2,-2,-1],[2,4,2],[1],cg84,-1,1144,0,1,[⟨4,cg202,[-1556,-4230,-1352,2635,2406,1595,502]⟩,⟨7,cg47,[6796,31782,48558,14967,-36246,-43737,-19108,-3012]⟩]⟩),
([4,0,1,3,5,2,6,7],⟨[-2,-2,-1],[2,4,2],[1],cg84,-1,80,0,1,[⟨6,cg47,[-136,-432,-200,415,366,17,-30]⟩,⟨7,cg85,[-504,-1844,-1700,660,1964,1184,240]⟩]⟩),
([4,0,1,3,5,2,7,6],⟨[-2,-2,-1],[2,4,2],[1],cg84,-1,16,0,1,[⟨6,cg85,[2192,5980,1960,-3705,-3442,-2275,-710]⟩,⟨7,cg47,[8776,48044,91140,51280,-52736,-90804,-47180,-8520]⟩]⟩),
([4,0,1,6,2,5,3,7],⟨[2,0,-1],[-2,0,2],[1],cg47,1,64,0,1,[⟨6,cg84,[16,1012,2228,-545,-2446,-467,202]⟩,⟨7,cg85,[-1992,-5484,356,9020,3252,-3536,-1616]⟩]⟩),
([4,0,1,6,2,5,7,3],⟨[2,0,-1],[-2,0,2],[1],cg47,1,40,0,1,[⟨4,cg202,[116,266,-82,-345,-56,79,22]⟩,⟨7,cg84,[-212,-270,792,753,-768,-615,188,132]⟩]⟩),
([4,0,1,6,5,2,3,7],⟨[2,0,-1],[-2,0,2],[1],cg47,1,64,0,1,[⟨6,cg84,[16,1012,2228,-545,-2446,-467,202]⟩,⟨7,cg85,[-1992,-5484,356,9020,3252,-3536,-1616]⟩]⟩),
([4,0,1,6,5,2,7,3],⟨[2,0,-1],[-2,0,2],[1],cg47,1,80,0,1,[⟨6,cg85,[-984,-2224,788,2955,394,-731,-198]⟩,⟨7,cg84,[40,3012,7616,-1636,-13260,-3752,5604,2376]⟩]⟩),
([4,0,1,7,2,5,3,6],⟨[-2,-4,-1],[2,4,2],[1],cg85,-1,1,0,2,[⟨7,cg47,[-1,-4,-2,8,7,-4,-4]⟩]⟩),
([4,0,1,7,2,5,6,3],⟨[-2,-4,-1],[2,4,2],[1],cg85,-1,1144,0,1,[⟨4,cg202,[1236,3398,776,-3075,-2006,-323,-6]⟩,⟨7,cg84,[1900,13926,27078,5679,-24630,-19521,-4348,-84]⟩]⟩),
([4,0,1,7,5,2,3,6],⟨[-2,-4,-1],[2,4,2],[1],cg85,-1,1,0,2,[⟨7,cg47,[-1,-4,-2,8,7,-4,-4]⟩]⟩),
([4,0,1,7,5,2,6,3],⟨[-2,-4,-1],[2,4,2],[1],cg85,-1,16,0,1,[⟨6,cg47,[-16,-52,-32,35,46,17,2]⟩,⟨7,cg84,[-8,44,208,148,-132,-184,-68,-8]⟩]⟩),
([4,0,2,3,1,5,6,7],⟨[-1,-1,-1],[1,3,2],[1],cg228,2,1,0,3,[⟨5,cg9,[0,0,-4,-20,-21,32,55,-6,-28,-8]⟩]⟩),
([4,0,2,3,1,5,7,6],⟨[-1,-1,-1],[1,3,2],[1],cg228,2,2,0,1,[⟨7,cg114,[2,5,2]⟩]⟩),
([4,0,2,3,5,1,6,7],⟨[-1,-1,-1],[1,3,2],[1],cg228,2,6,0,1,[⟨6,cg114,[0,-2,-5,0,5,2]⟩,⟨7,cg156,[-6,-21,-19,5,21,16,4]⟩]⟩),
([4,0,2,3,5,1,7,6],⟨[-1,-1,-1],[1,3,2],[1],cg228,2,2,0,1,[⟨7,cg114,[2,5,2]⟩]⟩),
([4,0,2,6,1,5,3,7],⟨[-1,-1],[1,2],[1],cg114,-2,4,0,2,[⟨7,cg156,[-4,-20,-25,20,58,20,-25,-20,-4]⟩]⟩),
([4,0,2,6,1,5,7,3],⟨[-1,-1],[1,2],[1],cg114,-2,16,0,1,[⟨6,cg156,[22,61,15,-55,-37,-6]⟩,⟨7,cg228,[-6,3,45,15,-39,-18]⟩]⟩),
([4,0,2,6,5,1,3,7],⟨[-1,-1],[1,2],[1],cg114,-2,4,0,2,[⟨7,cg156,[-4,-20,-25,20,58,20,-25,-20,-4]⟩]⟩),
([4,0,2,6,5,1,7,3],⟨[-1,-1],[1,2],[1],cg114,-2,2,0,2,[⟨4,cg9,[4,16,9,-29,-29,9,16,4]⟩]⟩),
([4,0,2,7,1,5,3,6],⟨[-1],[1,1],[],cg156,2,1,0,0,[]⟩),
([4,0,2,7,1,5,6,3],⟨[-1],[1,1],[1],cg156,2,2,0,1,[⟨6,cg114,[-2,-1,2,1]⟩]⟩),
([4,0,2,7,5,1,3,6],⟨[-1],[1,1],[1],cg156,2,1,0,3,[⟨4,cg9,[4,28,61,2,-163,-166,83,206,59,-62,-44,-8]⟩]⟩),
([4,0,2,7,5,1,6,3],⟨[-1],[1,1],[1],cg156,2,2,0,1,[⟨6,cg114,[-2,-1,2,1]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_432_ok : pair44_432.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_456 : List Entry := [
([4,0,5,3,1,2,6,7],⟨[-2,-2,1],[2,4],[1],cg86,1,1848,0,1,[⟨5,cg8,[-6612,-9098,20034,20165,-11968,-11067,-1454]⟩,⟨7,cg115,[25524,120038,162380,-9285,-166094,-110753,-21810]⟩]⟩),
([4,0,5,3,1,2,7,6],⟨[-2,-2,1],[2,4],[1],cg86,1,216,0,1,[⟨5,cg8,[3412,12998,11640,-7355,-14582,-5643,-470]⟩,⟨7,cg116,[13756,55350,59450,-16765,-66156,-38585,-7050]⟩]⟩),
([4,0,5,3,2,1,6,7],⟨[-2,-2,1],[2,4],[1],cg86,1,336,0,1,[⟨6,cg116,[-2456,-3368,7472,7495,-4474,-4127,-542]⟩,⟨7,cg115,[9656,54804,98340,30060,-86316,-84864,-21680]⟩]⟩),
([4,0,5,3,2,1,7,6],⟨[-2,-2,1],[2,4],[1],cg86,1,1296,0,1,[⟨6,cg115,[-6592,-25892,-24528,13985,30122,11907,998]⟩,⟨7,cg116,[27016,70284,-18812,-135712,-43856,61436,35652,3992]⟩]⟩),
([4,0,5,6,1,2,3,7],⟨[-2,-4,-1],[2,4],[1],cg116,-1,64,0,1,[⟨5,cg8,[6440,39388,74940,25700,-64660,-65088,-16720]⟩,⟨6,cg86,[-6456,-29680,-40120,465,40306,29215,6270]⟩]⟩),
([4,0,5,6,1,2,7,3],⟨[-2,-4,-1],[2,4],[1],cg116,-1,616,0,1,[⟨5,cg8,[-3908,-11810,-4766,10605,9008,1205,-334]⟩,⟨7,cg86,[-7508,-31590,-37060,6245,39558,25345,5010]⟩]⟩),
([4,0,5,6,2,1,3,7],⟨[-2,-4,-1],[2,4],[1],cg116,-1,448,0,1,[⟨6,cg86,[-112,564,1940,-145,-1998,-419,170]⟩,⟨7,cg115,[456,7500,22700,15860,-16356,-23360,-6800]⟩]⟩),
([4,0,5,6,2,1,7,3],⟨[-2,-4,-1],[2,4],[1],cg116,-1,112,0,1,[⟨6,cg115,[504,1576,740,-1385,-1294,-191,50]⟩,⟨7,cg86,[56,1484,4224,1820,-3916,-3504,-364,200]⟩]⟩),
([4,0,5,7,1,2,3,6],⟨[-2,0,1],[2],[1],cg115,1,1,0,2,[⟨7,cg116,[-1,-4,-2,8,7,-4,-4]⟩]⟩),
([4,0,5,7,1,2,6,3],⟨[-2,0,1],[2],[1],cg115,1,24,0,1,[⟨5,cg8,[-52,-86,96,95,-58,-9,14]⟩,⟨7,cg86,[-92,-246,-26,265,132,-19,-14]⟩]⟩),
([4,0,5,7,2,1,3,6],⟨[-2,0,1],[2],[1],cg115,1,1,0,2,[⟨7,cg116,[-1,-4,-2,8,7,-4,-4]⟩]⟩),
([4,0,5,7,2,1,6,3],⟨[-2,0,1],[2],[1],cg115,1,24,0,1,[⟨5,cg200,[-36,-58,70,65,-44,-7,10]⟩,⟨7,cg86,[12,66,64,-115,-152,29,76,20]⟩]⟩),
([4,1,0,3,2,5,6,7],⟨[-1,-4,-2],[2,4,2],[1],cg87,-1,1,0,0,[⟨6,cg88,[-136,-220,-124]⟩,⟨7,cg157,[1,538,908,372]⟩]⟩),
([4,1,0,3,2,5,7,6],⟨[-1,-4,-2],[2,4,2],[1],cg87,-1,1,0,2,[⟨7,cg88,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([4,1,0,3,5,2,6,7],⟨[-1,-4,-2],[2,4,2],[1],cg87,-1,1,0,0,[⟨6,cg88,[-136,-220,-124]⟩,⟨7,cg157,[1,538,908,372]⟩]⟩),
([4,1,0,3,5,2,7,6],⟨[-1,-4,-2],[2,4,2],[1],cg87,-1,1,0,2,[⟨7,cg88,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([4,1,0,6,2,5,3,7],⟨[1,0,-2],[-2,0,2],[1],cg88,-1,5,0,0,[⟨6,cg87,[0,4,-4]⟩,⟨7,cg157,[-5,10,8,-12]⟩]⟩),
([4,1,0,6,2,5,7,3],⟨[1,0,-2],[-2,0,2],[1],cg88,-1,3,0,0,[⟨4,cg133,[-2,-4]⟩,⟨7,cg87,[-3,0,10,4,-8]⟩]⟩),
([4,1,0,6,5,2,3,7],⟨[1,0,-2],[-2,0,2],[1],cg88,-1,5,0,0,[⟨6,cg87,[0,4,-4]⟩,⟨7,cg157,[-5,10,8,-12]⟩]⟩),
([4,1,0,6,5,2,7,3],⟨[1,0,-2],[-2,0,2],[1],cg88,-1,7,0,0,[⟨5,cg133,[2,4]⟩,⟨7,cg87,[-5,0,10,4,-8]⟩]⟩),
([4,1,0,7,2,5,3,6],⟨[-1,-2,-2],[2,4,2],[1],cg157,-1,143,0,0,[⟨4,cg133,[-212,-196,-648]⟩,⟨7,cg88,[-143,1558,5204,6616,2592]⟩]⟩),
([4,1,0,7,2,5,6,3],⟨[-1,-2,-2],[2,4,2],[1],cg157,-1,5,0,0,[⟨4,cg133,[-16,52,40]⟩,⟨7,cg87,[5,-86,-316,-408,-160]⟩]⟩),
([4,1,0,7,5,2,3,6],⟨[-1,-2,-2],[2,4,2],[1],cg157,-1,79,0,0,[⟨5,cg133,[220,180,696]⟩,⟨7,cg88,[141,2538,6676,6984,2784]⟩]⟩),
([4,1,0,7,5,2,6,3],⟨[-1,-2,-2],[2,4,2],[1],cg157,-1,185,0,0,[⟨5,cg133,[712,-2420,-1816]⟩,⟨7,cg87,[-527,-7178,-18332,-18760,-7264]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_456_ok : pair44_456.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_480 : List Entry := [
([4,1,2,3,0,5,6,7],⟨[0,-1],[1,1],[1],cg158,-2,2,0,1,[⟨6,cg117,[-1,-2,1,2]⟩]⟩),
([4,1,2,3,0,5,7,6],⟨[0,-1],[1,1],[],cg158,-2,1,0,0,[]⟩),
([4,1,2,3,5,0,6,7],⟨[0,-1],[1,1],[1],cg158,-2,1,0,1,[⟨4,cg36,[0,2,1,-2,-1]⟩]⟩),
([4,1,2,3,5,0,7,6],⟨[0,-1],[1,1],[1],cg158,-2,1,0,1,[⟨4,cg36,[0,2,1,-2,-1]⟩]⟩),
([4,1,2,6,0,5,3,7],⟨[-1,-1],[2,1],[1],cg117,-2,2,0,0,[⟨4,cg132,[1]⟩,⟨5,cg36,[1]⟩]⟩),
([4,1,2,6,0,5,7,3],⟨[-1,-1],[2,1],[1],cg117,-2,4,0,0,[⟨7,cg158,[1]⟩]⟩),
([4,1,2,6,5,0,3,7],⟨[-1,-1],[2,1],[1],cg117,-2,2,0,1,[⟨4,cg36,[-2,-3,3,2]⟩]⟩),
([4,1,2,6,5,0,7,3],⟨[-1,-1],[2,1],[1],cg117,-2,4,0,0,[⟨7,cg158,[1]⟩]⟩),
([4,1,2,7,0,5,3,6],⟨[-1,-1,-1],[2,3,1],[1],cg254,-2,2,0,1,[⟨7,cg117,[0,-2,-5,-2]⟩]⟩),
([4,1,2,7,0,5,6,3],⟨[-1,-1,-1],[2,3,1],[1],cg254,-2,48,0,0,[⟨6,cg117,[-30,11]⟩,⟨7,cg158,[12,48,86,33]⟩]⟩),
([4,1,2,7,5,0,3,6],⟨[-1,-1,-1],[2,3,1],[1],cg254,-2,2,0,1,[⟨7,cg117,[0,-2,-5,-2]⟩]⟩),
([4,1,2,7,5,0,6,3],⟨[-1,-1,-1],[2,3,1],[1],cg254,-2,48,0,0,[⟨6,cg117,[-30,11]⟩,⟨7,cg158,[12,48,86,33]⟩]⟩),
([4,1,5,3,0,2,6,7],⟨[1,0,-2],[0,0,2],[1],cg89,-1,9,0,0,[⟨6,cg90,[-8,20,-28]⟩,⟨7,cg159,[9,-14,52,84]⟩]⟩),
([4,1,5,3,0,2,7,6],⟨[1,0,-2],[0,0,2],[1],cg89,-1,1,0,2,[⟨7,cg90,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([4,1,5,3,2,0,6,7],⟨[1,0,-2],[0,0,2],[1],cg89,-1,9,0,0,[⟨6,cg90,[-8,20,-28]⟩,⟨7,cg159,[9,-14,52,84]⟩]⟩),
([4,1,5,3,2,0,7,6],⟨[1,0,-2],[0,0,2],[1],cg89,-1,1,0,2,[⟨7,cg90,[0,0,-4,-4,7,8,-2,-4,-1]⟩]⟩),
([4,1,5,6,0,2,3,7],⟨[-1,-4,-2],[0,4,2],[1],cg90,-1,7,0,0,[⟨6,cg89,[32,60,20]⟩,⟨7,cg159,[-7,86,160,60]⟩]⟩),
([4,1,5,6,0,2,7,3],⟨[-1,-4,-2],[0,4,2],[1],cg90,-1,3,0,0,[⟨5,cg35,[2,4]⟩,⟨7,cg89,[-3,-12,-30,-28,-8]⟩]⟩),
([4,1,5,6,2,0,3,7],⟨[-1,-4,-2],[0,4,2],[1],cg90,-1,7,0,0,[⟨6,cg89,[32,60,20]⟩,⟨7,cg159,[-7,86,160,60]⟩]⟩),
([4,1,5,6,2,0,7,3],⟨[-1,-4,-2],[0,4,2],[1],cg90,-1,1,0,0,[⟨4,cg35,[2,4]⟩,⟨7,cg89,[1,12,30,28,8]⟩]⟩),
([4,1,5,7,0,2,3,6],⟨[1,-2,-2],[0,4,2],[1],cg159,-1,27,0,0,[⟨5,cg35,[244,308,104]⟩,⟨7,cg90,[-27,270,1284,1336,416]⟩]⟩),
([4,1,5,7,0,2,6,3],⟨[1,-2,-2],[0,4,2],[1],cg159,-1,231,0,0,[⟨5,cg35,[1136,324,-920]⟩,⟨7,cg89,[231,-1386,-8724,-10664,-3680]⟩]⟩),
([4,1,5,7,2,0,3,6],⟨[1,-2,-2],[0,4,2],[1],cg159,-1,621,0,0,[⟨4,cg35,[2252,3172,1144]⟩,⟨7,cg90,[1631,374,-9892,-13832,-4576]⟩]⟩),
([4,1,5,7,2,0,6,3],⟨[1,-2,-2],[0,4,2],[1],cg159,-1,159,0,0,[⟨4,cg35,[2424,332,-1688]⟩,⟨7,cg89,[-2265,-1286,14684,20616,6752]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_480_ok : pair44_480.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_504 : List Entry := [
([4,2,0,3,1,5,6,7],⟨[-1,-7,-4],[2,6,4],[1],cg91,-1,2880,0,0,[⟨6,cg92,[-403,411,-28]⟩,⟨7,cg160,[2880,-4148,-4288,336]⟩]⟩),
([4,2,0,3,1,5,7,6],⟨[-1,-7,-4],[2,6,4],[1],cg91,-1,144,0,0,[⟨5,cg1,[-45,-568]⟩,⟨7,cg92,[99,-1225,-3191,-2459,-568]⟩]⟩),
([4,2,0,3,5,1,6,7],⟨[-1,-7,-4],[2,6,4],[1],cg91,-1,2880,0,0,[⟨6,cg92,[-403,411,-28]⟩,⟨7,cg160,[2880,-4148,-4288,336]⟩]⟩),
([4,2,0,3,5,1,7,6],⟨[-1,-7,-4],[2,6,4],[1],cg91,-1,5184,0,0,[⟨4,cg1,[-3211,248]⟩,⟨7,cg92,[5184,16558,12337,2157,-248]⟩]⟩),
([4,2,0,6,1,5,3,7],⟨[-1,-4],[2,4],[1],cg92,-1,8,0,0,[⟨5,cg1,[-11,4]⟩,⟨7,cg160,[-3,-21,8]⟩]⟩),
([4,2,0,6,1,5,7,3],⟨[-1,-4],[2,4],[1],cg92,-1,56,0,0,[⟨5,cg1,[-45,-8]⟩,⟨7,cg91,[11,-43,-8]⟩]⟩),
([4,2,0,6,5,1,3,7],⟨[-1,-4],[2,4],[1],cg92,-1,1,0,0,[⟨4,cg1,[-5,-4]⟩,⟨7,cg160,[1,11,8]⟩]⟩),
([4,2,0,6,5,1,7,3],⟨[-1,-4],[2,4],[1],cg92,-1,3,0,0,[⟨4,cg1,[13,8]⟩,⟨7,cg91,[3,-11,-8]⟩]⟩),
([4,2,0,7,1,5,3,6],⟨[-1,-3],[2,2],[1],cg160,-1,20,0,2,[⟨6,cg91,[0,4,16,13,-13,-16,-4]⟩]⟩),
([4,2,0,7,1,5,6,3],⟨[-1,-3],[2,2],[1],cg160,-1,960,0,0,[⟨6,cg92,[893,-309,-644]⟩,⟨7,cg91,[960,-1384,-3220]⟩]⟩),
([4,2,0,7,5,1,3,6],⟨[-1,-3],[2,2],[1],cg160,-1,20,0,2,[⟨6,cg91,[0,4,16,13,-13,-16,-4]⟩]⟩),
([4,2,0,7,5,1,6,3],⟨[-1,-3],[2,2],[1],cg160,-1,960,0,0,[⟨6,cg92,[893,-309,-644]⟩,⟨7,cg91,[960,-1384,-3220]⟩]⟩),
([4,2,1,3,0,5,6,7],⟨[-3,-1],[2,2],[1],cg25,-1,320,0,0,[⟨4,cg201,[-20,24]⟩,⟨6,cg93,[-13,-1,-6]⟩]⟩),
([4,2,1,3,0,5,7,6],⟨[-3,-1],[2,2],[1],cg25,-1,20,0,2,[⟨6,cg178,[0,0,-4,-16,-13,13,16,4]⟩]⟩),
([4,2,1,3,5,0,6,7],⟨[-3,-1],[2,2],[1],cg25,-1,1280,0,0,[⟨4,cg149,[-68,56]⟩,⟨6,cg93,[-81,3,-14]⟩]⟩),
([4,2,1,3,5,0,7,6],⟨[-3,-1],[2,2],[1],cg25,-1,20,0,2,[⟨6,cg178,[0,0,-4,-16,-13,13,16,4]⟩]⟩),
([4,2,1,6,0,5,3,7],⟨[-4,-1],[4,2],[1],cg93,-1,320,0,0,[⟨6,cg25,[20,-47,7]⟩,⟨7,cg178,[-44,-56]⟩]⟩),
([4,2,1,6,0,5,7,3],⟨[-4,-1],[4,2],[1],cg93,-1,256,0,0,[⟨4,cg201,[-29,9]⟩,⟨7,cg25,[52,67,-18]⟩]⟩),
([4,2,1,6,5,0,3,7],⟨[-4,-1],[4,2],[1],cg93,-1,64,0,0,[⟨4,cg149,[-4,-8]⟩,⟨6,cg25,[4,-7,2]⟩]⟩),
([4,2,1,6,5,0,7,3],⟨[-4,-1],[4,2],[1],cg93,-1,16,0,0,[⟨4,cg149,[-5,1]⟩,⟨7,cg25,[-4,11,-2]⟩]⟩),
([4,2,1,7,0,5,3,6],⟨[-4,-7,-1],[4,6,2],[1],cg178,-1,1728,0,0,[⟨6,cg25,[108,41,14]⟩,⟨7,cg93,[-244,272,172,-56]⟩]⟩),
([4,2,1,7,0,5,6,3],⟨[-4,-7,-1],[4,6,2],[1],cg178,-1,2880,0,0,[⟨6,cg93,[-19,-3,2]⟩,⟨7,cg25,[-720,48,68,-8]⟩]⟩),
([4,2,1,7,5,0,3,6],⟨[-4,-7,-1],[4,6,2],[1],cg178,-1,1728,0,0,[⟨6,cg25,[108,41,14]⟩,⟨7,cg93,[-244,272,172,-56]⟩]⟩),
([4,2,1,7,5,0,6,3],⟨[-4,-7,-1],[4,6,2],[1],cg178,-1,2880,0,0,[⟨6,cg93,[-19,-3,2]⟩,⟨7,cg25,[-720,48,68,-8]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_504_ok : pair44_504.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_528 : List Entry := [
([4,2,5,3,0,1,6,7],⟨[-3,-4],[2,4],[1],cg26,-1,91,0,0,[⟨4,cg3,[79,-60]⟩,⟨7,cg161,[82,53,-120]⟩]⟩),
([4,2,5,3,0,1,7,6],⟨[-3,-4],[2,4],[1],cg26,-1,7,0,0,[⟨4,cg3,[11,8]⟩,⟨7,cg162,[10,-5,-8]⟩]⟩),
([4,2,5,3,1,0,6,7],⟨[-3,-4],[2,4],[1],cg26,-1,12,0,0,[⟨5,cg3,[21,-20]⟩,⟨7,cg161,[-18,-7,40]⟩]⟩),
([4,2,5,3,1,0,7,6],⟨[-3,-4],[2,4],[1],cg26,-1,4,0,0,[⟨5,cg3,[-45,-56]⟩,⟨7,cg162,[46,-3,-56]⟩]⟩),
([4,2,5,6,0,1,3,7],⟨[-4,-9,-4],[4,10,4],[1],cg162,-1,13120,0,0,[⟨6,cg26,[820,-18699,-7836]⟩,⟨7,cg161,[-27148,-183564,-263568,-94032]⟩]⟩),
([4,2,5,6,0,1,7,3],⟨[-4,-9,-4],[4,10,4],[1],cg162,-1,256,0,0,[⟨4,cg3,[-1285,-1992]⟩,⟨7,cg26,[5076,17171,21106,10747,1992]⟩]⟩),
([4,2,5,6,1,0,3,7],⟨[-4,-9,-4],[4,10,4],[1],cg162,-1,13120,0,0,[⟨6,cg26,[820,-18699,-7836]⟩,⟨7,cg161,[-27148,-183564,-263568,-94032]⟩]⟩),
([4,2,5,6,1,0,7,3],⟨[-4,-9,-4],[4,10,4],[1],cg162,-1,1840,0,0,[⟨5,cg3,[3099,1336]⟩,⟨7,cg26,[11936,28532,24782,9445,1336]⟩]⟩),
([4,2,5,7,0,1,3,6],⟨[-4,-3],[4,2],[1],cg161,-1,448,0,0,[⟨6,cg26,[28,81,12]⟩,⟨7,cg162,[-148,360,60]⟩]⟩),
([4,2,5,7,0,1,6,3],⟨[-4,-3],[4,2],[1],cg161,-1,1024,0,0,[⟨4,cg3,[387,-692]⟩,⟨7,cg26,[-1804,769,2414,865]⟩]⟩),
([4,2,5,7,1,0,3,6],⟨[-4,-3],[4,2],[1],cg161,-1,448,0,0,[⟨6,cg26,[28,81,12]⟩,⟨7,cg162,[-148,360,60]⟩]⟩),
([4,2,5,7,1,0,6,3],⟨[-4,-3],[4,2],[1],cg161,-1,1456,0,0,[⟨4,cg177,[725,-492]⟩,⟨7,cg26,[-364,1359,-102,-369]⟩]⟩),
([4,5,0,3,1,2,6,7],⟨[-1,-4,-1],[2,4],[1],cg94,-1,288,0,1,[⟨5,cg5,[0,-576,-13912,-44548,-18612,51808,25840]⟩,⟨6,cg95,[0,5422,31185,37427,-23527,-39525,-10982]⟩]⟩),
([4,5,0,3,1,2,7,6],⟨[-1,-4,-1],[2,4],[1],cg94,-1,1368,0,1,[⟨5,cg5,[0,-2818,-17403,-13771,25231,10527,-1766]⟩,⟨7,cg95,[0,-82,-55159,-112453,37603,100069,30022]⟩]⟩),
([4,5,0,3,2,1,6,7],⟨[-1,-4,-1],[2,4],[1],cg94,-1,1440,0,1,[⟨6,cg95,[0,-24562,-6535,76519,-29579,-21629,5786]⟩,⟨7,cg163,[0,-2880,102568,396092,189708,-454048,-231440]⟩]⟩),
([4,5,0,3,2,1,7,6],⟨[-1,-4,-1],[2,4],[1],cg94,-1,432,0,1,[⟨6,cg163,[0,1706,8211,5153,-11333,-4503,766]⟩,⟨7,cg95,[0,864,-9848,-4596,32912,-13576,-8820,3064]⟩]⟩),
([4,5,0,6,1,2,3,7],⟨[-1,-2,1],[2,4],[1],cg95,1,224,0,1,[⟨5,cg5,[0,-448,32360,103740,31180,-113312,-53520]⟩,⟨6,cg94,[0,-2342,-28657,-56949,5939,59263,22746]⟩]⟩),
([4,5,0,6,1,2,7,3],⟨[-1,-2,1],[2,4],[1],cg95,1,1736,0,1,[⟨5,cg5,[0,-3462,7659,26005,-13515,-15153,-1534]⟩,⟨7,cg94,[0,-10,25185,63893,1327,-64317,-26078]⟩]⟩),
([4,5,0,6,2,1,3,7],⟨[-1,-2,1],[2,4],[1],cg95,1,2960,0,1,[⟨6,cg94,[0,8302,-2159,-37517,8897,19331,3146]⟩,⟨7,cg163,[0,-5920,-102584,-257516,-42284,282464,125840]⟩]⟩),
([4,5,0,6,2,1,7,3],⟨[-1,-2,1],[2,4],[1],cg95,1,208,0,1,[⟨6,cg163,[0,-398,-2561,-2571,3011,2297,222]⟩,⟨7,cg94,[0,-416,-1872,-5552,-5056,6372,5636,888]⟩]⟩),
([4,5,0,7,1,2,3,6],⟨[-1,0,-1],[2],[1],cg163,-1,88,0,1,[⟨5,cg5,[0,10,99,85,-175,-45,26]⟩,⟨7,cg95,[0,186,247,-301,-99,-7,-26]⟩]⟩),
([4,5,0,7,1,2,6,3],⟨[-1,0,-1],[2],[1],cg163,-1,160,0,1,[⟨5,cg5,[0,-142,-137,353,67,-115,-26]⟩,⟨7,cg94,[0,-178,-239,283,97,11,26]⟩]⟩),
([4,5,0,7,2,1,3,6],⟨[-1,0,-1],[2],[1],cg163,-1,8,0,1,[⟨5,cg197,[0,-6,-41,-29,69,17,-10]⟩,⟨7,cg95,[0,22,49,-63,-107,95,24,-20]⟩]⟩),
([4,5,0,7,2,1,6,3],⟨[-1,0,-1],[2],[1],cg163,-1,80,0,1,[⟨5,cg197,[0,94,257,149,22]⟩,⟨7,cg94,[0,-66,-219,-157,56,44]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_528_ok : pair44_528.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_552 : List Entry := [
([4,5,1,3,0,2,6,7],⟨[-1,0,-1],[0,0,2],[1],cg48,-1,352,0,1,[⟨6,cg49,[0,402,-9,-1399,699,429,-122]⟩,⟨7,cg96,[0,-704,-552,836,-1516,960,976]⟩]⟩),
([4,5,1,3,0,2,7,6],⟨[-1,0,-1],[0,0,2],[1],cg48,-1,176,0,1,[⟨6,cg96,[0,238,449,-149,-271,-197,-70]⟩,⟨7,cg49,[0,-352,-632,76,904,1808,-964,-840]⟩]⟩),
([4,5,1,3,2,0,6,7],⟨[-1,0,-1],[0,0,2],[1],cg48,-1,352,0,1,[⟨6,cg49,[0,402,-9,-1399,699,429,-122]⟩,⟨7,cg96,[0,-704,-552,836,-1516,960,976]⟩]⟩),
([4,5,1,3,2,0,7,6],⟨[-1,0,-1],[0,0,2],[1],cg48,-1,56,0,1,[⟨4,cg142,[0,-102,-193,63,117,85,30]⟩,⟨7,cg49,[0,-10,97,273,157,23,-360,-180]⟩]⟩),
([4,5,1,6,0,2,3,7],⟨[1,-2,-1],[0,4,2],[1],cg49,1,208,0,1,[⟨6,cg48,[0,2098,3919,-2235,-3625,-403,246]⟩,⟨7,cg96,[0,416,5272,8316,-4436,-7600,-1968]⟩]⟩),
([4,5,1,6,0,2,7,3],⟨[1,-2,-1],[0,4,2],[1],cg49,1,2960,0,1,[⟨6,cg96,[0,-4818,-6463,9299,5061,-2153,-926]⟩,⟨7,cg48,[0,5920,-20720,-92080,-30832,71132,55468,11112]⟩]⟩),
([4,5,1,6,2,0,3,7],⟨[1,-2,-1],[0,4,2],[1],cg49,1,208,0,1,[⟨6,cg48,[0,2098,3919,-2235,-3625,-403,246]⟩,⟨7,cg96,[0,416,5272,8316,-4436,-7600,-1968]⟩]⟩),
([4,5,1,6,2,0,7,3],⟨[1,-2,-1],[0,4,2],[1],cg49,1,152,0,1,[⟨4,cg142,[0,2530,3399,-4879,-2671,1131,490]⟩,⟨7,cg48,[0,2834,2335,-14891,-14549,9155,12176,2940]⟩]⟩),
([4,5,1,7,0,2,3,6],⟨[-1,-4,-1],[0,4,2],[1],cg96,-1,432,0,1,[⟨6,cg48,[0,2954,6411,-1075,-5345,-2559,-386]⟩,⟨7,cg49,[0,-864,4472,6660,-14264,-3152,5604,1544]⟩]⟩),
([4,5,1,7,0,2,6,3],⟨[-1,-4,-1],[0,4,2],[1],cg96,-1,1440,0,1,[⟨6,cg49,[0,-1358,-1033,3857,323,-1475,-314]⟩,⟨7,cg48,[0,-2880,-18720,-26320,9664,26076,10924,1256]⟩]⟩),
([4,5,1,7,2,0,3,6],⟨[-1,-4,-1],[0,4,2],[1],cg96,-1,648,0,1,[⟨4,cg142,[0,-1670,-3621,613,3017,1443,218]⟩,⟨7,cg49,[0,374,5965,16847,8525,-14779,-13880,-3052]⟩]⟩),
([4,5,1,7,2,0,6,3],⟨[-1,-4,-1],[0,4,2],[1],cg96,-1,3168,0,1,[⟨4,cg142,[0,19346,14311,-55631,-4109,21533,4550]⟩,⟨7,cg48,[0,-25682,-171571,-362411,-140489,339541,296912,63700]⟩]⟩),
([4,5,2,3,0,1,6,7],⟨[0,-1],[1,2],[1],cg27,2,4,0,1,[⟨7,cg97,[2,3,-3,-2]⟩]⟩),
([4,5,2,3,0,1,7,6],⟨[0,-1],[1,2],[1],cg27,2,2,0,2,[⟨4,cg11,[4,16,9,-29,-29,9,16,4]⟩]⟩),
([4,5,2,3,1,0,6,7],⟨[0,-1],[1,2],[1],cg27,2,4,0,1,[⟨7,cg97,[2,3,-3,-2]⟩]⟩),
([4,5,2,3,1,0,7,6],⟨[0,-1],[1,2],[1],cg27,2,6,0,2,[⟨6,cg97,[4,16,9,-29,-29,9,16,4]⟩]⟩),
([4,5,2,6,0,1,3,7],⟨[-1,-3,-1],[2,5,2],[1],cg255,-2,2,0,1,[⟨6,cg27,[0,-4,-8,3,7,2]⟩,⟨7,cg97,[0,-10,-29,-10,25,20,4]⟩]⟩),
([4,5,2,6,0,1,7,3],⟨[-1,-3,-1],[2,5,2],[1],cg255,-2,6,0,1,[⟨4,cg11,[0,-68,-122,72,98,20]⟩,⟨7,cg27,[0,54,209,199,-94,-230,-118,-20]⟩]⟩),
([4,5,2,6,1,0,3,7],⟨[-1,-3,-1],[2,5,2],[1],cg255,-2,2,0,1,[⟨6,cg27,[0,-4,-8,3,7,2]⟩,⟨7,cg97,[0,-10,-29,-10,25,20,4]⟩]⟩),
([4,5,2,6,1,0,7,3],⟨[-1,-3,-1],[2,5,2],[1],cg255,-2,16,0,1,[⟨6,cg97,[0,-48,-86,51,69,14]⟩,⟨7,cg27,[0,8,-100,-324,-98,265,207,42]⟩]⟩),
([4,5,2,7,0,1,3,6],⟨[-1],[2,1],[1],cg97,2,6,0,1,[⟨6,cg27,[0,-2,-3,3,2]⟩]⟩),
([4,5,2,7,0,1,6,3],⟨[-1],[2,1],[1],cg97,2,4,0,1,[⟨7,cg27,[0,2,3,-3,-2]⟩]⟩),
([4,5,2,7,1,0,3,6],⟨[-1],[2,1],[1],cg97,2,6,0,1,[⟨6,cg27,[0,-2,-3,3,2]⟩]⟩),
([4,5,2,7,1,0,6,3],⟨[-1],[2,1],[1],cg97,2,4,0,1,[⟨7,cg27,[0,2,3,-3,-2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_552_ok : pair44_552.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_576 : List Entry := [
([5,0,1,3,2,4,6,7],⟨[-1,-2,-2],[2,4,2],[1],cg208,-1,19,0,0,[⟨4,cg2,[-104,276,216]⟩,⟨7,cg164,[19,38,-500,-768,-432]⟩]⟩),
([5,0,1,3,2,4,7,6],⟨[-1,-2,-2],[2,4,2],[1],cg208,-1,11,0,0,[⟨4,cg2,[-104,-144,-48]⟩,⟨7,cg98,[-11,88,200,168,48]⟩]⟩),
([5,0,1,3,4,2,6,7],⟨[-1,-2,-2],[2,4,2],[1],cg208,-1,103,0,0,[⟨5,cg2,[264,-804,-616]⟩,⟨7,cg164,[-161,-574,-1508,-2224,-1232]⟩]⟩),
([5,0,1,3,4,2,7,6],⟨[-1,-2,-2],[2,4,2],[1],cg208,-1,19,0,0,[⟨5,cg2,[-8,-272,-208]⟩,⟨7,cg98,[-27,-88,-248,-376,-208]⟩]⟩),
([5,0,1,6,2,4,3,7],⟨[1,-2,-2],[-2,0,2],[1],cg98,-1,171,0,0,[⟨4,cg2,[28,988,424]⟩,⟨7,cg164,[-171,-802,1068,144,-848]⟩]⟩),
([5,0,1,6,2,4,7,3],⟨[1,-2,-2],[-2,0,2],[1],cg98,-1,171,0,0,[⟨4,cg2,[104,80,-560]⟩,⟨7,cg208,[-171,832,-624,-360,560]⟩]⟩),
([5,0,1,6,4,2,3,7],⟨[1,-2,-2],[-2,0,2],[1],cg98,-1,651,0,0,[⟨5,cg2,[1140,292,-88]⟩,⟨7,cg164,[489,-1334,28,1024,-176]⟩]⟩),
([5,0,1,6,4,2,7,3],⟨[1,-2,-2],[-2,0,2],[1],cg98,-1,45,0,0,[⟨5,cg2,[56,176,208]⟩,⟨7,cg208,[11,-48,-240,72,208]⟩]⟩),
([5,0,1,7,2,4,3,6],⟨[-1,-4,-2],[2,4,2],[1],cg164,-1,9,0,0,[⟨4,cg2,[16,20,8]⟩,⟨7,cg98,[-9,-38,-40,-16]⟩]⟩),
([5,0,1,7,2,4,6,3],⟨[-1,-4,-2],[2,4,2],[1],cg164,-1,4,0,2,[⟨6,cg98,[0,1,1,-3,-1,2]⟩]⟩),
([5,0,1,7,4,2,3,6],⟨[-1,-4,-2],[2,4,2],[1],cg164,-1,19,0,0,[⟨5,cg2,[64,84,24]⟩,⟨7,cg98,[45,146,168,48]⟩]⟩),
([5,0,1,7,4,2,6,3],⟨[-1,-4,-2],[2,4,2],[1],cg164,-1,4,0,2,[⟨6,cg98,[0,1,1,-3,-1,2]⟩]⟩),
([5,0,2,3,1,4,6,7],⟨[0,-1],[1,1],[1],cg118,-2,2,0,1,[⟨4,cg0,[-2,-5,-2]⟩]⟩),
([5,0,2,3,1,4,7,6],⟨[0,-1],[1,1],[1],cg118,-2,4,0,1,[⟨7,cg119,[0,2,3,-3,-2]⟩]⟩),
([5,0,2,3,4,1,6,7],⟨[0,-1],[1,1],[1],cg118,-2,16,0,0,[⟨6,cg119,[2,-1]⟩,⟨7,cg209,[2,-3]⟩]⟩),
([5,0,2,3,4,1,7,6],⟨[0,-1],[1,1],[1],cg118,-2,4,0,1,[⟨7,cg119,[0,2,3,-3,-2]⟩]⟩),
([5,0,2,6,1,4,3,7],⟨[-1,-1],[0,1],[1],cg119,-2,16,0,0,[⟨6,cg118,[-3,-1]⟩,⟨7,cg209,[-5,-3]⟩]⟩),
([5,0,2,6,1,4,7,3],⟨[-1,-1],[0,1],[1],cg119,-2,4,0,1,[⟨7,cg118,[-2,-5,0,5,2]⟩]⟩),
([5,0,2,6,4,1,3,7],⟨[-1,-1],[0,1],[1],cg119,-2,2,0,1,[⟨4,cg1,[-1,-1,2]⟩]⟩),
([5,0,2,6,4,1,7,3],⟨[-1,-1],[0,1],[1],cg119,-2,4,0,1,[⟨7,cg118,[-2,-5,0,5,2]⟩]⟩),
([5,0,2,7,1,4,3,6],⟨[1,-1,-1],[0,1,1],[1],cg209,-2,2,0,2,[⟨7,cg119,[0,0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([5,0,2,7,1,4,6,3],⟨[1,-1,-1],[0,1,1],[1],cg209,-2,2,0,2,[⟨7,cg118,[4,20,25,-20,-58,-20,25,20,4]⟩]⟩),
([5,0,2,7,4,1,3,6],⟨[1,-1,-1],[0,1,1],[1],cg209,-2,2,0,2,[⟨7,cg119,[0,0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([5,0,2,7,4,1,6,3],⟨[1,-1,-1],[0,1,1],[1],cg209,-2,2,0,2,[⟨7,cg118,[4,20,25,-20,-58,-20,25,20,4]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_576_ok : pair44_576.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_600 : List Entry := [
([5,0,4,3,1,2,6,7],⟨[1,-2,-2],[0,4,2],[1],cg99,-1,651,0,0,[⟨5,cg3,[760,-468,-88]⟩,⟨7,cg165,[651,-2386,-4100,-1728,-176]⟩]⟩),
([5,0,4,3,1,2,7,6],⟨[1,-2,-2],[0,4,2],[1],cg99,-1,45,0,0,[⟨5,cg3,[88,240,208]⟩,⟨7,cg210,[-45,184,792,760,208]⟩]⟩),
([5,0,4,3,2,1,6,7],⟨[1,-2,-2],[0,4,2],[1],cg99,-1,171,0,0,[⟨4,cg3,[-536,-140,424]⟩,⟨7,cg165,[707,-886,-4452,-3536,-848]⟩]⟩),
([5,0,4,3,2,1,7,6],⟨[1,-2,-2],[0,4,2],[1],cg99,-1,171,0,0,[⟨4,cg3,[-536,-1200,-560]⟩,⟨7,cg210,[-707,1240,3816,2600,560]⟩]⟩),
([5,0,4,6,1,2,3,7],⟨[-1,-2,-2],[0,0,2],[1],cg210,-1,103,0,0,[⟨5,cg3,[452,-428,-616]⟩,⟨7,cg165,[-103,-698,-2228,-2704,-1232]⟩]⟩),
([5,0,4,6,1,2,7,3],⟨[-1,-2,-2],[0,0,2],[1],cg210,-1,19,0,0,[⟨5,cg3,[56,-144,-208]⟩,⟨7,cg99,[-19,-112,-368,-456,-208]⟩]⟩),
([5,0,4,6,2,1,3,7],⟨[-1,-2,-2],[0,0,2],[1],cg210,-1,19,0,0,[⟨4,cg3,[-164,156,216]⟩,⟨7,cg165,[-183,-462,-788,-960,-432]⟩]⟩),
([5,0,4,6,2,1,7,3],⟨[-1,-2,-2],[0,0,2],[1],cg210,-1,11,0,0,[⟨4,cg3,[-8,48,-48]⟩,⟨7,cg99,[-19,0,-16,24,48]⟩]⟩),
([5,0,4,7,1,2,3,6],⟨[1,0,-2],[0,0,2],[1],cg165,-1,4,0,2,[⟨6,cg99,[0,-4,-16,-21,-11,-2]⟩]⟩),
([5,0,4,7,1,2,6,3],⟨[1,0,-2],[0,0,2],[1],cg165,-1,19,0,0,[⟨5,cg3,[4,-36,24]⟩,⟨7,cg99,[19,46,24,-48]⟩]⟩),
([5,0,4,7,2,1,3,6],⟨[1,0,-2],[0,0,2],[1],cg165,-1,4,0,2,[⟨6,cg99,[0,-4,-16,-21,-11,-2]⟩]⟩),
([5,0,4,7,2,1,6,3],⟨[1,0,-2],[0,0,2],[1],cg165,-1,9,0,0,[⟨4,cg3,[4,-4,8]⟩,⟨7,cg99,[5,6,8,16]⟩]⟩),
([5,1,0,3,2,4,6,7],⟨[-2,-4,-1],[2,4,2],[1],cg100,-1,4,0,2,[⟨6,cg120,[0,2,-1,-3,1,1]⟩]⟩),
([5,1,0,3,2,4,7,6],⟨[-2,-4,-1],[2,4,2],[1],cg100,-1,4,0,3,[⟨6,cg121,[0,0,4,16,1,-53,-23,61,22,-20,-8]⟩]⟩),
([5,1,0,3,4,2,6,7],⟨[-2,-4,-1],[2,4,2],[1],cg100,-1,4,0,2,[⟨6,cg120,[0,2,-1,-3,1,1]⟩]⟩),
([5,1,0,3,4,2,7,6],⟨[-2,-4,-1],[2,4,2],[1],cg100,-1,4,0,3,[⟨6,cg121,[0,0,4,16,1,-53,-23,61,22,-20,-8]⟩]⟩),
([5,1,0,6,2,4,3,7],⟨[2,2,-1],[-2,0,2],[1],cg120,1,5472,0,1,[⟨4,cg10,[-13600,-36552,-4294,39215,19980,-2663,-2086]⟩,⟨7,cg121,[-12232,-27700,25530,59717,-36688,-48705,23390,16688]⟩]⟩),
([5,1,0,6,2,4,7,3],⟨[2,2,-1],[-2,0,2],[1],cg120,1,1368,0,1,[⟨4,cg10,[572,4090,6292,-2325,-7222,-1765,358]⟩,⟨7,cg100,[1828,4978,-2718,-11051,4312,8937,-3422,-2864]⟩]⟩),
([5,1,0,6,4,2,3,7],⟨[2,2,-1],[-2,0,2],[1],cg120,1,3168,0,1,[⟨6,cg100,[-29504,-79368,-9470,85135,43524,-5767,-4550]⟩,⟨7,cg121,[59800,292692,374908,-179980,-599780,-185512,165072,72800]⟩]⟩),
([5,1,0,6,4,2,7,3],⟨[2,2,-1],[-2,0,2],[1],cg120,1,624,0,1,[⟨6,cg121,[2936,13388,14278,-9445,-18056,-3943,842]⟩,⟨7,cg100,[-17304,-59932,-38928,53508,67404,9792,-11172,-3368]⟩]⟩),
([5,1,0,7,2,4,3,6],⟨[-2,-2,-1],[2,4,2],[1],cg121,-1,352,0,1,[⟨4,cg10,[1136,3696,2262,-2535,-3276,-1161,-122]⟩,⟨7,cg120,[-1048,-4220,-4854,485,5048,3735,854]⟩]⟩),
([5,1,0,7,2,4,6,3],⟨[-2,-2,-1],[2,4,2],[1],cg121,-1,152,0,1,[⟨4,cg10,[476,1566,822,-1485,-1416,-81,118]⟩,⟨7,cg100,[-876,-3570,-4276,125,4326,3445,826]⟩]⟩),
([5,1,0,7,4,2,3,6],⟨[-2,-2,-1],[2,4,2],[1],cg121,-1,160,0,1,[⟨6,cg100,[-6704,-21360,-12134,15175,18204,6185,634]⟩,⟨7,cg120,[-13368,-66164,-109164,-42448,76208,101004,46324,7608]⟩]⟩),
([5,1,0,7,4,2,6,3],⟨[-2,-2,-1],[2,4,2],[1],cg121,-1,2960,0,1,[⟨6,cg120,[-5472,-17160,-7546,16565,14172,595,-1154]⟩,⟨7,cg100,[-31352,-140524,-205920,-61868,152092,188544,85180,13848]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_600_ok : pair44_600.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_624 : List Entry := [
([5,1,2,3,0,4,6,7],⟨[-1,-1,1],[1,1],[1],cg211,2,2,0,1,[⟨7,cg122,[2,5,0,-5,-2]⟩]⟩),
([5,1,2,3,0,4,7,6],⟨[-1,-1,1],[1,1],[1],cg211,2,2,0,2,[⟨7,cg123,[0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([5,1,2,3,4,0,6,7],⟨[-1,-1,1],[1,1],[1],cg211,2,2,0,1,[⟨7,cg122,[2,5,0,-5,-2]⟩]⟩),
([5,1,2,3,4,0,7,6],⟨[-1,-1,1],[1,1],[1],cg211,2,2,0,2,[⟨7,cg123,[0,-4,-12,3,26,3,-12,-4]⟩]⟩),
([5,1,2,6,0,4,3,7],⟨[-1,-1],[1],[1],cg123,-2,4,0,1,[⟨7,cg122,[2,5,0,-5,-2]⟩]⟩),
([5,1,2,6,0,4,7,3],⟨[-1,-1],[1],[1],cg123,-2,16,0,1,[⟨6,cg122,[-6,-13,5,15,1,-2]⟩,⟨7,cg211,[-2,-7,-5,5,7,2]⟩]⟩),
([5,1,2,6,4,0,3,7],⟨[-1,-1],[1],[1],cg123,-2,4,0,1,[⟨7,cg122,[2,5,0,-5,-2]⟩]⟩),
([5,1,2,6,4,0,7,3],⟨[-1,-1],[1],[1],cg123,-2,2,0,1,[⟨5,cg4,[-2,-3,3,2]⟩]⟩),
([5,1,2,7,0,4,3,6],⟨[-1],[1,1],[1],cg122,2,4,0,1,[⟨7,cg123,[2,3,-3,-2]⟩]⟩),
([5,1,2,7,0,4,6,3],⟨[-1],[1,1],[1],cg122,2,2,0,1,[⟨4,cg4,[-2,-5,-2]⟩]⟩),
([5,1,2,7,4,0,3,6],⟨[-1],[1,1],[1],cg122,2,4,0,1,[⟨7,cg123,[2,3,-3,-2]⟩]⟩),
([5,1,2,7,4,0,6,3],⟨[-1],[1,1],[1],cg122,2,4,0,1,[⟨6,cg123,[-2,-3,5,5,-3,-2]⟩,⟨7,cg211,[2,7,5,-5,-7,-2]⟩]⟩),
([5,1,4,3,0,2,6,7],⟨[-2,0,1],[2],[1],cg50,1,4,0,1,[⟨6,cg124,[-1,-1,2]⟩]⟩),
([5,1,4,3,0,2,7,6],⟨[-2,0,1],[2],[1],cg50,1,4,0,2,[⟨6,cg166,[0,2,11,21,16,4]⟩]⟩),
([5,1,4,3,2,0,6,7],⟨[-2,0,1],[2],[1],cg50,1,4,0,1,[⟨6,cg124,[-1,-1,2]⟩]⟩),
([5,1,4,3,2,0,7,6],⟨[-2,0,1],[2],[1],cg50,1,4,0,2,[⟨6,cg166,[0,2,11,21,16,4]⟩]⟩),
([5,1,4,6,0,2,3,7],⟨[-2,-2,-1],[2],[1],cg124,-1,160,0,1,[⟨6,cg50,[192,504,34,-545,-252,41,26]⟩,⟨7,cg166,[424,1164,260,-1060,-684,-104]⟩]⟩),
([5,1,4,6,0,2,7,3],⟨[-2,-2,-1],[2],[1],cg124,-1,824,0,1,[⟨5,cg177,[1540,3478,-1236,-4615,-610,1137,306]⟩,⟨7,cg50,[-2668,-10958,-12994,373,11858,9973,3804,612]⟩]⟩),
([5,1,4,6,2,0,3,7],⟨[-2,-2,-1],[2],[1],cg124,-1,160,0,1,[⟨6,cg50,[192,504,34,-545,-252,41,26]⟩,⟨7,cg166,[424,1164,260,-1060,-684,-104]⟩]⟩),
([5,1,4,6,2,0,7,3],⟨[-2,-2,-1],[2],[1],cg124,-1,40,0,1,[⟨5,cg200,[-92,-214,62,285,52,-71,-22]⟩,⟨7,cg50,[-164,-766,-1120,-209,944,931,340,44]⟩]⟩),
([5,1,4,7,0,2,3,6],⟨[-2,-2,1],[2,4],[1],cg166,1,1440,0,1,[⟨5,cg177,[60656,193520,110486,-137175,-165356,-56345,-5786]⟩,⟨7,cg124,[61016,345340,623894,190623,-571946,-547535,-112964,11572]⟩]⟩),
([5,1,4,7,0,2,6,3],⟨[-2,-2,1],[2,4],[1],cg166,1,5208,0,1,[⟨5,cg177,[18996,25850,-58326,-58055,35104,32205,4226]⟩,⟨7,cg50,[-40596,-229174,-423840,-151633,380936,389259,83500,-8452]⟩]⟩),
([5,1,4,7,2,0,3,6],⟨[-2,-2,1],[2,4],[1],cg166,1,3168,0,1,[⟨6,cg50,[-9520,-30448,-17542,21495,26140,8953,922]⟩,⟨7,cg124,[19832,56532,-5524,-110528,-46432,50308,32124,3688]⟩]⟩),
([5,1,4,7,2,0,6,3],⟨[-2,-2,1],[2,4],[1],cg166,1,624,0,1,[⟨6,cg124,[2064,2816,-6318,-6305,3796,3489,458]⟩,⟨7,cg50,[-12696,-56892,-75920,-2692,70996,57752,17620,1832]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_624_ok : pair44_624.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_648 : List Entry := [
([5,2,0,3,1,4,6,7],⟨[-3,-1],[2,2],[1],cg125,-1,192,0,0,[⟨4,cg7,[-156,-80]⟩,⟨6,cg126,[-69,33,40]⟩]⟩),
([5,2,0,3,1,4,7,6],⟨[-3,-1],[2,2],[1],cg125,-1,4,0,2,[⟨6,cg167,[0,0,4,16,13,-13,-16,-4]⟩]⟩),
([5,2,0,3,4,1,6,7],⟨[-3,-1],[2,2],[1],cg125,-1,768,0,0,[⟨4,cg9,[236,16]⟩,⟨6,cg126,[-103,-125,-8]⟩]⟩),
([5,2,0,3,4,1,7,6],⟨[-3,-1],[2,2],[1],cg125,-1,4,0,2,[⟨6,cg167,[0,0,4,16,13,-13,-16,-4]⟩]⟩),
([5,2,0,6,1,4,3,7],⟨[2,-1],[0,2],[1],cg126,1,768,0,0,[⟨4,cg7,[220,-16]⟩,⟨6,cg125,[14,109,-8]⟩]⟩),
([5,2,0,6,1,4,7,3],⟨[2,-1],[0,2],[1],cg126,1,4,0,2,[⟨6,cg167,[2,9,8,-14,-22,1,12,4]⟩]⟩),
([5,2,0,6,4,1,3,7],⟨[2,-1],[0,2],[1],cg126,1,192,0,0,[⟨4,cg9,[-76,80]⟩,⟨6,cg125,[-62,47,40]⟩]⟩),
([5,2,0,6,4,1,7,3],⟨[2,-1],[0,2],[1],cg126,1,4,0,2,[⟨6,cg167,[2,9,8,-14,-22,1,12,4]⟩]⟩),
([5,2,0,7,1,4,3,6],⟨[-2,-1,-1],[0,2,2],[1],cg167,-1,480,0,0,[⟨4,cg7,[220,143,19]⟩,⟨7,cg126,[-100,-123,88,95]⟩]⟩),
([5,2,0,7,1,4,6,3],⟨[-2,-1,-1],[0,2,2],[1],cg167,-1,2112,0,0,[⟨6,cg126,[-13,73,-16]⟩,⟨7,cg125,[352,176,340,192]⟩]⟩),
([5,2,0,7,4,1,3,6],⟨[-2,-1,-1],[0,2,2],[1],cg167,-1,2112,0,0,[⟨6,cg125,[-102,-105,-16]⟩,⟨7,cg126,[324,-72,-236,-192]⟩]⟩),
([5,2,0,7,4,1,6,3],⟨[-2,-1,-1],[0,2,2],[1],cg167,-1,480,0,0,[⟨4,cg9,[96,-105,19]⟩,⟨7,cg125,[16,14,-197,-95]⟩]⟩),
([5,2,1,3,0,4,6,7],⟨[-1,-1,-2],[2,2],[1],cg51,-1,2112,0,0,[⟨6,cg101,[575,-321,-210]⟩,⟨7,cg168,[2112,1548,280]⟩]⟩),
([5,2,1,3,0,4,7,6],⟨[-1,-1,-2],[2,2],[1],cg51,-1,2112,0,0,[⟨6,cg168,[-1343,188,116]⟩,⟨7,cg101,[-2112,-1332,1616,1420,232]⟩]⟩),
([5,2,1,3,4,0,6,7],⟨[-1,-1,-2],[2,2],[1],cg51,-1,1344,0,0,[⟨5,cg6,[-1344,1164,536]⟩,⟨6,cg101,[-127,423,-268]⟩]⟩),
([5,2,1,3,4,0,7,6],⟨[-1,-1,-2],[2,2],[1],cg51,-1,528,0,0,[⟨5,cg6,[-791,-100,148]⟩,⟨7,cg101,[263,-159,-148]⟩]⟩),
([5,2,1,6,0,4,3,7],⟨[-1,2],[2],[1],cg101,1,4,0,1,[⟨6,cg51,[-2,-1,2,1]⟩]⟩),
([5,2,1,6,0,4,7,3],⟨[-1,2],[2],[1],cg101,1,204,0,0,[⟨6,cg168,[7,114,64]⟩,⟨7,cg51,[204,92,-128]⟩]⟩),
([5,2,1,6,4,0,3,7],⟨[-1,2],[2],[1],cg101,1,4,0,1,[⟨6,cg51,[-2,-1,2,1]⟩]⟩),
([5,2,1,6,4,0,7,3],⟨[-1,2],[2],[1],cg101,1,33,0,0,[⟨5,cg6,[-33,-4,16]⟩,⟨6,cg168,[8]⟩]⟩),
([5,2,1,7,0,4,3,6],⟨[-1,-3],[2,2],[1],cg168,-1,4,0,2,[⟨6,cg51,[0,-4,-16,-13,13,16,4]⟩]⟩),
([5,2,1,7,0,4,6,3],⟨[-1,-3],[2,2],[1],cg168,-1,3264,0,0,[⟨6,cg101,[-1337,791,614]⟩,⟨7,cg51,[3264,8336,1228]⟩]⟩),
([5,2,1,7,4,0,3,6],⟨[-1,-3],[2,2],[1],cg168,-1,4,0,2,[⟨6,cg51,[0,-4,-16,-13,13,16,4]⟩]⟩),
([5,2,1,7,4,0,6,3],⟨[-1,-3],[2,2],[1],cg168,-1,3264,0,0,[⟨6,cg101,[-1337,791,614]⟩,⟨7,cg51,[3264,8336,1228]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_648_ok : pair44_648.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_672 : List Entry := [
([5,2,4,3,0,1,6,7],⟨[-3,-2],[2],[1],cg102,-1,4,0,1,[⟨6,cg52,[0,-2,1,1]⟩]⟩),
([5,2,4,3,0,1,7,6],⟨[-3,-2],[2],[1],cg102,-1,204,0,0,[⟨6,cg169,[43,-14,-64]⟩,⟨7,cg52,[-16,-348,-128]⟩]⟩),
([5,2,4,3,1,0,6,7],⟨[-3,-2],[2],[1],cg102,-1,4,0,1,[⟨6,cg52,[0,-2,1,1]⟩]⟩),
([5,2,4,3,1,0,7,6],⟨[-3,-2],[2],[1],cg102,-1,33,0,0,[⟨5,cg8,[-13,36,16]⟩,⟨6,cg169,[-8]⟩]⟩),
([5,2,4,6,0,1,3,7],⟨[2,3,2],[0,2],[1],cg52,1,2112,0,0,[⟨6,cg102,[-686,99,210]⟩,⟨7,cg169,[844,-988,280]⟩]⟩),
([5,2,4,6,0,1,7,3],⟨[2,3,2],[0,2],[1],cg52,1,2112,0,0,[⟨6,cg169,[1415,-44,-116]⟩,⟨7,cg102,[-352,1232,-1252,-492,232]⟩]⟩),
([5,2,4,6,1,0,3,7],⟨[2,3,2],[0,2],[1],cg52,1,1344,0,0,[⟨5,cg8,[-1972,-92,536]⟩,⟨6,cg102,[818,959,268]⟩]⟩),
([5,2,4,6,1,0,7,3],⟨[2,3,2],[0,2],[1],cg52,1,528,0,0,[⟨5,cg8,[-543,396,148]⟩,⟨7,cg102,[274,-137,-148]⟩]⟩),
([5,2,4,7,0,1,3,6],⟨[-2,-3],[0,2],[1],cg169,-1,3264,0,0,[⟨6,cg102,[1514,-437,-614]⟩,⟨7,cg52,[3844,5880,-1228]⟩]⟩),
([5,2,4,7,0,1,6,3],⟨[-2,-3],[0,2],[1],cg169,-1,4,0,2,[⟨6,cg52,[2,7,1,-15,-7,8,4]⟩]⟩),
([5,2,4,7,1,0,3,6],⟨[-2,-3],[0,2],[1],cg169,-1,3264,0,0,[⟨6,cg102,[1514,-437,-614]⟩,⟨7,cg52,[3844,5880,-1228]⟩]⟩),
([5,2,4,7,1,0,6,3],⟨[-2,-3],[0,2],[1],cg169,-1,4,0,2,[⟨6,cg52,[2,7,1,-15,-7,8,4]⟩]⟩),
([5,4,0,3,1,2,6,7],⟨[-1,-4,-1],[0,4,2],[1],cg127,-1,3168,0,1,[⟨6,cg103,[0,-19346,-14311,55631,4109,-21533,-4550]⟩,⟨7,cg128,[0,-6336,-118568,-389420,-255860,352856,344528,72800]⟩]⟩),
([5,4,0,3,1,2,7,6],⟨[-1,-4,-1],[0,4,2],[1],cg127,-1,624,0,1,[⟨6,cg128,[0,3954,13663,6509,-14289,-8995,-842]⟩,⟨7,cg103,[0,-1248,10200,12628,-31256,-6096,12404,3368]⟩]⟩),
([5,4,0,3,2,1,6,7],⟨[-1,-4,-1],[0,4,2],[1],cg127,-1,5472,0,1,[⟨4,cg11,[0,8962,6719,-25615,-2005,9853,2086]⟩,⟨7,cg128,[0,-19906,-113703,-164301,26393,161403,93426,16688]⟩]⟩),
([5,4,0,3,2,1,7,6],⟨[-1,-4,-1],[0,4,2],[1],cg127,-1,1368,0,1,[⟨4,cg11,[0,2446,7045,1753,-6973,-3913,-358]⟩,⟨7,cg103,[0,-5182,-24249,-29271,8537,30675,16626,2864]⟩]⟩),
([5,4,0,6,1,2,3,7],⟨[1,2,-1],[0,0,2],[1],cg103,1,4,0,2,[⟨6,cg127,[0,-4,-4,3,4,1]⟩]⟩),
([5,4,0,6,1,2,7,3],⟨[1,2,-1],[0,0,2],[1],cg103,1,4,0,3,[⟨6,cg128,[8,60,158,125,-166,-370,-166,125,158,60,8]⟩]⟩),
([5,4,0,6,2,1,3,7],⟨[1,2,-1],[0,0,2],[1],cg103,1,4,0,2,[⟨6,cg127,[0,-4,-4,3,4,1]⟩]⟩),
([5,4,0,6,2,1,7,3],⟨[1,2,-1],[0,0,2],[1],cg103,1,4,0,3,[⟨6,cg128,[8,60,158,125,-166,-370,-166,125,158,60,8]⟩]⟩),
([5,4,0,7,1,2,3,6],⟨[-1,0,-1],[0,0,2],[1],cg128,-1,2960,0,1,[⟨6,cg127,[0,-838,4531,11093,-6113,-7519,-1154]⟩,⟨7,cg103,[0,-5920,-6312,3716,2392,31728,-11756,-13848]⟩]⟩),
([5,4,0,7,1,2,6,3],⟨[-1,0,-1],[0,0,2],[1],cg128,-1,160,0,1,[⟨6,cg103,[0,-2738,-775,8471,-3211,-2381,634]⟩,⟨7,cg127,[0,-320,480,-2560,-232,17172,-6932,-7608]⟩]⟩),
([5,4,0,7,2,1,3,6],⟨[-1,0,-1],[0,0,2],[1],cg128,-1,152,0,1,[⟨4,cg11,[0,18,639,1009,-759,-789,-118]⟩,⟨7,cg103,[0,-322,-755,-751,-509,1511,826]⟩]⟩),
([5,4,0,7,2,1,6,3],⟨[-1,0,-1],[0,0,2],[1],cg128,-1,352,0,1,[⟨4,cg11,[0,-402,9,1399,-699,-429,122]⟩,⟨7,cg127,[0,-302,-561,-563,-817,1389,854]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_672_ok : pair44_672.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44_696 : List Entry := [
([5,4,1,3,0,2,6,7],⟨[-1,0,-1],[2],[1],cg129,-1,160,0,1,[⟨6,cg53,[0,-142,-137,353,67,-115,-26]⟩,⟨7,cg170,[0,-320,-376,636,164,-104]⟩]⟩),
([5,4,1,3,0,2,7,6],⟨[-1,0,-1],[2],[1],cg129,-1,824,0,1,[⟨5,cg176,[0,-1606,-2169,3075,1705,-699,-306]⟩,⟨7,cg53,[0,42,-1513,-1989,2367,1,480,612]⟩]⟩),
([5,4,1,3,2,0,6,7],⟨[-1,0,-1],[2],[1],cg129,-1,160,0,1,[⟨6,cg53,[0,-142,-137,353,67,-115,-26]⟩,⟨7,cg170,[0,-320,-376,636,164,-104]⟩]⟩),
([5,4,1,3,2,0,7,6],⟨[-1,0,-1],[2],[1],cg129,-1,40,0,1,[⟨5,cg197,[0,86,101,-193,-77,61,22]⟩,⟨7,cg53,[0,-6,-37,65,151,-185,-32,44]⟩]⟩),
([5,4,1,6,0,2,3,7],⟨[-1,2,1],[2],[1],cg53,1,4,0,1,[⟨6,cg129,[-2,-5,-2]⟩]⟩),
([5,4,1,6,0,2,7,3],⟨[-1,2,1],[2],[1],cg53,1,4,0,2,[⟨6,cg170,[0,1,4,3,-4,-4]⟩]⟩),
([5,4,1,6,2,0,3,7],⟨[-1,2,1],[2],[1],cg53,1,4,0,1,[⟨6,cg129,[-2,-5,-2]⟩]⟩),
([5,4,1,6,2,0,7,3],⟨[-1,2,1],[2],[1],cg53,1,4,0,2,[⟨6,cg170,[0,1,4,3,-4,-4]⟩]⟩),
([5,4,1,7,0,2,3,6],⟨[-1,-4,-1],[2,4],[1],cg170,-1,5208,0,1,[⟨5,cg176,[0,-36410,-67803,39059,62531,6849,-4226]⟩,⟨7,cg53,[0,-25994,-145923,-251393,-17039,289233,142664,8452]⟩]⟩),
([5,4,1,7,0,2,6,3],⟨[-1,-4,-1],[2,4],[1],cg170,-1,1440,0,1,[⟨5,cg176,[0,-24562,-6535,76519,-29579,-21629,5786]⟩,⟨7,cg129,[0,21682,158227,332643,66249,-373261,-193968,-11572]⟩]⟩),
([5,4,1,7,2,0,3,6],⟨[-1,-4,-1],[2,4],[1],cg170,-1,624,0,1,[⟨6,cg129,[0,-3950,-7353,4241,6779,741,-458]⟩,⟨7,cg53,[0,1248,6440,-2564,-17584,9496,4796,-1832]⟩]⟩),
([5,4,1,7,2,0,6,3],⟨[-1,-4,-1],[2,4],[1],cg170,-1,3168,0,1,[⟨6,cg53,[0,3794,887,-11975,4795,3421,-922]⟩,⟨7,cg129,[0,-6336,-51200,-64880,54808,64988,6308,-3688]⟩]⟩),
([5,4,2,3,0,1,6,7],⟨[0,1],[1],[1],cg130,2,4,0,1,[⟨7,cg131,[0,2,3,-3,-2]⟩]⟩),
([5,4,2,3,0,1,7,6],⟨[0,1],[1],[1],cg130,2,16,0,1,[⟨6,cg131,[0,-8,-14,9,11,2]⟩,⟨7,cg212,[0,0,-2,-3,3,2]⟩]⟩),
([5,4,2,3,1,0,6,7],⟨[0,1],[1],[1],cg130,2,4,0,1,[⟨7,cg131,[0,2,3,-3,-2]⟩]⟩),
([5,4,2,3,1,0,7,6],⟨[0,1],[1],[1],cg130,2,2,0,1,[⟨5,cg5,[-2,-3,3,2]⟩]⟩),
([5,4,2,6,0,1,3,7],⟨[-1,-3,-1],[0,1],[1],cg212,-2,2,0,1,[⟨7,cg131,[0,-2,-3,3,2]⟩]⟩),
([5,4,2,6,0,1,7,3],⟨[-1,-3,-1],[0,1],[1],cg212,-2,2,0,2,[⟨7,cg130,[4,16,9,-29,-29,9,16,4]⟩]⟩),
([5,4,2,6,1,0,3,7],⟨[-1,-3,-1],[0,1],[1],cg212,-2,2,0,1,[⟨7,cg131,[0,-2,-3,3,2]⟩]⟩),
([5,4,2,6,1,0,7,3],⟨[-1,-3,-1],[0,1],[1],cg212,-2,2,0,2,[⟨7,cg130,[4,16,9,-29,-29,9,16,4]⟩]⟩),
([5,4,2,7,0,1,3,6],⟨[1],[0,1],[1],cg131,2,2,0,1,[⟨4,cg5,[-1,-1,2]⟩]⟩),
([5,4,2,7,0,1,6,3],⟨[1],[0,1],[1],cg131,2,4,0,1,[⟨7,cg130,[2,3,-3,-2]⟩]⟩),
([5,4,2,7,1,0,3,6],⟨[1],[0,1],[1],cg131,2,4,0,1,[⟨6,cg130,[0,-4,-8,3,7,2]⟩,⟨7,cg212,[0,0,-2,-3,3,2]⟩]⟩),
([5,4,2,7,1,0,6,3],⟨[1],[0,1],[1],cg131,2,4,0,1,[⟨7,cg130,[2,3,-3,-2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_696_ok : pair44_696.all (check m4 m4) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair44 : Batch := ⟨m4,m4,pair44_0 ++ pair44_24 ++ pair44_48 ++ pair44_72 ++ pair44_96 ++ pair44_120 ++ pair44_144 ++ pair44_168 ++ pair44_192 ++ pair44_216 ++ pair44_240 ++ pair44_264 ++ pair44_288 ++ pair44_312 ++ pair44_336 ++ pair44_360 ++ pair44_384 ++ pair44_408 ++ pair44_432 ++ pair44_456 ++ pair44_480 ++ pair44_504 ++ pair44_528 ++ pair44_552 ++ pair44_576 ++ pair44_600 ++ pair44_624 ++ pair44_648 ++ pair44_672 ++ pair44_696⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair44_ok : pair44.ok := join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (pair44_0_ok) pair44_24_ok) pair44_48_ok) pair44_72_ok) pair44_96_ok) pair44_120_ok) pair44_144_ok) pair44_168_ok) pair44_192_ok) pair44_216_ok) pair44_240_ok) pair44_264_ok) pair44_288_ok) pair44_312_ok) pair44_336_ok) pair44_360_ok) pair44_384_ok) pair44_408_ok) pair44_432_ok) pair44_456_ok) pair44_480_ok) pair44_504_ok) pair44_528_ok) pair44_552_ok) pair44_576_ok) pair44_600_ok) pair44_624_ok) pair44_648_ok) pair44_672_ok) pair44_696_ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def groups : List Batch := [pair33,pair44]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem checked : ∀ b ∈ groups, b.ok := by
  intro b hb
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl
  · exact pair33_ok
  · exact pair44_ok
end Circles.FreeFree
end

-- From exactFF.lean
section
-- Generated by exactFFBridge.py. Join checked arithmetic to every ordered
-- pair of representatives and every size-preserving permutation.
namespace Circles.FreeFree
open Lean.Grind Space Space.Retained Classify.Twelve

variable {K : Type} [Lean.Grind.Field K]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
def pairs : List (Tag × Tag) :=
  (marks true).flatMap fun a => (marks true).flatMap fun b =>
    if a.1.rank ∈ [1] ∧ b.1.rank ∈ [1] ∧
        a.1.key a.2 ≤ b.1.key b.2 ∧
        (a.1.sizes a.2).length = (b.1.sizes b.2).length then [(a,b)] else []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
def Batch.names (b : Batch) : Tag × Tag := (name b.A,name b.B)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem allPairs : groups.map Batch.names = pairs := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
def Entry.row (ab : Tag × Tag) (r : Entry) : MatchRow :=
  ⟨ab.1,ab.2,r.1,r.2.U,r.2.V,r.2.g⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
def Batch.send (b : Batch) (r : Entry) : Option MatchRow :=
  if r.2.g = [1] then none else some (Entry.row b.names r)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
def Batch.out (b : Batch) := b.rows.filterMap b.send

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
def selected (e : MatchRow) := decide (e.a.1.rank ∈ [1] ∧ e.b.1.rank ∈ [1])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem emitted : groups.flatMap Batch.out = ff.filter selected := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
def Full (b : Batch) :=
  b.rows.map Prod.fst =
    orders ((name b.A).1.sizes (name b.A).2) ((name b.B).1.sizes (name b.B).2)


set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem full33 : Full pair33 := by unfold Full; decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem full44 : Full pair44 := by unfold Full; decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem full : ∀ b ∈ groups, Correct b.A K ∧ Correct b.B K ∧ Full b := by
  intro b hb
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl
  · exact ⟨good3,good3,full33⟩
  · exact ⟨good4,good4,full44⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem freeLeft (m : Model) : m.rank ∈ [1] → m.free = true := by
  cases m <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem freeRight (m : Model) : m.rank ∈ [1] → m.free = true := by
  cases m <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem complete [Lean.Grind.IsCharP K 0] :
    ∀ {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} (H : T.Pairing),
      Reduction.Compatible H → T.ordered →
      T.left.m.rank ∈ [1] → T.right.m.rank ∈ [1] → Validated ff H := by
  intro P i j T H hc ho ha' hb'
  have hl := freeLeft T.left.m ha'
  have hr := freeRight T.right.m hb'
  let a : Tag := (T.left.m,T.left.root)
  let b : Tag := (T.right.m,T.right.root)
  have hs : H.sigma ∈ orders (a.1.sizes a.2) (b.1.sizes b.2) := H.order_mem
  have heq : (a.1.sizes a.2).length = (b.1.sizes b.2).length := by
    apply Classical.byContradiction
    intro ne
    simp [orders,ne] at hs
  have hp : (a,b) ∈ pairs := by
    apply List.mem_flatMap.mpr
    refine ⟨a,mark_mem hl T.left.mem,List.mem_flatMap.mpr ⟨b,mark_mem hr T.right.mem,?_⟩⟩
    rw [if_pos (show a.1.rank ∈ [1] ∧ b.1.rank ∈ [1] ∧ a.1.key a.2 ≤ b.1.key b.2 ∧ _ from ⟨ha',hb',ho,heq⟩)]
    exact List.mem_cons_self
  rw [← allPairs] at hp
  obtain ⟨g,hg,hname⟩ := List.mem_map.mp hp
  have ha : name g.A = a := congrArg Prod.fst hname
  have hb : name g.B = b := congrArg Prod.snd hname
  obtain ⟨hA,hB,hw⟩ := full (K:=K) g hg
  unfold Correct at hA hB
  unfold Full at hw
  rw [ha] at hA
  rw [hb] at hB
  rw [ha,hb] at hw
  rw [← hw] at hs
  obtain ⟨r,hrow,hsig⟩ := List.mem_map.mp hs
  have hcheck : r.2.ok g.A g.B r.1 = true :=
    Encoded.fullCheck_sound (List.all_eq_true.mp (checked g hg) r hrow)
  have hcon : consistent g.A g.B r.1 T.left.param T.right.param := by
    rw [hsig]
    exact to_consistent H hc hl hr hA hB
  obtain ⟨hv,hu,hz⟩ := Cert.sound hcon hcheck
  have hn : r.2.g ≠ [1] := by
    intro e
    rw [e] at hz
    simp only [ev] at hz
    grind
  refine ⟨Entry.row g.names r,?_,ha,hb,?_,hv,hu,hz⟩
  · have hmem : Entry.row g.names r ∈ ff.filter selected := by
      rw [← emitted]
      apply List.mem_flatMap.mpr
      refine ⟨g,hg,List.mem_filterMap.mpr ⟨r,hrow,?_⟩⟩
      exact if_neg hn
    exact (List.mem_filter.mp hmem).1
  · intro s
    change r.1[s.val]? = _
    rw [hsig]
    exact H.sigma_at s


end Circles.FreeFree
end

-- compatRing.lean
section
namespace Circles.P5
open Lean.Grind
abbrev Z := Int × Int × Int × Int × Int

def zero : Z := (0,0,0,0,0)
variable {K : Type} [Lean.Grind.Field K]

def eval (t : K) (p : Z) : K :=
  (@Int.cast K Lean.Grind.Ring.intCast p.1 : K) + t * ((@Int.cast K Lean.Grind.Ring.intCast p.2.1 : K) + t * ((@Int.cast K Lean.Grind.Ring.intCast p.2.2.1 : K) +
    t * ((@Int.cast K Lean.Grind.Ring.intCast p.2.2.2.1 : K) + t * (@Int.cast K Lean.Grind.Ring.intCast p.2.2.2.2 : K))))

def Valid (c : Z) (t : K) : Prop := t^5 = eval t c
end Circles.P5
end

-- compatPolys.lean
section
/- SPDX-License-Identifier: MIT
   Generated by compat_polys.py. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Circles.P5 Audit.Rows


set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.unit : Model → Int
  | .c18_5253 => 2
  | _ => 1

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
def Model.arg (m : Model) (t : K) := @Int.cast K Lean.Grind.Ring.intCast m.unit * t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.factor (m : Model) : K := (@Int.cast K Lean.Grind.Ring.intCast m.unit : K)^4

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
private theorem rows_c18_9772 (t : K) (i : V) : Model.represents K .c18_9772 t i := by
  rcases pivotCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,1,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t+1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t+1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t+1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (2,0,-2,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (2,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (2,4,2,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-2*t^2+2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(2*t^2+4*t+2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,2,1,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^2-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^2+2*t+1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1))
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
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact rows_c18_9772 t i
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_488.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_491.rank ∉ activeSlice) hact)

end Circles.Space.Retained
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
  ⟨44,37,[82925738,82925738,115025546,227373340,82925738,82925738,195273844,130950794,115025546,211323376,98850986,98850986,275527542,130950794,98850986,98850986,163176555,243424289,149280938,149280938,275527542,179101803,149280938,149280938,149406242,149406242,0,0,149406242,149406242,0,0],[[0,3,4,1,2,11,6,7,8,9,10,5],[0,3,4,1,2,11,6,7,10,9,8,5],[0,3,4,1,2,11,7,6,8,9,10,5],[0,3,4,1,2,11,7,6,10,9,8,5]]⟩,
  ⟨45,38,[82925738,82925738,120333962,0,82925738,82925738,0,136259210,120333962,0,98850986,98850986,0,136259210,98850986,98850986,184410219,0,149280938,149280938,0,168484971,149280938,149280938,149406242,149406242,0,0,149406242,149406242,0,0],[[0,1,2,3,4,11,8,10,7,9,6,5],[0,1,2,3,4,11,10,8,6,9,7,5],[0,1,4,3,2,5,8,10,7,9,6,11],[0,1,4,3,2,5,10,8,6,9,7,11],[0,3,2,1,4,5,8,10,7,9,6,11],[0,3,2,1,4,5,10,8,6,9,7,11],[0,3,4,1,2,11,8,10,6,9,7,5],[0,3,4,1,2,11,8,10,7,9,6,5],[0,3,4,1,2,11,10,8,6,9,7,5],[0,3,4,1,2,11,10,8,7,9,6,5]]⟩,
  ⟨46,39,[120084650,120084650,88483466,262256502,120084650,120084650,216631792,104408714,88483466,200582260,136009898,136009898,278053865,104408714,136009898,136009898,0,154963382,125893335,154963382,154838666,0,154838666,125893335,141818583,154963382,0,154963382,154838666,141818583,154838666,278053865],[[0,3,8,1,10,6,5,11,2,9,4,7],[0,3,8,1,10,6,11,5,4,9,2,7],[0,3,10,1,8,7,5,11,2,9,4,6]]⟩,
  ⟨47,40,[85579946,85579946,197928052,162801290,85579946,85579946,178726538,259223836,275527542,162801290,146626730,146626730,178726538,243173872,146626730,146626730,275527542,115400811,101505194,101505194,131326059,211573793,101505194,101505194,101630498,101630498,0,0,101630498,101630498,0,0],[[0,4,3,2,1,11,6,7,8,9,10,5],[0,4,3,2,1,11,6,7,10,9,8,5],[0,4,3,2,1,11,7,6,8,9,10,5],[0,4,3,2,1,11,7,6,10,9,8,5]]⟩,
  ⟨48,41,[85579946,85579946,0,184034954,85579946,85579946,168109706,0,0,184034954,146626730,146626730,168109706,0,146626730,146626730,0,120709227,101505194,101505194,136634475,0,101505194,101505194,101630498,101630498,0,0,101630498,101630498,0,0],[[0,2,1,4,3,11,8,10,6,9,7,5],[0,2,1,4,3,11,10,8,7,9,6,5],[0,2,3,4,1,5,8,10,6,9,7,11],[0,2,3,4,1,5,10,8,7,9,6,11],[0,4,1,2,3,5,8,10,6,9,7,11],[0,4,1,2,3,5,10,8,7,9,6,11],[0,4,3,2,1,11,8,10,6,9,7,5],[0,4,3,2,1,11,8,10,7,9,6,5],[0,4,3,2,1,11,10,8,6,9,7,5],[0,4,3,2,1,11,10,8,7,9,6,5]]⟩,
  ⟨49,42,[91137674,230406006,183785642,183785642,248482288,152184458,183785642,183785642,167860394,167860394,91137674,203236468,167860394,167860394,278053865,152184458,189594327,107187638,0,107187638,107062922,189594327,107062922,0,0,107187638,173669079,107187638,107062922,278053865,107062922,173669079],[[0,4,8,2,10,7,5,11,1,9,3,6],[0,4,8,2,10,7,11,5,3,9,1,6],[0,4,10,2,8,6,5,11,1,9,3,7]]⟩,
  ⟨50,43,[224594416,205768023,0,205768023,205643883,0,205643883,0,187311220,224594416,187311220,0,187311220,0,187311220,0,171385972,205768023,171385972,205768023,205643883,230027548,205643883,230027548,0,0,0,0,230027548,230027548,230027548,230027548],[[0,6,8,7,10,11,1,3,2,9,4,5],[0,6,8,7,10,5,3,1,4,9,2,11],[0,6,8,7,10,11,3,1,4,9,2,5],[0,6,10,7,8,11,1,3,4,9,2,5],[0,6,10,7,8,5,3,1,4,9,2,11],[0,6,10,7,8,11,3,1,4,9,2,5],[0,7,10,6,8,5,1,3,2,9,4,11],[0,7,10,6,8,5,1,3,4,9,2,11],[0,7,10,6,8,11,1,3,2,9,4,5],[0,7,10,6,8,11,1,3,4,9,2,5]]⟩,
  ⟨51,44,[139535476,208422231,139535476,208422231,208298091,261878044,208298091,261878044,0,0,0,0,261878044,261878044,261878044,261878044,256444912,208422231,0,208422231,208298091,0,208298091,0,123610228,256444912,123610228,0,123610228,0,123610228,0],[[0,6,10,7,8,5,2,4,1,9,3,11],[0,6,10,7,8,5,2,4,3,9,1,11],[0,6,10,7,8,11,2,4,1,9,3,5],[0,6,10,7,8,11,2,4,3,9,1,5],[0,7,8,6,10,11,2,4,1,9,3,5],[0,7,8,6,10,5,4,2,3,9,1,11],[0,7,8,6,10,11,4,2,3,9,1,5],[0,7,10,6,8,11,2,4,3,9,1,5],[0,7,10,6,8,5,4,2,3,9,1,11],[0,7,10,6,8,11,4,2,3,9,1,5]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem group0_ok : group0.all Group.check = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def group1 : List Group := [
  ⟨52,45,[125393066,125393066,216882209,88858731,125393066,125393066,104783979,262256502,155338071,0,125518370,125518370,0,155213931,125518370,125518370,277803292,88858731,141318314,141318314,104783979,205890676,141318314,141318314,141443618,141443618,155338071,277803292,141443618,141443618,0,155213931],[[0,8,3,10,1,6,5,11,4,9,2,7],[0,8,3,10,1,6,11,5,2,9,4,7],[0,10,3,8,1,7,11,5,2,9,4,6]]⟩,
  ⟨53,46,[248732705,91512939,189094058,189094058,152559723,230406006,189094058,189094058,189219362,189219362,107562327,0,189219362,189219362,0,107438187,173168810,173168810,277803292,91512939,173168810,173168810,152559723,208544884,107562327,277803292,173294114,173294114,0,107438187,173294114,173294114],[[0,8,4,10,2,7,5,11,3,9,1,6],[0,8,4,10,2,7,11,5,1,9,3,6],[0,10,4,8,2,6,11,5,1,9,3,7]]⟩,
  ⟨54,47,[205393334,0,205393334,0,224844833,205268618,0,205268618,205393334,230278121,205393334,230278121,176694388,205268618,176694388,205268618,192619636,0,192619636,0,192619636,224844833,192619636,0,230278121,230278121,230278121,230278121,0,0,0,0],[[0,8,6,10,7,5,1,3,4,9,2,11],[0,8,6,10,7,11,1,3,4,9,2,5],[0,8,6,10,7,11,3,1,2,9,4,5],[0,10,6,8,7,5,1,3,4,9,2,11],[0,10,6,8,7,11,1,3,4,9,2,5],[0,10,6,8,7,11,3,1,4,9,2,5],[0,10,7,8,6,5,3,1,2,9,4,11],[0,10,7,8,6,5,3,1,4,9,2,11],[0,10,7,8,6,11,3,1,2,9,4,5],[0,10,7,8,6,11,3,1,4,9,2,5]]⟩,
  ⟨55,48,[208047542,262128617,208047542,262128617,144843892,207922826,144843892,207922826,208047542,0,208047542,0,256695329,207922826,0,207922826,262128617,262128617,262128617,262128617,0,0,0,0,128918644,0,128918644,0,128918644,256695329,128918644,0],[[0,8,7,10,6,5,2,4,3,9,1,11],[0,8,7,10,6,11,2,4,3,9,1,5],[0,8,7,10,6,11,4,2,1,9,3,5],[0,10,6,8,7,5,4,2,1,9,3,11],[0,10,6,8,7,5,4,2,3,9,1,11],[0,10,6,8,7,11,4,2,1,9,3,5],[0,10,6,8,7,11,4,2,3,9,1,5],[0,10,7,8,6,5,2,4,3,9,1,11],[0,10,7,8,6,11,2,4,3,9,1,5],[0,10,7,8,6,11,4,2,3,9,1,5]]⟩,
  ⟨104,73,[2675389,2675389,18725209,18725209,2675389,2675389,34775917,0],[[0,1,2,6,7,8,3,4,5,9,10,11]]⟩,
  ⟨105,74,[18600637,18600637,2799961,2799961,18600637,18600637,34775917,0],[[0,2,1,7,6,8,4,3,5,9,10,11]]⟩,
  ⟨106,75,[5329597,5329597,82426201,82426201,5329597,5329597,98476909,0],[[1,0,2,6,8,7,3,5,4,9,10,11]]⟩,
  ⟨107,76,[82301629,82301629,5454169,5454169,82301629,82301629,98476909,0],[[1,2,0,8,6,7,5,3,4,9,10,11]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem group1_ok : group1.all Group.check = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def group2 : List Group := [
  ⟨108,77,[21254845,21254845,85080409,85080409,21254845,21254845,146252653,0],[[2,0,1,7,8,6,4,5,3,9,10,11]]⟩,
  ⟨109,78,[84955837,84955837,21379417,21379417,84955837,84955837,146252653,0],[[2,1,0,8,7,6,5,4,3,9,10,11]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem group2_ok : group2.all Group.check = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def groups : List Group := [group0,group1,group2].flatten
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def selectedIds : List Nat := [44,45,46,47,48,49,50,51,52,53,54,55,104,105,106,107,108,109]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def retained : List (Nat × MatchRow × List V) := groups.flatMap Group.rows
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem all_ok : groups.all Group.check = true := by
  unfold groups
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    Bool.true_and,group0_ok,group1_ok,group2_ok]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def leftRanks : List Nat := [1]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def rightRanks : List Nat := [1]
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
def D044 : Reduced := ⟨[([],[],[]),([],[1],[]),([0,0,-1],[0,0,-1],[-2,-4,-2]),([],[1],[2,4,2]),([0,0,-1],[0,0,-1],[0,4,10,8,2]),([0,0,-1],[1,2],[-2,-4,-2]),([0,0,1],[0,-1],[0,-2,-4,-2]),([0,0,1],[0,-1],[4,10,8,2]),([0,0,1],[0,1,2],[0,-2,-4,-2]),([1],[],[]),([0,0,1],[0,1,2],[4,10,8,2]),([0,0,-1],[1,2],[0,4,10,8,2])],[[],[],[-2,-4,-2],[2,4,2],[0,4,10,8,2],[-2,-4,-2],[0,-2,-4,-2],[4,10,8,2],[0,-2,-4,-2],[],[4,10,8,2],[0,4,10,8,2]],1,[]⟩
def D045 : Reduced := ⟨[([],[],[]),([],[1,4,4],[]),([0,0,-1,-4,-4],[0,0,-1,-4,-4],[-2,-12,-26,-24,-8]),([],[1,4,4],[2,4,2]),([0,0,-1,-4,-4],[0,0,-1,-4,-4],[0,-4,-14,-16,-6]),([0,0,-1,-4,-4],[1,6,12,8],[-2,-12,-26,-24,-8]),([0,0,1,2],[0,1,4,4],[0,2,4,2]),([0,0,1,2],[0,1,4,4],[4,14,16,6]),([0,0,1,2],[0,-1,-2],[0,2,4,2]),([1],[],[]),([0,0,1,2],[0,-1,-2],[4,14,16,6]),([0,0,-1,-4,-4],[1,6,12,8],[0,-4,-14,-16,-6])],[[],[],[-2,-12,-26,-24,-8],[2,12,26,24,8],[0,4,26,64,74,40,8],[-2,-12,-26,-24,-8],[0,-2,-8,-10,-4],[4,18,28,18,4],[0,-2,-8,-10,-4],[],[4,18,28,18,4],[0,4,26,64,74,40,8]],1,[]⟩
def D046 : Reduced := ⟨[([],[],[]),([],[-9],[]),([9],[9],[72]),([],[-9],[-8]),([9],[9],[40]),([9],[-27],[72]),([3],[9],[8]),([3],[9],[40]),([3],[-3],[8]),([1],[],[]),([3],[-3],[40]),([9],[-27],[40])],[[],[],[36],[12],[20],[36],[36],[180],[36],[],[180],[20]],3,[1,1]⟩
def D047 : Reduced := ⟨[([],[],[]),([],[1],[]),([-1,-2,-1],[-1,-2,-1],[0,0,-2]),([],[1],[0,0,2]),([-1,-2,-1],[-1,-2,-1],[0,0,-2,0,2]),([-1,-2,-1],[-1,-2],[0,0,-2]),([1,2,1],[1,1],[0,0,2,2]),([1,2,1],[1,1],[0,0,2,-2]),([-1,-2,-1],[-1,-3,-2],[0,0,-2,-2]),([1],[],[]),([-1,-2,-1],[-1,-3,-2],[0,0,-2,2]),([-1,-2,-1],[-1,-2],[0,0,-2,0,2])],[[],[0,0,-2],[],[0,0,-2,0,2],[0,0,2],[0,0,-2],[0,0,2,-2],[0,0,2,2],[0,0,-2,-2],[],[0,0,-2,2],[0,0,-2,0,2]],1,[]⟩
def D048 : Reduced := ⟨[([],[],[]),([],[1,4,4],[]),([-1,-6,-13,-12,-4],[-1,-6,-13,-12,-4],[0,0,-2,-8,-8]),([],[1,4,4],[0,0,2]),([-1,-6,-13,-12,-4],[-1,-6,-13,-12,-4],[0,0,-2,-8,-6]),([-1,-6,-13,-12,-4],[-1,-6,-12,-8],[0,0,-2,-8,-8]),([-1,-4,-5,-2],[-1,-5,-8,-4],[0,0,-2,-2]),([-1,-4,-5,-2],[-1,-5,-8,-4],[0,0,-2,-6]),([1,4,5,2],[1,3,2],[0,0,2,2]),([1],[],[]),([1,4,5,2],[1,3,2],[0,0,2,6]),([-1,-6,-13,-12,-4],[-1,-6,-12,-8],[0,0,-2,-8,-6])],[[],[0,0,-2,-8,-8],[],[0,0,-2,-8,-6,8,8],[0,0,2,8,8],[0,0,-2,-8,-8],[0,0,2,2,-4],[0,0,2,6,4],[0,0,-2,-6,-4],[],[0,0,-2,-2,4],[0,0,-2,-8,-6,8,8]],1,[]⟩
def D049 : Reduced := ⟨[([],[],[]),([],[9],[]),([-9],[-9],[-72]),([],[9],[8]),([-9],[-9],[-40]),([-9],[27],[-72]),([-3],[-9],[-8]),([-3],[-9],[-40]),([-3],[3],[-8]),([1],[],[]),([-3],[3],[-40]),([-9],[27],[-40])],[[],[36],[],[20],[12],[36],[180],[36],[36],[],[180],[20]],3,[2,1]⟩
def D050 : Reduced := ⟨[([],[],[]),([],[-1,-1],[]),([-1],[-1],[2]),([],[-1,-1],[-1]),([-1],[-1],[3,1]),([-1,-1],[-2,-2],[2,2]),([-1],[0,1],[2,1]),([-1],[0,1],[2,-1]),([-1],[-2,-1],[2,1]),([1],[],[]),([-1],[-2,-1],[2,-1]),([-1,-1],[-2,-2],[1,2])],[[],[2,1],[4,3],[],[4,2],[0,2],[],[2,2],[2,1],[],[4,3],[1,2]],2,[2,2,1]⟩
def D051 : Reduced := ⟨[([],[],[]),([],[-1,-1],[]),([-1],[-1],[2]),([],[-1,-1],[1]),([-1],[-1],[1,-1]),([-1,-1],[-2,-2],[2,2]),([-1],[-2,-1],[0,-1]),([-1],[-2,-1],[4,1]),([-1],[0,1],[0,-1]),([1],[],[]),([-1],[0,1],[4,1]),([-1,-1],[-2,-2],[3,2])],[[],[2,1],[4,3],[],[4,2],[0,2],[],[2,2],[2,1],[],[4,3],[1,2]],2,[2,2,1]⟩
def D052 : Reduced := ⟨[([],[],[]),([],[-9],[]),([54],[54],[27]),([],[-9],[-2]),([54],[54],[24]),([36],[27],[18]),([54],[81],[18]),([54],[81],[36]),([54],[27],[18]),([1],[],[]),([54],[27],[36]),([36],[27],[16])],[[],[6],[12],[8],[8],[],[4],[8],[],[],[4],[4]],3,[1,1]⟩
def D053 : Reduced := ⟨[([],[],[]),([],[9],[]),([-54],[-54],[-27]),([],[9],[2]),([-54],[-54],[-24]),([-36],[-27],[-18]),([-54],[-81],[-18]),([-54],[-81],[-36]),([-54],[-27],[-18]),([1],[],[]),([-54],[-27],[-36]),([-36],[-27],[-16])],[[],[12],[6],[8],[8],[],[8],[4],[],[],[4],[4]],3,[2,1]⟩
def D054 : Reduced := ⟨[([],[],[]),([],[1,1],[]),([-1,-1],[-1,-1],[2,2]),([],[1,1],[-1]),([-1,-1],[-1,-1],[3,2]),([-1,-1],[-2,-2],[2,2]),([-1,-1],[0,-1],[2,1]),([-1,-1],[0,-1],[2,3]),([-1,-1],[-2,-1],[2,1]),([1],[],[]),([-1,-1],[-2,-1],[2,3]),([-1,-1],[-2,-2],[3,2])],[[],[0,-1],[2,1],[2],[2],[],[0,-1],[2,1],[],[],[2],[1]],2,[2,2,1]⟩
def D055 : Reduced := ⟨[([],[],[]),([],[1,1],[]),([-1,-1],[-1,-1],[2,2]),([],[1,1],[1]),([-1,-1],[-1,-1],[1,2]),([-1,-1],[-2,-2],[2,2]),([-1,-1],[-2,-1],[0,1]),([-1,-1],[-2,-1],[4,3]),([-1,-1],[0,-1],[0,1]),([1],[],[]),([-1,-1],[0,-1],[4,3]),([-1,-1],[-2,-2],[1,2])],[[],[0,-1],[2,1],[2],[2],[],[0,-1],[2,1],[],[],[2],[1]],2,[2,2,1]⟩
def D104 : Reduced := ⟨[([1],[],[]),([],[1],[]),([0,2,4],[0,0,4,2],[1]),([0,0,-2,-4],[0,-4,-2],[]),([0,0,4,10,4],[0,0,-4,-2],[-1]),([0,0,-2,-4],[0,4,10,4],[0,-1]),([0,0,-2,-4],[0,-4,-2],[1]),([0,0,4,10,4],[0,0,-4,-2],[0,1]),([0,0,-2,-4],[0,4,10,4],[1]),([],[],[]),([0,4,10,4],[0,4,10,4],[1]),([0,0,-4,-10,-4],[-4,-10,-4],[1])],[[],[],[1],[],[-1],[0,-1],[1],[0,1],[1],[],[1],[1]],1,[]⟩
def D105 : Reduced := ⟨[([1],[],[]),([],[1],[]),([2,8,10,4],[2,4,0,-4,-2],[1,1]),([2,10,18,14,4],[2,2,-2,-2],[]),([2,8,8,-4,-10,-4],[2,4,0,-4,-2],[1,1]),([2,10,18,14,4],[2,6,2,-6,-4],[1,2,1]),([2,10,18,14,4],[2,2,-2,-2],[1,1]),([2,8,8,-4,-10,-4],[2,4,0,-4,-2],[1,2,1]),([2,10,18,14,4],[2,6,2,-6,-4],[1,1]),([],[],[]),([2,6,2,-6,-4],[2,6,2,-6,-4],[1,1]),([2,8,8,-4,-10,-4],[2,4,-2,-4],[1,1])],[[],[0,1],[],[0,1],[],[0,1,1],[0,1,1],[0,1],[0,1],[],[0,1],[0,1]],1,[]⟩
def D106 : Reduced := ⟨[([1],[],[]),([],[1],[]),([0,0,4,2],[0,2,4],[0,0,0,0,1]),([0,-4,-2],[0,0,-2,-4],[]),([0,4,10,4],[0,0,-2,-4],[0,0,0,0,0,-1]),([0,0,-4,-2],[0,0,4,10,4],[0,0,0,0,-1]),([0,-4,-2],[0,0,-2,-4],[0,0,0,0,1]),([0,4,10,4],[0,0,-2,-4],[0,0,0,0,1]),([0,0,-4,-2],[0,0,4,10,4],[0,0,0,0,0,1]),([],[],[]),([0,4,10,4],[0,4,10,4],[0,0,0,0,1]),([-4,-10,-4],[0,0,-4,-10,-4],[0,0,0,0,1])],[[],[],[1],[],[-1],[0,-1],[1],[0,1],[1],[],[1],[1]],1,[]⟩
def D107 : Reduced := ⟨[([1],[],[]),([],[1],[]),([0,0,4,10,8,2],[0,-2,-4,0,4,2],[0,0,0,0,1,1]),([0,4,14,18,10,2],[0,0,-2,-2,2,2],[]),([0,-4,-10,-4,8,8,2],[0,0,-2,-4,0,4,2],[0,0,0,0,0,1,1]),([0,0,4,14,18,10,2],[0,0,-4,-6,2,6,2],[0,0,0,0,1,2,1]),([0,4,14,18,10,2],[0,0,-2,-2,2,2],[0,0,0,0,1,1]),([0,-4,-10,-4,8,8,2],[0,0,-2,-4,0,4,2],[0,0,0,0,1,2,1]),([0,0,4,14,18,10,2],[0,0,-4,-6,2,6,2],[0,0,0,0,0,1,1]),([],[],[]),([0,-4,-6,2,6,2],[0,-4,-6,2,6,2],[0,0,0,0,1,1]),([-4,-10,-4,8,8,2],[0,0,-4,-2,4,2],[0,0,0,0,1,1])],[[1],[],[],[0,1],[1,1],[],[1,1],[0,1],[1],[],[1],[1]],1,[]⟩
def D108 : Reduced := ⟨[([1],[],[]),([],[1],[]),([2,4,0,-4,-2],[2,8,10,4],[1,5,10,10,5,1]),([2,2,-2,-2],[2,10,18,14,4],[]),([2,6,2,-6,-4],[2,10,18,14,4],[1,6,15,20,15,6,1]),([2,4,0,-4,-2],[2,8,8,-4,-10,-4],[1,5,10,10,5,1]),([2,2,-2,-2],[2,10,18,14,4],[1,5,10,10,5,1]),([2,6,2,-6,-4],[2,10,18,14,4],[1,5,10,10,5,1]),([2,4,0,-4,-2],[2,8,8,-4,-10,-4],[1,6,15,20,15,6,1]),([],[],[]),([2,6,2,-6,-4],[2,6,2,-6,-4],[1,5,10,10,5,1]),([2,4,-2,-4],[2,8,8,-4,-10,-4],[1,5,10,10,5,1])],[[],[0,1],[],[0,1],[],[0,1,1],[0,1,1],[0,1],[0,1],[],[0,1],[0,1]],1,[]⟩
def D109 : Reduced := ⟨[([1],[],[]),([],[1],[]),([0,-2,-4,0,4,2],[0,0,4,10,8,2],[1,5,10,10,5,1]),([0,0,-2,-2,2,2],[0,4,14,18,10,2],[]),([0,0,-4,-6,2,6,2],[0,0,4,14,18,10,2],[1,6,15,20,15,6,1]),([0,0,-2,-4,0,4,2],[0,-4,-10,-4,8,8,2],[0,1,5,10,10,5,1]),([0,0,-2,-2,2,2],[0,4,14,18,10,2],[1,5,10,10,5,1]),([0,0,-4,-6,2,6,2],[0,0,4,14,18,10,2],[0,1,5,10,10,5,1]),([0,0,-2,-4,0,4,2],[0,-4,-10,-4,8,8,2],[1,6,15,20,15,6,1]),([],[],[]),([0,-4,-6,2,6,2],[0,-4,-6,2,6,2],[1,5,10,10,5,1]),([0,0,-4,-2,4,2],[-4,-10,-4,8,8,2],[1,5,10,10,5,1])],[[1],[],[],[0,1],[1,1],[],[1,1],[0,1],[1],[],[1],[1]],1,[]⟩
set_option maxRecDepth 4096 in
def coordinates : List Reduced := [D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D045,D046,D047,D048,D049,D050,D051,D052,D053,D054,D055,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D044,D104,D105,D106,D107,D108,D109]
def atIndex (n : Nat) := coordinates[n]?.getD D044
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

def base : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639936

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
def sample0 : List Nat := [44, 45, 46, 47, 48, 49, 50, 51]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem sample0_ok : sample0.all quick = true := by decide +kernel
def sample8 : List Nat := [52, 53, 54, 55, 104, 105, 106, 107]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem sample8_ok : sample8.all quick = true := by decide +kernel
def sample16 : List Nat := [108, 109]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem sample16_ok : sample16.all quick = true := by decide +kernel
set_option maxRecDepth 16384 in
theorem numerical : (Space.Retained.Sync.selectedIds).all quick = true := by
  rw [show Space.Retained.Sync.selectedIds = ((sample0 ++ sample8) ++ sample16) from by decide +kernel]
  exact appendAll (appendAll (sample0_ok) sample8_ok) sample16_ok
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
  (Sync.retained.filter (fun u => (atIndex u.1).fixed)).length == 52 &&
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
  private theorem z0 : tail (batches Sync.group0) 54 = true := by decide +kernel
  private theorem h0_50 : part (batches Sync.group0) 50 4 = true := by decide +kernel
  private theorem h0_45 : part (batches Sync.group0) 45 5 = true := by decide +kernel
  private theorem h0_40 : part (batches Sync.group0) 40 5 = true := by decide +kernel
  private theorem h0_35 : part (batches Sync.group0) 35 5 = true := by decide +kernel
  private theorem h0_30 : part (batches Sync.group0) 30 5 = true := by decide +kernel
  private theorem h0_25 : part (batches Sync.group0) 25 5 = true := by decide +kernel
  private theorem h0_20 : part (batches Sync.group0) 20 5 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem h0_15 : part (batches Sync.group0) 15 5 = true := by decide +kernel
  private theorem h0_10 : part (batches Sync.group0) 10 5 = true := by decide +kernel
  private theorem h0_5 : part (batches Sync.group0) 5 5 = true := by decide +kernel
  private theorem h0_0 : part (batches Sync.group0) 0 5 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem chunk0 : (batches Sync.group0).all (fastCheck 51) = true :=
  tail_zero (glue h0_0 (glue h0_5 (glue h0_10 (glue h0_15 (glue h0_20 (glue h0_25 (glue h0_30 (glue h0_35 (glue h0_40 (glue h0_45 (glue h0_50 z0)))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem z1 : tail (batches Sync.group1) 30 = true := by decide +kernel
  private theorem h1_25 : part (batches Sync.group1) 25 5 = true := by decide +kernel
  private theorem h1_20 : part (batches Sync.group1) 20 5 = true := by decide +kernel
  private theorem h1_15 : part (batches Sync.group1) 15 5 = true := by decide +kernel
  private theorem h1_10 : part (batches Sync.group1) 10 5 = true := by decide +kernel
  private theorem h1_5 : part (batches Sync.group1) 5 5 = true := by decide +kernel
  private theorem h1_0 : part (batches Sync.group1) 0 5 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem chunk1 : (batches Sync.group1).all (fastCheck 51) = true :=
  tail_zero (glue h1_0 (glue h1_5 (glue h1_10 (glue h1_15 (glue h1_20 (glue h1_25 z1))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem z2 : tail (batches Sync.group2) 2 = true := by decide +kernel
  private theorem h2_0 : part (batches Sync.group2) 0 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem chunk2 : (batches Sync.group2).all (fastCheck 51) = true :=
  tail_zero (glue h2_0 z2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem verifiedKernel : census 51 = true := by
  rw [census,Bool.and_eq_true]
  constructor
  · decide +kernel
  rw [← fastCheck_eq]
  exact (combine chunk0 (combine chunk1 (combine (L:=[]) chunk2 (show (batches ([] : List (List Sync.Group)).flatten).all (fastCheck 51) = true from rfl))))
end Circles.Space.Coarse

namespace Circles.Space.Buckets
open Lean.Grind Classify.Twelve Retained TwoCenters
variable {α : Type} (plus minus times : α → α → α)
variable {K : Type} [Lean.Grind.Field K]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem detAt_eval (ϕ : α → K) (Q : Idx → Vec α)
    (ha : ∀ x y, ϕ (plus x y) = ϕ x + ϕ y)
    (hs : ∀ x y, ϕ (minus x y) = ϕ x - ϕ y)
    (hm : ∀ x y, ϕ (times x y) = ϕ x * ϕ y)
    (q : Block Idx) :
    zeroRow (fun u => Reduced.vect ϕ (Q u)) q ↔
      ϕ (detAt plus minus times Q q) = 0 := by
  simp only [zeroRow,Reduced.vect,d4,dot4,normal,d3,d2,
    dropA,dropB,dropX,dropY,detAt,bracket,minor,ha,hs,hm]
  grind

end Circles.Space.Buckets

namespace Circles.P5
def leading (p : Z) : Nat × Int :=
  if p.2.2.2.2 != 0 then (4,p.2.2.2.2)
  else if p.2.2.2.1 != 0 then (3,p.2.2.2.1)
  else if p.2.2.1 != 0 then (2,p.2.2.1)
  else if p.2.1 != 0 then (1,p.2.1)
  else (0,p.1)

end Circles.P5

namespace Circles.Space.Buckets.Free
open Lean.Grind Retained FreeFree
def quoAux (a : Int) (ds : Z) : Nat → Z → Z
  | 0, _ => []
  | _+1, [] => []
  | k+1, b::p =>
    let c := b/a
    c :: quoAux a ds k (sub p (scale c ds))

def quot (p d : Z) : Z :=
  if d == [0,1] then p.tail else
    match d with
    | [] => []
    | a::ds => quoAux a ds (p.length+1-d.length) p

def factors : List Z :=
  [[0,1],[1,1],[1,2],[1,1,1],[1,2,2],[2,1],[2,2,1],[-1,1]]

def known (bad : Z) := factors.filter (fun d => FreeFree.same bad (mul d (quot bad d)))
def constNz : Z → Bool
  | [a] => a != 0
  | _ => false
variable {K : Type} [Lean.Grind.Field K] {p q d bad : Z} {t : K}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem known_sound (hb : ev bad t ≠ 0) : ∀ d ∈ known bad, ev d t ≠ 0 := by
  intro d hd
  have h := (List.mem_filter.mp hd).2
  rw [eval_same h t,eval_mul] at hb
  grind
variable [Lean.Grind.IsCharP K 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem const_false (hp : ev p t = 0) : constNz p = false := by
  cases p with
  | nil => rfl
  | cons a p =>
    cases p with
    | cons b p => rfl
    | nil =>
      have hn : (@Int.cast K Lean.Grind.Ring.intCast a) = 0 := by
        rw [ev,ev] at hp
        grind
      simp [Lean.Grind.IsCharP.intCast_eq_zero_iff 0] at hn
      simp [constNz,hn]

end Circles.Space.Buckets.Free

/- SPDX-License-Identifier: MIT
   A hint skips a prefix of the current classes. Every actual insertion
   still checks every earlier element of that class. A bad hint can only
   lead to a larger number of classes or a different valid cover. -/
namespace Circles.Space.Buckets
variable {α : Type} (test : α → α → Bool)

def place (q : α) : Nat → List (List α) → List (List α)
  | _, [] => [[q]]
  | n, L :: B =>
    if n == 0 && L.all (test q) then (q::L)::B
    else L :: place q (n-1) B

def guided : List α → List Nat → List (List α)
  | [], _ => []
  | q :: qs, hints => place test q (hints.headD 0) (guided qs hints.tail)

theorem has_place (q r : α) (n : Nat) (B : List (List α)) :
    has (place test q n B) r ↔ r = q ∨ has B r := by
  induction B generalizing n with
  | nil => simp [place,has]
  | cons L B ih =>
    rw [place]
    split
    · simp [has,_root_.or_assoc]
    · have hc (D : List (List α)) : has (L::D) r ↔ r ∈ L ∨ has D r := by
        simp [has]
      rw [hc,hc,ih]
      exact or_left_comm

theorem has_guided (q : α) (L : List α) (hints : List Nat) :
    has (guided test L hints) q ↔ q ∈ L := by
  induction L generalizing hints with
  | nil => simp [guided,has]
  | cons r L ih => rw [guided,has_place,ih,List.mem_cons]

theorem place_ok (q : α) (n : Nat) (B : List (List α))
    (h : ∀ L ∈ B, L.Pairwise (fun u v => test u v = true)) :
    ∀ L ∈ place test q n B, L.Pairwise (fun u v => test u v = true) := by
  induction B generalizing n with
  | nil => simp [place]
  | cons L B ih =>
    have hh := h L List.mem_cons_self
    have ht : ∀ M ∈ B, M.Pairwise (fun u v => test u v = true) :=
      fun M hM => h M (List.mem_cons_of_mem _ hM)
    rw [place]
    split
    · rename_i he
      intro M hM
      rcases List.mem_cons.mp hM with rfl|hm
      · exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp he).2,hh⟩
      · exact ht _ hm
    · intro M hM
      rcases List.mem_cons.mp hM with rfl|hm
      · exact hh
      · exact ih _ ht M hm

theorem guided_ok (L : List α) (hints : List Nat) :
    ∀ B ∈ guided test L hints, B.Pairwise (fun u v => test u v = true) := by
  induction L generalizing hints with
  | nil => simp [guided]
  | cons r L ih => rw [guided]; exact place_ok test r _ _ (ih _)

end Circles.Space.Buckets
namespace Circles.Space.Buckets
variable {α : Type} (test : α → α → Bool)
variable {K : Type} [Lean.Grind.Field K] (P : Idx → Vec K)
theorem guided_bound (hints : List Nat) (R : Block Idx → Prop) (L : List α)
    (block : α → Block Idx)
    (cover : ∀ q, ordered q → R q → zeroRow P q → ∃ u ∈ L, block u = q)
    (sep : ∀ u ∈ L, ∀ v ∈ L, test u v = true → apart P (block u) (block v)) :
    count (fun r => R (row r) ∧ Events.single near (fun s => zeroRow P (row s)) r)
      ≤ (guided test L hints).length := by
  have h := bound P R ((guided test L hints).map (List.map block))
  rw [List.length_map] at h
  apply h
  · intro q ho hr hz
    obtain ⟨u,hu,eq⟩ := cover q ho hr hz
    obtain ⟨M,hM,hm⟩ := (has_guided test u L hints).mpr hu
    exact ⟨M.map block,List.mem_map_of_mem hM,List.mem_map.mpr ⟨u,hm,eq⟩⟩
  · intro M hM
    obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hM
    have all (u : α) (hu : u ∈ N) : u ∈ L := (has_guided test u L hints).mp ⟨N,hN,hu⟩
    rw [List.pairwise_map]
    exact (guided_ok test L hints N hN).imp_of_mem fun hu hv htest =>
      sep _ (all _ hu) _ (all _ hv) htest


end Circles.Space.Buckets


namespace Circles.Space.Buckets.Pack
open Lean.Grind Classify.Twelve Retained TwoCenters FreeFree

def base : Nat := 18446744073709551616

def mass : Z → Nat
  | [] => 0
  | a::p => a.natAbs + mass p

def val : Z → Int
  | [] => 0
  | a::p => a + (base : Int)*val p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem val_add (p q : Z) : val (add p q) = val p + val q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,val]
    | cons b q => rw [add,val,val,val,ih]; grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem val_scale (a : Int) (p : Z) : val (scale a p) = a*val p := by
  induction p with
  | nil => simp [scale,val]
  | cons b p ih =>
    change val ((a*b)::scale a p) = _
    rw [val,ih,val]
    grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem mass_scale (a : Int) (p : Z) : mass (scale a p) = a.natAbs*mass p := by
  induction p with
  | nil => simp [scale,mass]
  | cons b p ih =>
    change mass ((a*b)::scale a p) = _
    rw [mass,ih,mass,Int.natAbs_mul,Nat.mul_add]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem val_sub (p q : Z) : val (sub p q) = val p - val q := by
  rw [sub,val_add,val_scale]
  grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem mass_sub (p q : Z) : mass (sub p q) ≤ mass p + mass q := by
  have h := mass_add p (scale (-1) q)
  simpa [sub,mass_scale] using h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem val_mul (p q : Z) : val (mul p q) = val p * val q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih => rw [mul,val_add,val_scale,val,val,ih]; grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem mass_mul (p q : Z) : mass (mul p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [mul,mass]
  | cons a p ih =>
    rw [mul,mass,Nat.add_mul]
    apply Nat.le_trans (mass_add _ _)
    rw [mass_scale,mass]
    omega

variable {K : Type} [Lean.Grind.Field K] {p q : Z}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem exact_zero (h : val p = 0) (hb : mass p < base) (t : K) : ev p t = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [val] at h
    rw [mass] at hb
    have h0 : val p = 0 := by unfold base at *; omega
    have h1 : a = 0 := by rw [h0] at h; simpa using h
    rw [ev,h1,ih h0 (by omega)]
    grind

abbrev Point := Int × Nat

def pack (p : Z) : Point := (val p,mass p)

def plus (a b : Point) : Point := (a.1+b.1,a.2+b.2)
def minus (a b : Point) : Point := (a.1-b.1,a.2+b.2)
def times (a b : Point) : Point := (a.1*b.1,a.2*b.2)
def Fits (x : Point) (p : Z) := val p = x.1 ∧ mass p ≤ x.2

variable {x y : Point}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem packed (p : Z) : Fits (pack p) p := ⟨rfl,Nat.le_refl _⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem Fits.plus (ha : Fits x p) (hb : Fits y q) : Fits (Pack.plus x y) (add p q) :=
  ⟨by rw [val_add,ha.1,hb.1];rfl, Nat.le_trans (mass_add p q) (Nat.add_le_add ha.2 hb.2)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem Fits.minus (ha : Fits x p) (hb : Fits y q) : Fits (Pack.minus x y) (sub p q) :=
  ⟨by rw [val_sub,ha.1,hb.1];rfl, Nat.le_trans (mass_sub p q) (Nat.add_le_add ha.2 hb.2)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem Fits.times (ha : Fits x p) (hb : Fits y q) : Fits (Pack.times x y) (mul p q) :=
  ⟨by rw [val_mul,ha.1,hb.1];rfl, Nat.le_trans (mass_mul p q) (Nat.mul_le_mul ha.2 hb.2)⟩

def matchAt (x y : Point) : Bool := x.1 == y.1 && decide (x.2 + y.2 < base)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem equal (hx : Fits x p) (hy : Fits y q) (h : matchAt x y = true) (t : K) :
    ev p t = ev q t := by
  simp only [matchAt,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at h
  have hz := exact_zero (p:=sub p q)
    (by rw [val_sub,hx.1,hy.1,h.1]; grind)
    (Nat.lt_of_le_of_lt (hx.minus hy).2 h.2) t
  rw [eval_sub] at hz
  grind

def det (Q : Idx → Vec Z) (q : Block Idx) : Point :=
  detAt plus minus times (fun u => Reduced.vect pack (Q u)) q

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem detFits (Q : Idx → Vec Z) (q : Block Idx) :
    Fits (det Q q) (detAt add sub mul Q q) := by
  unfold det detAt bracket minor Reduced.vect
  dsimp only
  repeat' first | apply Fits.plus | apply Fits.minus | apply Fits.times | exact packed _

end Circles.Space.Buckets.Pack
namespace Circles.Space.Buckets.Pack
open Lean.Grind Classify.Twelve Retained TwoCenters FreeFree
abbrev Cert := List Z × Z
abbrev Row := Block Idx × Cert

def prod : List Z → Z → Z
  | [],p => p
  | d::ds,p => mul d (prod ds p)

def compact : List Z → Z → Point
  | [],p => pack p
  | d::ds,p => times (pack d) (compact ds p)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem compact_ok (ds : List Z) (p : Z) : Fits (compact ds p) (prod ds p) := by
  induction ds with
  | nil => exact packed _
  | cons d ds ih => exact (packed d).times ih

def accept (D : Reduced) (f : V → V) (ds : List Z) (r : Row) : Bool :=
  r.2.1.all ds.contains && matchAt (det (D.rows f) r.1) (compact r.2.1 r.2.2)

def active (l : List Row) : List Row := l.filter fun r => !Free.constNz r.2.2
def good (D : Reduced) (f : V → V) (bad : Z) (R : Block Idx → Bool)
    (l : List Row) : Bool :=
  let ds := Free.known bad
  ((l.map Prod.fst) == ((rows 13).filter R)) && l.all (accept D f ds)

variable {K : Type} [Lean.Grind.Field K] {p bad : Z} {t : K} {D : Reduced} {f : V → V}
    {R : Block Idx → Bool} {P : Idx → Vec K} {l : List Row}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem prod_zero {ds : List Z} (hb : ev bad t ≠ 0)
    (hd : ds.all (Free.known bad).contains = true)
    (hp : ev (prod ds p) t = 0) : ev p t = 0 := by
  induction ds with
  | nil => exact hp
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff] at hd
    have hn := Free.known_sound hb d (List.contains_iff_mem.mp hd.1)
    rw [prod,eval_mul] at hp
    apply ih hd.2
    grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem row_zero {r : Row} (hg : good D f bad R l = true) (hb : ev bad (D.arg t) ≠ 0)
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out t f) q)
    (hr : r ∈ l) (h : zeroRow P r.1) : ev r.2.2 (D.arg t) = 0 := by
  simp only [good,Bool.and_eq_true_iff,beq_iff_eq] at hg
  have hm : r.1 ∈ l.map Prod.fst := List.mem_map_of_mem hr
  rw [hg.1] at hm
  have hx := hz _ (List.mem_filter.mp hm).2 h
  have hz0 := (detAt_eval add sub mul (fun p => ev p (D.arg t)) (D.rows f)
    (fun a b => eval_add a b _) (fun a b => eval_sub a b _) (fun a b => eval_mul a b _) r.1).mp hx
  have he := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hg.2 r hr)
  exact prod_zero hb he.1 ((equal (detFits _ _) (compact_ok _ _) he.2 _).symm.trans hz0)

end Circles.Space.Buckets.Pack

namespace Circles.Space.Buckets.Pack
open Lean.Grind Classify.Twelve Retained TwoCenters

def drop (p q : P5.Z) : P5.Z :=
  (q.1*p.2.1-p.1*q.2.1,q.1*p.2.2.1-p.1*q.2.2.1,
   q.1*p.2.2.2.1-p.1*q.2.2.2.1,q.1*p.2.2.2.2-p.1*q.2.2.2.2,0)

def test (p q : P5.Z) : Nat → Bool
  | 0 => false
  | n+1 =>
    if p.1 == 0 && q.1 == 0 then false
    else if p.1 != 0 && p.2 == (0,0,0,0) then true
    else if q.1 != 0 && q.2 == (0,0,0,0) then true
    else if p == P5.zero || q == P5.zero then false
    else if p.1 == 0 || (q.1 != 0 && decide ((P5.leading q).1 ≤ (P5.leading p).1)) then
      test (drop p q) q n
    else test p (drop q p) n

def cop5 (p q : FreeFree.Z) : Bool :=
  p.length ≤ 5 && q.length ≤ 5 && test (Reduced.take5 p) (Reduced.take5 q) 9

def apart5 (u v : Row) : Bool := touch u.1 v.1 || cop5 u.2.2 v.2.2

def budget5 (l : List Row) (hints : List Nat) : Nat := (guided apart5 (active l) hints).length

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {t : K} {p q : P5.Z}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem drop_zero (hn : t ≠ 0) (hp : P5.eval t p = 0) (hq : P5.eval t q = 0) :
    P5.eval t (drop p q) = 0 := by
  have h : t*P5.eval t (drop p q) =
      (@Int.cast K Lean.Grind.Ring.intCast q.1)*P5.eval t p - (@Int.cast K Lean.Grind.Ring.intCast p.1)*P5.eval t q := by
    simp only [P5.eval,drop]
    grind
  grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem impossible (hp : P5.eval t p = 0) (hz : (p.1 != 0 && p.2 == (0,0,0,0)) = true) : False := by
  obtain ⟨a,b,c,d,e⟩ := p
  simp at hz
  obtain ⟨ha,rfl,rfl,rfl,rfl⟩ := hz
  have hx : (@Int.cast K Lean.Grind.Ring.intCast a) ≠ 0 := by simpa [Lean.Grind.IsCharP.intCast_eq_zero_iff 0] using ha
  simp only [P5.eval] at hp
  grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem test_sound (hp : P5.eval t p = 0) (hq : P5.eval t q = 0) (n : Nat) : test p q n = false := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [test]
    split
    · rfl
    rename_i h
    have hn : t ≠ 0 := by
      intro ht
      subst t
      have hx : (@Int.cast K Lean.Grind.Ring.intCast p.1) = 0 := by simp only [P5.eval] at hp; grind
      have hy : (@Int.cast K Lean.Grind.Ring.intCast q.1) = 0 := by simp only [P5.eval] at hq; grind
      simp [Lean.Grind.IsCharP.intCast_eq_zero_iff 0] at hx hy
      simp [hx,hy] at h
    split
    · rename_i he; exact (impossible hp he).elim
    split
    · rename_i he; exact (impossible hq he).elim
    split
    · rfl
    split
    · exact ih (drop_zero hn hp hq) hq
    · exact ih hp (drop_zero hn hq hp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
omit [Lean.Grind.IsCharP K 0] in
theorem take5 {u : FreeFree.Z} (hu : u.length ≤ 5) :
    P5.eval t (Reduced.take5 u) = ev u t := by
  match u with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
    simp [Reduced.take5,P5.eval,ev] <;> grind
  | _::_::_::_::_::_::_ => simp at hu

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem cop5_sound {u v : FreeFree.Z} (hp : ev u t = 0) (hq : ev v t = 0)
    (h : cop5 u v = true) : False := by
  simp only [cop5,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  have e := test_sound ((take5 h.1.1).trans hp) ((take5 h.1.2).trans hq) 9
  exact Bool.noConfusion (e.symm.trans h.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem bound5 (hints : List Nat) {D : Reduced} {f : V → V} {R : Block Idx → Bool}
    {P : Idx → Vec K} {l : List Row} {bad : FreeFree.Z}
    (hg : good D f bad R l = true) (hb : ev bad (D.arg t) ≠ 0)
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out t f) q) :
    count (fun i => R (row i) = true ∧ Events.single near (fun j => zeroRow P (row j)) i)
      ≤ budget5 l hints := by
  apply guided_bound apart5 P hints (fun q => R q = true) (active l) Prod.fst
  · intro q ho hr hq
    have he := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hg).1
    have h : q ∈ (rows 13).filter R := List.mem_filter.mpr ⟨(rows_mem _).mpr ho,hr⟩
    rw [← he] at h
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp h
    refine ⟨r,List.mem_filter.mpr ⟨hm,?_⟩,rfl⟩
    change (!Free.constNz r.2.2) = true
    rw [Free.const_false (row_zero hg hb hz hm hq)]
    rfl
  · intro u hu v hv hh
    cases Bool.or_eq_true_iff.mp hh with
    | inl ht => exact Or.inl (touch_sound ht)
    | inr hc =>
      right
      intro h
      exact cop5_sound (row_zero hg hb hz (List.mem_filter.mp hu).1 h.1)
        (row_zero hg hb hz (List.mem_filter.mp hv).1 h.2) hc

end Circles.Space.Buckets.Pack
namespace Circles.Space.Buckets.Pack
open Lean.Grind Classify.Twelve Retained TwoCenters

abbrev Entry := Nat × MatchRow × List V

def verify (D : Reduced) (a b : Model × V) (s : List V) (l : List Row) (hints : List Nat) : Bool :=
  D.k == 1 && b.1.free &&
  good D (Sync.value s) b.1.bad (fastRemain a.1 b.1 a.2 (Sync.value s)) l &&
  decide (a.1.level + b.1.level + budget5 l hints ≤ 53 + a.1.joint a.2)

def Checked (x : Entry) : Prop :=
  ∃ l hints, verify (atIndex x.1) x.2.1.a x.2.1.b x.2.2 l hints = true

def selected : List Entry := Sync.retained.filter (fun u => !(atIndex u.1).fixed)
def Replayed : Prop := ∀ x ∈ selected, Checked x

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem insert {x : Entry} {l : List Entry} (h : Checked x)
    (hl : ∀ z ∈ l, Checked z) : ∀ z ∈ x::l, Checked z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hm
  · exact h
  · exact hl _ hm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem empty : ∀ z ∈ ([] : List Entry), Checked z := by simp

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checkedFreeKernel {i : Nat} {e : MatchRow} {s : List V} {P : Idx → Vec K} {y : K}
    (verified : Replayed) (h : (i,e,s) ∈ Sync.retained)
    (hf : (atIndex i).fixed = false)
    (ha : e.b.1.admissible y)
    (hz : ∀ q, eligible e s q = true → zeroRow P q →
      zeroRow ((atIndex i).out y (Sync.value s)) q) :
    e.a.1.level + e.b.1.level +
      count (fun r => eligible e s (row r) = true ∧
        Events.single near (fun j => zeroRow P (row j)) r) ≤ 53 + e.a.1.joint e.a.2 := by
  obtain ⟨l,hints,hl⟩ := verified (i,e,s) (List.mem_filter.mpr ⟨h,by simpa using hf⟩)
  simp only [verify,Bool.and_eq_true_iff,beq_iff_eq,fastRemain_eq,decide_eq_true_eq] at hl
  obtain ⟨⟨⟨hk,he⟩,hg⟩,hn⟩ := hl
  have hb : ev e.b.1.bad ((atIndex i).arg y) ≠ 0 := by
    have hy : (atIndex i).arg y = y := by
      rw [Reduced.arg,hk]
      grind
    rw [hy]
    exact Model.free_bad_ne he ha
  exact Nat.le_trans (Nat.add_le_add_left (bound5 hints hg hb hz) _) hn

end Circles.Space.Buckets.Pack
namespace Circles.Space.Buckets.Pack
open Classify.Twelve Retained TwoCenters FreeFree
def p0 : List Z := []
def p1 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p2 : List Z := [[1,1],[1,1],[1,1],[1,1]]
def p3 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p4 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p5 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p6 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1]]
def p7 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1]]
def p8 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1]]
def p9 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p10 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p11 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p12 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p13 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p14 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1]]
def p15 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1]]
def p16 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p17 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[2,1]]
def p18 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p19 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1]]
def p20 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p21 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p22 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1]]
def p23 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p24 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p25 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1]]
def p26 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p27 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p28 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1]]
def p29 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1]]
def p30 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1]]
def p31 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1]]
def p32 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p33 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p34 : Z := []
def p35 : Z := [-4,8]
def p36 : Z := [12,8]
def p37 : Z := [-4,8,8]
def p38 : Z := [12]
def p39 : Z := [-8]
def p40 : Z := [-8,-8,-8]
def p41 : Z := [8,-8,-8]
def p42 : Z := [-16]
def p43 : Z := [4,-8]
def p44 : Z := [-12,-8]
def p45 : Z := [4,-8,-8]
def p46 : Z := [-12]
def p47 : Z := [8,-4]
def p48 : Z := [4]
def p49 : Z := [8,0,-4]
def p50 : Z := [-8,4]
def p51 : Z := [16]
def p52 : Z := [16,-8]
def p53 : Z := [-16,-12]
def p54 : Z := [-4]
def p55 : Z := [16,4,-8]
def p56 : Z := [-8,0,4]
def p57 : Z := [8]
def p58 : Z := [16,24]
def p59 : Z := [8,8,-8]
def p60 : Z := [12,4]
def p61 : Z := [-4,8,4]
def p62 : Z := [4,-12]
def p63 : Z := [-24,-8]
def p64 : Z := [-12,-4]
def p65 : Z := [4,-20,-8]
def p66 : Z := [4,-8,-4]
def p67 : Z := [8,24]
def p68 : Z := [-8,-24,-8]
def p69 : Z := [8,8,8]
def p70 : Z := [-16,8]
def p71 : Z := [-16,-24]
def p72 : Z := [-8,-8,8]
def p73 : Z := [24,8]
def p74 : Z := [-8,-24]
def p75 : Z := [8,24,8]
def p76 : Z := [12,-4]
def p77 : Z := [-16,-4]
def p78 : Z := [16,-4,-4]
def p79 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p80 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1]]
def p81 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p82 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p83 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p84 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p85 : Z := [-8,4,8]
def p86 : Z := [8,-4,-8]
def p87 : Z := [16,0,-8]
def p88 : Z := [-16,0,8]
def p89 : Z := [-16,8,16]
def p90 : Z := [-8,8,8]
def p91 : Z := [-4,12,8]
def p92 : Z := [4,-12,-8]
def p93 : Z := [8,-16,-8]
def p94 : Z := [-8,24,16]
def p95 : Z := [-8,16,8]
def p96 : Z := [-16,16,16]
def p97 : Z := [16,16,16]
def p98 : Z := [16,16,-16]
def p99 : Z := [8,0,8]
def p100 : Z := [-16,-48,-16]
def p101 : Z := [-16,-16,-8]
def p102 : Z := [64]
def p103 : Z := [16,-32]
def p104 : Z := [-8,0,-8]
def p105 : Z := [-16,-16,16]
def p106 : Z := [48,32]
def p107 : Z := [16,16,8]
def p108 : Z := [16,48,16]
def p109 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p110 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p111 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1]]
def p112 : Z := [-16,-16,8]
def p113 : Z := [-8,-32,-8]
def p114 : Z := [16,16,-8]
def p115 : Z := [8,32,8]
def p116 : Z := [16,8,8]
def p117 : Z := [-8,-16,8]
def p118 : Z := [-8,-4,-4]
def p119 : Z := [-16,-32,-8]
def p120 : Z := [-64]
def p121 : Z := [-16,-16,-16]
def p122 : Z := [-48]
def p123 : Z := [-16,-8,-8]
def p124 : Z := [16,-16,-16]
def p125 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1]]
def p126 : Z := [32]
def p127 : Z := [-32]
def p128 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p129 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p130 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p131 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p132 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p133 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p134 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p135 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p136 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p137 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p138 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p139 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p140 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p141 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p142 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p143 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p144 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p145 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p146 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p147 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p148 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p149 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p150 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p151 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p152 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p153 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p154 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p155 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p156 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p157 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p158 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p159 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p160 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p161 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p162 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p163 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p164 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p165 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p166 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p167 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p168 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p169 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p170 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p171 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p172 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p173 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p174 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p175 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p176 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p177 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p178 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p179 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p180 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p181 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p182 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p183 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p184 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p185 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p186 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p187 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p188 : Z := [-4,-12]
def p189 : Z := [-4,-20]
def p190 : Z := [24]
def p191 : Z := [-4,12]
def p192 : Z := [4,12]
def p193 : Z := [4,8,12]
def p194 : Z := [8,12]
def p195 : Z := [16,20]
def p196 : Z := [-8,-12]
def p197 : Z := [-8,-16,-12]
def p198 : Z := [-24]
def p199 : Z := [8,16,-8]
def p200 : Z := [12,20]
def p201 : Z := [8,-16]
def p202 : Z := [-16,-32,-32]
def p203 : Z := [16,32,-32]
def p204 : Z := [8,24,32]
def p205 : Z := [16,64,32]
def p206 : Z := [-16,0,32]
def p207 : Z := [-8,-16,-24]
def p208 : Z := [-8,0,24]
def p209 : Z := [16,24,16]
def p210 : Z := [16,32,24]
def p211 : Z := [-16,-64,-32]
def p212 : Z := [16,0,-32]
def p213 : Z := [24,32]
def p214 : Z := [16,32,32]
def p215 : Z := [16,48,48]
def p216 : Z := [48,96,32]
def p217 : Z := [8,16,24]
def p218 : Z := [8,24,24]
def p219 : Z := [16,48,24]
def p220 : Z := [-16,-20,-12]
def p221 : Z := [-8,8,24]
def p222 : Z := [8,28,36]
def p223 : Z := [-16,-64]
def p224 : Z := [-16,-80,-80]
def p225 : Z := [-48,-32]
def p226 : Z := [16,88,112,24]
def p227 : Z := [16,40]
def p228 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p229 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p230 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p231 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p232 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p233 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p234 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p235 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p236 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p237 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p238 : Z := [4,20]
def p239 : Z := [-8,-8,-16]
def p240 : Z := [8,32]
def p241 : Z := [-16,-32,32]
def p242 : Z := [8,20]
def p243 : Z := [24,16]
def p244 : Z := [16,12]
def p245 : Z := [-48,-96,-32]
def p246 : Z := [16,40,32]
def p247 : Z := [-16,-32,-24]
def p248 : Z := [-8,-4,-12]
def p249 : Z := [8,40,24]
def p250 : Z := [16,44,36]
def p251 : Z := [-16,-48,-48]
def p252 : Z := [48,64]
def p253 : Z := [16,80,80]
def p254 : Z := [-16,32]
def p255 : Z := [16,64,40,-24]
def p256 : Z := [-24,-40]
def p257 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p258 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p259 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p260 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p261 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p262 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p263 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p264 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[2,1]]
def p265 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[-1,1]]
def p266 : Z := [-4,-8,-12]
def p267 : Z := [12,16]
def p268 : Z := [-4,-8,-16]
def p269 : Z := [-4,-12,-16]
def p270 : Z := [-4,-12,-24]
def p271 : Z := [4,8,8]
def p272 : Z := [-4,-16]
def p273 : Z := [4,16]
def p274 : Z := [-8,-32,-16]
def p275 : Z := [4,24,16]
def p276 : Z := [-8,-40,-16]
def p277 : Z := [8,32,16]
def p278 : Z := [8,48,24]
def p279 : Z := [12,44,24]
def p280 : Z := [8,8,16]
def p281 : Z := [-8,-16,-16]
def p282 : Z := [-4,8,16]
def p283 : Z := [-8,-32,-40]
def p284 : Z := [8,16,16]
def p285 : Z := [-8,-32]
def p286 : Z := [16,64,96,32]
def p287 : Z := [-16,-64,-32,32]
def p288 : Z := [-16,-64,-64,-32]
def p289 : Z := [-8,-40,-64,-48]
def p290 : Z := [16,0,-64,-32]
def p291 : Z := [-16,-88,-128,-48]
def p292 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p293 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[-1,1]]
def p294 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[2,1]]
def p295 : Z := [-12,-20]
def p296 : Z := [-4,-4,-16]
def p297 : Z := [4,4,8]
def p298 : Z := [-12,-16]
def p299 : Z := [-8,16]
def p300 : Z := [8,0,-24]
def p301 : Z := [-8,0,16]
def p302 : Z := [8,0,-16]
def p303 : Z := [-8,16,40]
def p304 : Z := [8,-8,-32]
def p305 : Z := [-8,4,24]
def p306 : Z := [-24,-32]
def p307 : Z := [-16,-32,0,32]
def p308 : Z := [16,96,128,32]
def p309 : Z := [16,32,-32,-32]
def p310 : Z := [8,24,-16,-48]
def p311 : Z := [-16,-32,-32,-32]
def p312 : Z := [-16,-56,-80,-48]
def p313 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p314 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p315 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p316 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p317 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p318 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p319 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p320 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p321 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p322 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p323 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p324 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p325 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p326 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p327 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p328 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p329 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p330 : Z := [-8,-20]
def p331 : Z := [12,24,16]
def p332 : Z := [-16,-28,-16]
def p333 : Z := [-8,-12,-8]
def p334 : Z := [-4,-8,-8]
def p335 : Z := [-16,-40,-32]
def p336 : Z := [4,-8,-16]
def p337 : Z := [-24,-16]
def p338 : Z := [-16,-48,-24]
def p339 : Z := [-4,-24,-16]
def p340 : Z := [-16,-64,-40]
def p341 : Z := [-16,-56,-32]
def p342 : Z := [-12,-44,-24]
def p343 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p344 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p345 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p346 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p347 : Z := [-16,-20]
def p348 : Z := [-8,-20,-16]
def p349 : Z := [16,36,24]
def p350 : Z := [16,8,-16]
def p351 : Z := [-16,0,24]
def p352 : Z := [8,-4,-24]
def p353 : Z := [-16,-24,-16]
def p354 : Z := [16,48,40]
def p355 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p356 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p357 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p358 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p359 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p360 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p361 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p362 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p363 : Z := [8,16,12]
def p364 : Z := [-16,-40,-40,-24]
def p365 : Z := [-8,-40,-24]
def p366 : Z := [-8,-24,-24]
def p367 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p368 : Z := [8,-8,-24]
def p369 : Z := [-8,-32,-32,-24]
def p370 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p371 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2]]
def p372 : List Z := [[0,1],[0,1],[0,1],[0,1]]
def p373 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1]]
def p374 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2]]
def p375 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1]]
def p376 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1]]
def p377 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2]]
def p378 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1]]
def p379 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1]]
def p380 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[-1,1]]
def p381 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1]]
def p382 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1]]
def p383 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1]]
def p384 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2]]
def p385 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[2,1],[-1,1]]
def p386 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1]]
def p387 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1]]
def p388 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[-1,1]]
def p389 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[2,1]]
def p390 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2]]
def p391 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[-1,1]]
def p392 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1]]
def p393 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[2,1]]
def p394 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1]]
def p395 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1]]
def p396 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1]]
def p397 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1]]
def p398 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1]]
def p399 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1]]
def p400 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[-1,1]]
def p401 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2]]
def p402 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[2,1]]
def p403 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[-1,1]]
def p404 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1]]
def p405 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[2,1]]
def p406 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2]]
def p407 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2]]
def p408 : Z := [-4,20,8]
def p409 : Z := [-16,-4,8]
def p410 : Z := [16,32,8]
def p411 : Z := [8,4,4]
def p412 : Z := [-16,4,4]
def p413 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1]]
def p414 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1]]
def p415 : Z := [8,-24,-16]
def p416 : Z := [16,-8,-16]
def p417 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[2,1]]
def p418 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[2,1]]
def p419 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[-1,1]]
def p420 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[-1,1]]
def p421 : Z := [16,4]
def p422 : Z := [-12,4]
def p423 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p424 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p425 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p426 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p427 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p428 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p429 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2]]
def p430 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p431 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2]]
def p432 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p433 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p434 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p435 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2]]
def p436 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[2,1]]
def p437 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p438 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p439 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p440 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p441 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2]]
def p442 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p443 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p444 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p445 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p446 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p447 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p448 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2]]
def p449 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p450 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p451 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2]]
def p452 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p453 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p454 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p455 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p456 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p457 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p458 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p459 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p460 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p461 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p462 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p463 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p464 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2]]
def p465 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p466 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p467 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2]]
def p468 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2]]
def p469 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[-1,1]]
def p470 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p471 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p472 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p473 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2]]
def p474 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p475 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p476 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p477 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2]]
def p478 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[2,1]]
def p479 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2]]
def p480 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2]]
def p481 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2]]
def p482 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2]]
def p483 : Z := [8,4,12]
def p484 : Z := [-16,-44,-36]
def p485 : Z := [-16,-64,-40,24]
def p486 : Z := [24,40]
def p487 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2]]
def p488 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p489 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p490 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p491 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p492 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p493 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p494 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p495 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[-1,1]]
def p496 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p497 : Z := [16,20,12]
def p498 : Z := [-8,-28,-36]
def p499 : Z := [-16,-88,-112,-24]
def p500 : Z := [-16,-40]
def p501 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p502 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p503 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p504 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[-1,1]]
def p505 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p506 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p507 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2]]
def p508 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[-1,1]]
def p509 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[2,1]]
def p510 : Z := [-12,-24,-16]
def p511 : Z := [8,20,16]
def p512 : Z := [-16,-36,-24]
def p513 : Z := [16,0,-24]
def p514 : Z := [-16,-48,-40]
def p515 : Z := [16,32,32,32]
def p516 : Z := [16,56,80,48]
def p517 : Z := [-16,-32,32,32]
def p518 : Z := [-8,-24,16,48]
def p519 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p520 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[2,1]]
def p521 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[-1,1]]
def p522 : Z := [16,28,16]
def p523 : Z := [8,12,8]
def p524 : Z := [16,64,40]
def p525 : Z := [16,56,32]
def p526 : Z := [-16,0,64,32]
def p527 : Z := [16,88,128,48]
def p528 : Z := [16,64,64,32]
def p529 : Z := [8,40,64,48]
def p530 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p531 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2]]
def p532 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p533 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p534 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p535 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2]]
def p536 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p537 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p538 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[-1,1]]
def p539 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2]]
def p540 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p541 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p542 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2]]
def p543 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[2,1]]
def p544 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2]]
def p545 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p546 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p547 : Z := [4,8,16]
def p548 : Z := [4,4,16]
def p549 : Z := [-4,-4,-8]
def p550 : Z := [-8,-24,-32]
def p551 : Z := [8,-16,-40]
def p552 : Z := [-8,8,32]
def p553 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p554 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p555 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2]]
def p556 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2],[1,2],[-1,1]]
def p557 : Z := [4,12,16]
def p558 : Z := [4,12,24]
def p559 : Z := [-8,-48,-24]
def p560 : Z := [8,32,40]
def p561 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[1,2],[2,1]]
def p562 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p563 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,2],[1,2],[1,2],[2,1]]
def p564 : Z := [8,32,32,24]
def p565 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2]]
def p566 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p567 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[2,1]]
def p568 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[1,2],[1,2],[-1,1]]
def p569 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[1,2]]
def p570 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[1,2]]
def p571 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2]]
def p572 : Z := [16,40,40,24]
def p573 : List Z := [[1,1],[-1,1]]
def p574 : List Z := [[0,1],[1,1],[2,1],[2,1]]
def p575 : List Z := [[0,1],[2,1],[2,1]]
def p576 : List Z := [[0,1],[1,1],[1,1],[2,1],[2,1]]
def p577 : List Z := [[0,1],[2,1]]
def p578 : List Z := [[2,1]]
def p579 : List Z := [[0,1],[1,1],[1,2],[2,1]]
def p580 : List Z := [[1,1],[1,2],[2,1]]
def p581 : List Z := [[0,1],[1,1],[1,1],[2,1],[-1,1]]
def p582 : List Z := [[0,1],[1,1],[1,1],[2,1]]
def p583 : List Z := [[1,1],[1,1],[2,1]]
def p584 : List Z := [[1,1],[1,1],[1,2],[2,1]]
def p585 : List Z := [[0,1],[1,1],[1,2],[1,2]]
def p586 : List Z := [[0,1],[1,2],[1,2]]
def p587 : List Z := [[0,1],[1,1],[1,1],[1,2],[1,2]]
def p588 : List Z := [[0,1],[0,1],[1,2],[1,2]]
def p589 : List Z := [[0,1],[0,1],[1,1],[1,2],[1,2]]
def p590 : List Z := [[0,1],[1,2]]
def p591 : List Z := [[0,1],[0,1],[0,1],[1,2]]
def p592 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,2],[-1,1]]
def p593 : List Z := [[0,1],[1,1],[1,1],[1,2]]
def p594 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,2]]
def p595 : List Z := [[0,1],[1,1],[1,1],[1,2],[2,1]]
def p596 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[2,1]]
def p597 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[2,1]]
def p598 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,2],[2,1],[2,1]]
def p599 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[2,1],[2,1]]
def p600 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p601 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p602 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p603 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p604 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,2],[2,1]]
def p605 : List Z := [[0,1],[0,1],[1,1],[1,2],[2,1]]
def p606 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[2,1]]
def p607 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p608 : List Z := [[0,1],[1,1],[1,2],[2,1],[-1,1]]
def p609 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,2],[2,1],[2,1]]
def p610 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p611 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p612 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[2,1]]
def p613 : Z := [1]
def p614 : Z := [-1]
def p615 : Z := [2]
def p616 : Z := [-2]
def p617 : Z := [-6,-4]
def p618 : Z := [2,-4]
def p619 : Z := [4,6]
def p620 : Z := [4,-2]
def p621 : List Z := [[0,1],[0,1],[1,1],[2,1]]
def p622 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[-1,1],[-1,1]]
def p623 : List Z := [[0,1],[1,1],[1,1],[1,1],[-1,1],[-1,1]]
def p624 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[-1,1],[-1,1]]
def p625 : List Z := [[0,1],[1,1],[1,1],[1,1],[-1,1]]
def p626 : List Z := [[0,1],[1,1],[1,1],[-1,1]]
def p627 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p628 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p629 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[-1,1]]
def p630 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[-1,1]]
def p631 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[-1,1]]
def p632 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p633 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p634 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p635 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p636 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p637 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,2]]
def p638 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p639 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2]]
def p640 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p641 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p642 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[-1,1]]
def p643 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[-1,1]]
def p644 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1],[-1,1]]
def p645 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1],[-1,1]]
def p646 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p647 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p648 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p649 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p650 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p651 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p652 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p653 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p654 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p655 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p656 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1],[-1,1]]
def p657 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p658 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p659 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[-1,1]]
def p660 : Z := [-2,4]
def p661 : Z := [6,4]
def p662 : Z := [-2,-6]
def p663 : Z := [6,2]
def p664 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[-1,1]]
def p665 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2]]
def p666 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,2]]
def p667 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[2,1]]
def p668 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[-1,1]]
def p669 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[2,1]]
def p670 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[2,1],[2,1]]
def p671 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[2,1],[2,1]]
def p672 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[2,1],[2,1]]
def p673 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[2,1]]
def p674 : List Z := [[0,1],[0,1],[0,1],[0,1],[2,1]]
def p675 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[2,1]]
def p676 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[2,1],[-1,1]]
def p677 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[2,1]]
def p678 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[2,1]]
def p679 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[2,1]]
def p680 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[2,1],[2,1]]
def p681 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[2,1],[2,1]]
def p682 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[1,2],[2,1]]
def p683 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[2,1]]
def p684 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p685 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p686 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p687 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[2,1]]
def p688 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[2,1]]
def p689 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,2],[2,1]]
def p690 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p691 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,2],[2,1],[-1,1]]
def p692 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[2,1],[2,1]]
def p693 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p694 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p695 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[1,2],[2,1]]
def p696 : Z := [-4,-6]
def p697 : Z := [-4,2]
def p698 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,2]]
def p699 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[-1,1],[-1,1]]
def p700 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[-1,1],[-1,1]]
def p701 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[-1,1]]
def p702 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p703 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p704 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[2,1],[2,1]]
def p705 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[2,1],[2,1]]
def p706 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[2,1]]
def p707 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1]]
def p708 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p709 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[2,1],[-1,1]]
def p710 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1],[-1,1]]
def p711 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p712 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p713 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p714 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p715 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p716 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p717 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p718 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[2,1],[-1,1]]
def p719 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1],[-1,1]]
def p720 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1],[-1,1]]
def p721 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[2,1],[2,1],[-1,1]]
def p722 : Z := [-6,-2]
def p723 : Z := [2,6]
def p724 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p725 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2]]
def p726 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p727 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p728 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p729 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p730 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p731 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p732 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1],[-1,1]]
def p733 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1],[-1,1]]
def p734 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1],[-1,1]]
def p735 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1]]
def p736 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p737 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p738 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1]]
def p739 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[-1,1]]
def p740 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1],[-1,1]]
def p741 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1],[-1,1]]
def p742 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[-1,1]]
def p743 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[-1,1]]
def p744 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p745 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p746 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p747 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p748 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p749 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p750 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p751 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p752 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p753 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p754 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1],[-1,1]]
def p755 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p756 : List Z := [[0,1],[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[-1,1]]
def p757 : List Z := [[0,1],[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[1,2],[-1,1]]
def p758 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,2]]
def p759 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[2,1]]
def p760 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[2,1]]
def p761 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1]]
def p762 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p763 : List Z := [[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p764 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1]]
def p765 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p766 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1],[-1,1]]
def p767 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[2,1],[-1,1]]
def p768 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p769 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p770 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p771 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,2],[2,1],[-1,1]]
def p772 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p773 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p774 : List Z := [[0,1],[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p775 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1]]
def p776 : List Z := [[0,1],[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1],[-1,1]]
def p777 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[2,1],[-1,1]]
def p778 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[2,1],[-1,1]]
def p779 : List Z := [[0,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[1,1],[2,1],[-1,1],[-1,1]]
namespace C020
def hints : List Nat := [19,19,19,21,19,19,17,17,17,19,19,21,15,21,15,14,13,13,21,21,21,21,13,15,14,20,14,7,13,7,17,19,19,16,11,10,11,10,16,11,8,16,16,10,8,18,11,6,10,7,8,7,17,16,16,15,14,5,5,14,7,13,12,11,6,5,5,10,5,9,8,6,7,6,6,5,4,3,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,4,1,2,11,6,7,8,9,10,5])))
    [(p0,p34),(p1,p35),(p1,p36),(p2,p37),(p1,p38),(p3,p35),(p3,p36),(p4,p37),(p3,p38),(p5,p39),(p6,p40),(p4,p41),(p3,p42),(p1,p43),(p1,p44),(p2,p45),(p1,p46),(p1,p47),(p7,p48),(p2,p49),(p1,p50),(p0,p34),(p1,p51),(p1,p52),(p1,p50),(p7,p39),(p2,p53),(p8,p36),(p1,p51),(p7,p54),(p2,p55),(p2,p56),(p1,p47),(p9,p57),(p10,p48),(p5,p57),(p11,p54),(p12,p39),(p0,p34),(p3,p47),(p0,p34),(p13,p48),(p12,p57),(p14,p48),(p15,p54),(p4,p49),(p3,p50),(p3,p52),(p13,p57),(p16,p57),(p9,p58),(p17,p59),(p3,p43),(p3,p44),(p4,p45),(p3,p46),(p9,p57),(p10,p48),(p5,p57),(p11,p54),(p18,p60),(p19,p48),(p20,p61),(p18,p60),(p0,p34),(p21,p42),(p22,p39),(p23,p62),(p21,p63),(p18,p64),(p24,p35),(p21,p51),(p19,p54),(p23,p65),(p20,p66),(p18,p64),(p18,p57),(p0,p34),(p24,p48),(p0,p34),(p18,p60),(p18,p57),(p19,p48),(p25,p48),(p20,p61),(p18,p60),(p3,p39),(p21,p63),(p26,p57),(p27,p67),(p28,p68),(p4,p41),(p3,p42),(p5,p57),(p6,p69),(p3,p70),(p3,p47),(p9,p71),(p14,p48),(p17,p72),(p4,p49),(p3,p50),(p12,p57),(p0,p34),(p13,p39),(p0,p34),(p13,p54),(p16,p39),(p12,p39),(p15,p48),(p21,p73),(p18,p60),(p27,p74),(p19,p48),(p28,p75),(p20,p61),(p18,p60),(p18,p39),(p3,p57),(p0,p34),(p24,p54),(p0,p34),(p26,p39),(p18,p39),(p25,p54),(p21,p51),(p23,p57),(p21,p51),(p27,p51),(p21,p42),(p22,p39),(p29,p57),(p23,p76),(p18,p52),(p21,p42),(p30,p39),(p31,p39),(p20,p77),(p21,p63),(p32,p51),(p33,p78),(p0,p34),(p0,p34),(p21,p51),(p0,p34),(p23,p57),(p21,p51),(p0,p34),(p21,p42),(p29,p57),(p0,p34),(p21,p42),(p31,p39)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (44,atPair 44,[0,3,4,1,2,11,6,7,8,9,10,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D044 (.c18_9772,0) (.c18_9772,0) [0,3,4,1,2,11,6,7,8,9,10,5] data hints = true
  decide +kernel

end C020


namespace C021
def hints : List Nat := [21,21,21,21,8,19,16,15,18,18,8,19,21,20,20,20,13,11,10,10,10,20,8,19,14,16,13,5,4,13,19,10,18,17,17,17,14,11,15,11,9,16,9,17,9,7,7,7,16,9,5,4,15,3,7,15,12,12,12,14,13,12,4,11,10,2,6,9,5,4,8,7,2,6,3,1,1,5,4,1,6,6,5,4,3,1,0,3,2,2,1,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,4,1,2,11,6,7,10,9,8,5])))
    [(p0,p34),(p1,p35),(p1,p36),(p1,p48),(p2,p37),(p3,p35),(p3,p36),(p3,p48),(p4,p37),(p5,p39),(p6,p41),(p0,p34),(p4,p41),(p1,p43),(p1,p44),(p2,p45),(p1,p54),(p1,p47),(p79,p48),(p2,p49),(p79,p48),(p0,p34),(p1,p51),(p1,p50),(p2,p53),(p2,p85),(p0,p34),(p79,p54),(p2,p86),(p2,p56),(p79,p54),(p9,p57),(p9,p41),(p9,p41),(p15,p36),(p9,p39),(p80,p43),(p12,p39),(p9,p57),(p3,p47),(p9,p57),(p13,p48),(p12,p57),(p81,p48),(p4,p47),(p4,p49),(p81,p48),(p9,p87),(p6,p88),(p6,p89),(p82,p90),(p12,p57),(p3,p43),(p3,p44),(p4,p45),(p3,p54),(p9,p57),(p9,p41),(p9,p41),(p80,p35),(p9,p57),(p15,p44),(p18,p60),(p83,p48),(p20,p61),(p83,p48),(p0,p34),(p21,p42),(p23,p62),(p18,p64),(p23,p91),(p0,p34),(p83,p54),(p23,p92),(p20,p66),(p83,p54),(p18,p57),(p27,p57),(p24,p48),(p27,p57),(p18,p60),(p18,p57),(p83,p48),(p23,p60),(p20,p61),(p83,p48),(p13,p93),(p27,p93),(p13,p94),(p20,p90),(p18,p57),(p4,p41),(p0,p34),(p5,p57),(p6,p41),(p9,p88),(p3,p47),(p12,p57),(p81,p48),(p82,p90),(p4,p49),(p81,p48),(p12,p57),(p9,p39),(p6,p88),(p13,p54),(p9,p39),(p6,p89),(p4,p47),(p12,p57),(p27,p95),(p18,p60),(p18,p57),(p83,p48),(p20,p90),(p20,p61),(p83,p48),(p18,p39),(p13,p93),(p24,p54),(p27,p39),(p27,p39),(p13,p94),(p23,p60),(p18,p57),(p3,p96),(p23,p57),(p3,p97),(p27,p51),(p3,p98),(p27,p59),(p13,p99),(p23,p76),(p27,p59),(p3,p100),(p27,p68),(p84,p101),(p20,p77),(p27,p68),(p0,p34),(p13,p51),(p81,p102),(p3,p97),(p13,p51),(p23,p57),(p3,p96),(p13,p103),(p13,p104),(p3,p105),(p13,p106),(p84,p107),(p3,p108)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (44,atPair 44,[0,3,4,1,2,11,6,7,10,9,8,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D044 (.c18_9772,0) (.c18_9772,0) [0,3,4,1,2,11,6,7,10,9,8,5] data hints = true
  decide +kernel

end C021


namespace C022
def hints : List Nat := [19,19,19,13,20,19,12,12,12,21,17,11,20,17,8,10,6,20,3,8,1,17,20,19,14,15,16,10,16,18,17,13,16,13,15,16,3,14,15,14,13,9,11,7,6,11,12,3,11,0,10,10,9,9,3,8,0,7,5,4,5,7,7,6,5,2,4,1,4,5,4,3,1,0,2,2,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,4,1,2,11,7,6,8,9,10,5])))
    [(p0,p34),(p109,p48),(p109,p48),(p2,p37),(p1,p38),(p110,p48),(p110,p48),(p4,p37),(p3,p38),(p5,p39),(p6,p40),(p4,p41),(p3,p42),(p109,p54),(p109,p54),(p2,p45),(p1,p46),(p79,p54),(p7,p48),(p2,p49),(p1,p50),(p0,p34),(p0,p34),(p79,p48),(p8,p36),(p1,p51),(p7,p54),(p2,p55),(p2,p56),(p1,p47),(p5,p39),(p13,p46),(p9,p40),(p9,p40),(p10,p48),(p5,p57),(p11,p54),(p12,p39),(p4,p47),(p9,p39),(p9,p39),(p81,p54),(p12,p57),(p14,p48),(p15,p54),(p4,p49),(p3,p50),(p6,p112),(p9,p101),(p16,p57),(p9,p58),(p17,p59),(p110,p54),(p110,p54),(p4,p45),(p3,p46),(p5,p57),(p9,p40),(p13,p46),(p9,p40),(p10,p48),(p5,p57),(p11,p54),(p83,p48),(p19,p48),(p20,p61),(p18,p60),(p0,p34),(p0,p34),(p83,p54),(p24,p35),(p21,p51),(p19,p54),(p23,p65),(p20,p66),(p18,p64),(p18,p57),(p27,p39),(p83,p48),(p23,p64),(p27,p39),(p18,p57),(p19,p48),(p25,p48),(p20,p61),(p18,p60),(p27,p104),(p13,p113),(p26,p57),(p27,p67),(p28,p68),(p4,p41),(p3,p42),(p5,p39),(p6,p69),(p9,p107),(p81,p54),(p9,p71),(p14,p48),(p17,p72),(p4,p49),(p3,p50),(p12,p39),(p9,p57),(p6,p114),(p4,p50),(p9,p57),(p16,p39),(p12,p39),(p15,p48),(p27,p99),(p83,p48),(p27,p74),(p19,p48),(p28,p75),(p20,p61),(p18,p60),(p18,p57),(p13,p115),(p23,p60),(p27,p57),(p27,p57),(p26,p39),(p18,p39),(p25,p54),(p3,p97),(p4,p116),(p3,p96),(p0,p34),(p3,p100),(p27,p40),(p80,p117),(p84,p118),(p27,p41),(p3,p98),(p27,p40),(p111,p119),(p84,p118),(p27,p41),(p32,p51),(p33,p78),(p13,p51),(p81,p120),(p3,p121),(p13,p122),(p4,p123),(p3,p124),(p10,p51),(p3,p98),(p111,p119),(p10,p42),(p3,p100),(p80,p117)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (44,atPair 44,[0,3,4,1,2,11,7,6,8,9,10,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D044 (.c18_9772,0) (.c18_9772,0) [0,3,4,1,2,11,7,6,8,9,10,5] data hints = true
  decide +kernel

end C022


namespace C023
def hints : List Nat := [19,18,19,14,14,14,19,13,13,21,11,11,11,13,7,7,6,6,20,6,13,6,7,14,19,18,18,9,9,17,15,15,15,9,16,5,5,5,9,5,15,14,10,10,10,10,13,12,0,0,0,11,0,10,9,1,1,1,8,7,1,2,2,6,2,5,2,4,3,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,4,1,2,11,7,6,10,9,8,5])))
    [(p0,p34),(p109,p48),(p109,p48),(p1,p48),(p2,p37),(p110,p48),(p110,p48),(p3,p48),(p4,p37),(p5,p39),(p6,p41),(p0,p34),(p4,p41),(p109,p54),(p109,p54),(p2,p45),(p1,p54),(p79,p54),(p79,p48),(p2,p49),(p79,p48),(p0,p34),(p0,p34),(p79,p39),(p79,p39),(p79,p48),(p2,p85),(p0,p34),(p79,p54),(p2,p86),(p2,p56),(p79,p54),(p5,p39),(p13,p46),(p15,p36),(p9,p39),(p80,p43),(p12,p39),(p4,p47),(p0,p34),(p0,p34),(p81,p54),(p12,p57),(p81,p48),(p4,p47),(p4,p49),(p81,p48),(p4,p70),(p81,p39),(p6,p89),(p82,p90),(p12,p57),(p110,p54),(p110,p54),(p4,p45),(p3,p54),(p5,p57),(p13,p46),(p80,p35),(p9,p57),(p15,p44),(p83,p48),(p83,p48),(p20,p61),(p83,p48),(p0,p34),(p0,p34),(p125,p39),(p83,p54),(p125,p39),(p23,p91),(p0,p34),(p83,p54),(p23,p92),(p20,p66),(p83,p54),(p18,p57),(p0,p34),(p83,p48),(p23,p64),(p0,p34),(p18,p57),(p83,p48),(p23,p60),(p20,p61),(p83,p48),(p125,p39),(p9,p63),(p13,p94),(p20,p90),(p18,p57),(p4,p41),(p0,p34),(p5,p39),(p6,p41),(p81,p57),(p81,p54),(p12,p57),(p81,p48),(p82,p90),(p4,p49),(p81,p48),(p12,p39),(p0,p34),(p4,p70),(p0,p34),(p4,p50),(p6,p89),(p4,p47),(p12,p57),(p125,p57),(p83,p48),(p18,p57),(p83,p48),(p20,p90),(p20,p61),(p83,p48),(p18,p57),(p9,p63),(p0,p34),(p23,p60),(p0,p34),(p13,p94),(p23,p60),(p18,p57),(p21,p51),(p4,p116),(p21,p51),(p0,p34),(p21,p42),(p125,p39),(p20,p70),(p84,p118),(p125,p39),(p21,p42),(p125,p39),(p9,p63),(p84,p118),(p125,p39),(p0,p34),(p13,p126),(p0,p34),(p21,p42),(p13,p127),(p4,p123),(p21,p42),(p13,p126),(p9,p73),(p21,p51),(p13,p126),(p20,p52),(p21,p51)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (44,atPair 44,[0,3,4,1,2,11,7,6,10,9,8,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D044 (.c18_9772,0) (.c18_9772,0) [0,3,4,1,2,11,7,6,10,9,8,5] data hints = true
  decide +kernel

end C023


namespace C024
def hints : List Nat := [21,20,19,18,15,17,17,13,15,7,8,1,1,14,18,18,0,10,3,7,0,0,16,11,11,10,11,8,6,16,6,11,4,3,16,17,16,14,9,15,14,14,13,12,12,6,12,13,12,2,9,5,9,11,10,5,4,9,2,5,7,8,7,6,5,4,4,3,2,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,1,2,3,4,11,8,10,7,9,6,5])))
    [(p0,p34),(p128,p57),(p128,p39),(p129,p57),(p130,p51),(p129,p39),(p131,p57),(p131,p39),(p132,p57),(p133,p51),(p132,p39),(p0,p34),(p130,p39),(p130,p57),(p134,p57),(p0,p34),(p134,p57),(p128,p57),(p130,p42),(p129,p57),(p135,p188),(p129,p46),(p136,p189),(p129,p48),(p137,p57),(p138,p42),(p139,p48),(p140,p190),(p135,p188),(p141,p57),(p142,p42),(p136,p191),(p129,p46),(p143,p42),(p144,p57),(p145,p42),(p146,p71),(p147,p39),(p148,p48),(p132,p48),(p149,p192),(p132,p46),(p147,p39),(p150,p48),(p151,p46),(p134,p193),(p147,p188),(p140,p42),(p152,p57),(p141,p194),(p153,p42),(p146,p38),(p152,p39),(p153,p194),(p131,p57),(p133,p42),(p132,p57),(p154,p42),(p155,p57),(p156,p39),(p143,p51),(p157,p46),(p158,p194),(p159,p195),(p160,p54),(p161,p39),(p162,p42),(p163,p58),(p157,p46),(p157,p48),(p164,p51),(p160,p54),(p165,p190),(p159,p53),(p166,p39),(p159,p38),(p158,p196),(p167,p48),(p160,p48),(p166,p57),(p157,p54),(p168,p194),(p169,p197),(p157,p38),(p170,p42),(p171,p57),(p172,p46),(p173,p51),(p156,p196),(p171,p57),(p174,p188),(p133,p198),(p147,p57),(p175,p38),(p142,p105),(p176,p39),(p133,p190),(p152,p71),(p142,p199),(p147,p200),(p152,p201),(p169,p38),(p147,p62),(p170,p202),(p170,p203),(p142,p204),(p170,p205),(p177,p67),(p178,p121),(p170,p206),(p153,p207),(p142,p208),(p179,p74),(p145,p114),(p158,p195),(p145,p209),(p158,p47),(p173,p210),(p145,p46),(p180,p211),(p180,p212),(p171,p213),(p180,p214),(p181,p39),(p182,p215),(p180,p216),(p145,p119),(p152,p100),(p151,p63),(p152,p98),(p158,p51),(p152,p97),(p145,p59),(p146,p217),(p145,p218),(p152,p96),(p145,p40),(p183,p219),(p184,p220),(p145,p221),(p171,p51),(p185,p222),(p186,p42),(p180,p120),(p163,p215),(p186,p223),(p163,p224),(p146,p42),(p163,p100),(p186,p225),(p187,p210),(p163,p98),(p178,p226),(p187,p227)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,1,2,3,4,11,8,10,7,9,6,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,1,2,3,4,11,8,10,7,9,6,5] data hints = true
  decide +kernel

end C024


namespace C025
def hints : List Nat := [21,20,19,18,17,17,0,9,8,9,0,0,12,18,18,15,15,12,9,6,15,6,16,10,7,10,11,10,8,5,4,5,11,5,11,17,13,14,14,16,6,13,4,14,3,16,15,2,1,14,13,12,4,11,10,8,9,7,1,1,8,7,6,5,4,2,3,3,2,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,1,2,3,4,11,10,8,6,9,7,5])))
    [(p0,p34),(p129,p57),(p129,p39),(p128,p57),(p130,p51),(p128,p39),(p132,p57),(p132,p39),(p131,p57),(p133,p51),(p131,p39),(p0,p34),(p134,p57),(p134,p39),(p130,p39),(p0,p34),(p130,p39),(p129,p39),(p130,p42),(p128,p57),(p129,p46),(p135,p188),(p136,p189),(p139,p48),(p137,p57),(p142,p42),(p129,p48),(p228,p67),(p129,p46),(p138,p42),(p139,p48),(p140,p198),(p136,p191),(p145,p42),(p229,p57),(p144,p57),(p143,p42),(p147,p39),(p230,p48),(p150,p48),(p151,p38),(p147,p188),(p147,p39),(p132,p48),(p149,p188),(p134,p193),(p132,p46),(p153,p51),(p152,p39),(p146,p38),(p140,p51),(p140,p188),(p152,p57),(p141,p196),(p132,p39),(p133,p42),(p131,p57),(p143,p42),(p156,p57),(p154,p51),(p146,p67),(p158,p196),(p157,p38),(p159,p195),(p157,p54),(p161,p39),(p164,p42),(p165,p190),(p158,p196),(p160,p48),(p231,p39),(p162,p51),(p159,p53),(p157,p38),(p166,p39),(p168,p194),(p157,p46),(p232,p48),(p157,p48),(p166,p57),(p160,p54),(p159,p38),(p169,p197),(p158,p194),(p173,p51),(p171,p39),(p174,p188),(p170,p42),(p172,p38),(p171,p39),(p173,p192),(p133,p198),(p147,p39),(p175,p38),(p142,p100),(p176,p57),(p133,p190),(p233,p71),(p142,p113),(p147,p238),(p142,p239),(p147,p60),(p153,p207),(p169,p38),(p170,p212),(p170,p211),(p152,p240),(p170,p241),(p142,p199),(p170,p214),(p234,p39),(p178,p215),(p171,p74),(p145,p119),(p158,p242),(p171,p243),(p145,p46),(p158,p244),(p180,p202),(p180,p245),(p145,p246),(p182,p121),(p180,p205),(p173,p247),(p145,p219),(p180,p206),(p235,p58),(p152,p98),(p184,p52),(p152,p100),(p166,p51),(p152,p96),(p145,p40),(p236,p208),(p184,p248),(p145,p249),(p152,p97),(p145,p68),(p185,p210),(p145,p218),(p237,p51),(p185,p250),(p186,p42),(p180,p102),(p163,p251),(p186,p252),(p163,p253),(p186,p254),(p186,p207),(p163,p108),(p178,p255),(p146,p51),(p163,p105),(p186,p256)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,1,2,3,4,11,10,8,6,9,7,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,1,2,3,4,11,10,8,6,9,7,5] data hints = true
  decide +kernel

end C025


namespace C026
def hints : List Nat := [12,16,16,15,12,18,21,18,18,20,19,1,18,17,17,13,15,17,17,9,7,13,16,9,16,8,14,4,15,7,13,15,5,4,4,15,1,14,14,14,13,12,11,11,10,11,11,11,10,10,9,9,2,8,6,5,3,8,3,9,2,8,0,8,7,6,7,2,1,6,6,5,3,5,5,4,0,3,2,1,0,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,1,4,3,2,5,8,10,7,9,6,11])))
    [(p137,p39),(p139,p54),(p129,p38),(p136,p238),(p129,p54),(p132,p54),(p132,p38),(p150,p54),(p134,p266),(p147,p192),(p147,p39),(p148,p48),(p149,p192),(p147,p39),(p151,p46),(p139,p54),(p135,p192),(p136,p62),(p129,p38),(p128,p39),(p130,p42),(p129,p57),(p0,p34),(p138,p42),(p128,p57),(p140,p190),(p128,p39),(p141,p57),(p142,p42),(p129,p57),(p130,p51),(p129,p39),(p152,p57),(p140,p188),(p146,p38),(p152,p39),(p153,p194),(p0,p34),(p131,p39),(p130,p57),(p131,p57),(p0,p34),(p132,p39),(p134,p57),(p133,p42),(p132,p57),(p140,p42),(p143,p42),(p144,p57),(p257,p58),(p153,p42),(p229,p57),(p145,p42),(p146,p71),(p175,p38),(p147,p64),(p169,p48),(p147,p189),(p184,p240),(p153,p113),(p142,p199),(p152,p240),(p158,p267),(p158,p43),(p169,p268),(p161,p57),(p164,p51),(p173,p269),(p258,p48),(p158,p44),(p162,p42),(p158,p54),(p173,p270),(p169,p271),(p158,p272),(p175,p57),(p259,p39),(p158,p273),(p184,p274),(p158,p48),(p158,p36),(p169,p275),(p146,p276),(p145,p277),(p145,p75),(p173,p192),(p146,p278),(p260,p272),(p145,p75),(p145,p277),(p173,p279),(p184,p201),(p261,p57),(p142,p280),(p142,p115),(p142,p108),(p131,p39),(p133,p42),(p132,p57),(p170,p202),(p170,p203),(p154,p51),(p170,p205),(p147,p39),(p142,p67),(p178,p121),(p170,p206),(p152,p57),(p155,p39),(p262,p57),(p156,p57),(p143,p42),(p145,p74),(p158,p272),(p145,p57),(p258,p48),(p185,p281),(p169,p282),(p158,p44),(p145,p281),(p186,p283),(p172,p273),(p145,p68),(p145,p68),(p263,p240),(p172,p44),(p145,p284),(p168,p194),(p147,p42),(p147,p51),(p166,p42),(p152,p51),(p145,p284),(p145,p274),(p152,p42),(p145,p277),(p153,p100),(p133,p243),(p145,p281),(p237,p42),(p156,p285),(p186,p42),(p180,p120),(p163,p286),(p186,p223),(p146,p108),(p163,p287),(p146,p42),(p263,p277),(p163,p288),(p186,p289),(p186,p225),(p264,p284),(p163,p290),(p265,p291),(p187,p108)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,1,4,3,2,5,8,10,7,9,6,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,1,4,3,2,5,8,10,7,9,6,11] data hints = true
  decide +kernel

end C026


namespace C027
def hints : List Nat := [9,2,8,20,20,15,21,2,20,20,19,18,2,0,16,15,16,16,14,9,12,12,12,17,10,9,11,8,17,10,11,1,17,10,17,5,3,11,1,11,8,16,13,15,15,14,14,13,14,4,13,13,0,7,7,7,12,11,10,6,3,4,7,9,8,0,5,6,3,4,7,1,0,5,6,3,4,6,5,4,3,2,1,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,1,4,3,2,5,10,8,6,9,7,11])))
    [(p137,p39),(p129,p38),(p135,p192),(p136,p238),(p139,p54),(p150,p54),(p147,p192),(p132,p54),(p134,p266),(p132,p38),(p147,p39),(p230,p48),(p151,p38),(p148,p48),(p147,p39),(p129,p54),(p129,p38),(p136,p62),(p135,p192),(p129,p39),(p128,p39),(p130,p42),(p0,p34),(p142,p42),(p129,p57),(p228,p67),(p129,p39),(p138,p42),(p128,p57),(p140,p198),(p130,p51),(p128,p39),(p152,p39),(p146,p38),(p140,p188),(p152,p57),(p141,p196),(p0,p34),(p134,p57),(p132,p39),(p132,p57),(p0,p34),(p131,p39),(p130,p39),(p133,p42),(p131,p57),(p153,p51),(p145,p42),(p229,p57),(p146,p58),(p140,p51),(p144,p57),(p143,p42),(p257,p71),(p175,p38),(p147,p191),(p169,p48),(p147,p295),(p147,p58),(p184,p240),(p142,p208),(p142,p204),(p158,p273),(p169,p268),(p158,p36),(p161,p57),(p162,p51),(p173,p296),(p158,p35),(p258,p54),(p173,p297),(p164,p42),(p158,p48),(p169,p271),(p158,p298),(p175,p57),(p184,p281),(p158,p267),(p259,p57),(p158,p54),(p169,p275),(p158,p43),(p173,p201),(p145,p284),(p146,p104),(p145,p72),(p174,p188),(p172,p298),(p145,p72),(p172,p43),(p145,p284),(p184,p201),(p152,p299),(p142,p117),(p153,p300),(p142,p98),(p132,p39),(p131,p39),(p133,p42),(p170,p212),(p170,p211),(p143,p51),(p170,p241),(p262,p39),(p142,p74),(p170,p214),(p152,p39),(p178,p215),(p156,p39),(p147,p57),(p154,p42),(p146,p74),(p145,p67),(p158,p298),(p145,p39),(p158,p35),(p185,p301),(p169,p282),(p258,p54),(p145,p302),(p186,p303),(p292,p267),(p145,p59),(p145,p59),(p186,p304),(p167,p54),(p145,p301),(p156,p305),(p147,p51),(p147,p42),(p158,p42),(p152,p42),(p145,p301),(p153,p105),(p169,p299),(p145,p281),(p152,p51),(p145,p284),(p145,p302),(p171,p42),(p173,p306),(p186,p42),(p180,p102),(p163,p307),(p186,p252),(p185,p105),(p163,p308),(p186,p254),(p293,p284),(p163,p309),(p294,p310),(p146,p51),(p263,p301),(p163,p311),(p187,p312),(p186,p105)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,1,4,3,2,5,10,8,6,9,7,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,1,4,3,2,5,10,8,6,9,7,11] data hints = true
  decide +kernel

end C027


namespace C028
def hints : List Nat := [21,16,20,16,20,12,21,21,21,19,6,16,18,17,10,7,20,20,19,10,18,17,19,6,18,17,19,3,18,18,17,16,12,16,11,15,10,14,13,4,0,11,9,12,12,8,8,8,11,7,6,8,1,7,2,11,2,0,9,9,9,4,10,9,5,0,8,5,3,1,7,5,0,3,1,6,5,4,4,0,1,3,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,2,1,4,5,8,10,7,9,6,11])))
    [(p137,p57),(p135,p196),(p313,p48),(p128,p54),(p314,p197),(p128,p38),(p131,p46),(p147,p194),(p151,p195),(p261,p54),(p315,p57),(p151,p46),(p148,p54),(p230,p48),(p315,p39),(p137,p38),(p135,p53),(p316,p48),(p135,p330),(p135,p267),(p314,p331),(p135,p43),(p137,p39),(p142,p51),(p317,p54),(p318,p332),(p135,p36),(p318,p333),(p138,p51),(p135,p48),(p314,p334),(p135,p273),(p147,p67),(p151,p306),(p142,p219),(p142,p335),(p137,p57),(p319,p57),(p147,p48),(p136,p281),(p147,p273),(p134,p336),(p147,p36),(p140,p337),(p142,p284),(p146,p272),(p142,p75),(p228,p101),(p142,p75),(p141,p194),(p146,p36),(p142,p281),(p131,p46),(p131,p48),(p151,p53),(p147,p194),(p320,p57),(p146,p46),(p153,p196),(p320,p57),(p321,p188),(p157,p39),(p322,p57),(p323,p51),(p0,p34),(p162,p42),(p163,p58),(p157,p39),(p157,p57),(p164,p51),(p322,p39),(p165,p190),(p323,p42),(p322,p57),(p0,p34),(p157,p57),(p133,p39),(p157,p39),(p0,p34),(p322,p57),(p169,p39),(p323,p51),(p322,p39),(p170,p42),(p162,p42),(p172,p67),(p324,p57),(p173,p51),(p325,p39),(p164,p51),(p326,p67),(p151,p337),(p320,p337),(p142,p119),(p140,p338),(p142,p71),(p147,p272),(p142,p57),(p147,p44),(p228,p277),(p134,p339),(p176,p48),(p142,p274),(p142,p68),(p327,p340),(p236,p273),(p142,p68),(p327,p341),(p230,p48),(p142,p274),(p140,p342),(p145,p100),(p157,p39),(p322,p57),(p323,p51),(p180,p211),(p180,p212),(p164,p51),(p180,p214),(p171,p57),(p182,p215),(p180,p39),(p166,p57),(p180,p216),(p328,p39),(p145,p58),(p329,p51),(p172,p58),(p147,p42),(p147,p51),(p166,p42),(p152,p51),(p145,p284),(p145,p274),(p152,p42),(p145,p277),(p153,p100),(p133,p243),(p145,p281),(p237,p42),(p156,p285),(p186,p42),(p180,p120),(p163,p286),(p186,p223),(p146,p108),(p163,p287),(p146,p42),(p263,p277),(p163,p288),(p186,p289),(p186,p225),(p264,p284),(p163,p290),(p265,p291),(p187,p108)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,3,2,1,4,5,8,10,7,9,6,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,3,2,1,4,5,8,10,7,9,6,11] data hints = true
  decide +kernel

end C028


namespace C029
def hints : List Nat := [21,20,4,19,16,20,12,12,21,12,21,21,18,17,4,19,8,8,19,20,20,18,19,6,19,18,17,1,18,17,17,16,16,9,16,15,14,13,2,0,11,7,9,12,12,11,11,11,6,3,9,6,5,10,10,10,10,9,7,7,4,8,8,5,3,2,2,2,1,5,0,1,7,6,5,4,3,3,2,1,1,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,2,1,4,5,10,8,6,9,7,11])))
    [(p137,p57),(p128,p46),(p128,p48),(p313,p54),(p314,p197),(p135,p194),(p261,p48),(p131,p38),(p151,p195),(p131,p54),(p315,p57),(p343,p196),(p230,p54),(p315,p39),(p151,p46),(p137,p38),(p135,p50),(p316,p48),(p135,p347),(p135,p273),(p135,p36),(p314,p331),(p137,p39),(p138,p51),(p135,p43),(p318,p348),(p317,p48),(p142,p51),(p135,p54),(p318,p349),(p314,p334),(p135,p267),(p151,p306),(p140,p114),(p142,p119),(p320,p306),(p137,p57),(p136,p302),(p147,p54),(p319,p39),(p147,p267),(p147,p43),(p134,p336),(p228,p350),(p142,p301),(p228,p351),(p344,p298),(p142,p72),(p142,p72),(p153,p196),(p142,p302),(p153,p352),(p147,p196),(p261,p48),(p151,p53),(p131,p38),(p320,p39),(p153,p194),(p146,p38),(p320,p39),(p140,p192),(p322,p39),(p323,p51),(p157,p39),(p0,p34),(p164,p42),(p165,p190),(p322,p39),(p322,p57),(p231,p39),(p162,p51),(p157,p39),(p323,p42),(p157,p57),(p0,p34),(p169,p39),(p322,p57),(p322,p39),(p0,p34),(p157,p57),(p133,p57),(p323,p51),(p157,p39),(p173,p51),(p164,p42),(p326,p67),(p325,p57),(p170,p42),(p324,p39),(p162,p51),(p172,p67),(p151,p337),(p150,p57),(p142,p353),(p142,p114),(p142,p58),(p147,p298),(p142,p39),(p176,p54),(p228,p281),(p134,p339),(p147,p35),(p142,p281),(p142,p59),(p327,p354),(p146,p267),(p142,p59),(p345,p213),(p146,p35),(p142,p281),(p149,p188),(p145,p105),(p322,p39),(p323,p51),(p157,p39),(p180,p202),(p180,p245),(p329,p51),(p182,p121),(p180,p205),(p171,p39),(p346,p39),(p328,p57),(p180,p206),(p166,p39),(p145,p71),(p180,p39),(p164,p51),(p147,p51),(p147,p42),(p158,p42),(p152,p42),(p145,p301),(p153,p105),(p169,p299),(p145,p281),(p152,p51),(p145,p284),(p145,p302),(p171,p42),(p173,p306),(p186,p42),(p180,p102),(p163,p307),(p186,p252),(p185,p105),(p163,p308),(p186,p254),(p293,p284),(p163,p309),(p294,p310),(p146,p51),(p263,p301),(p163,p311),(p187,p312),(p186,p105)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,3,2,1,4,5,10,8,6,9,7,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,3,2,1,4,5,10,8,6,9,7,11] data hints = true
  decide +kernel

end C029


namespace C030
def hints : List Nat := [21,21,21,21,17,16,4,13,13,17,12,12,11,19,11,19,11,14,18,12,19,17,18,0,12,11,14,20,19,18,14,18,17,16,4,17,13,9,9,8,8,16,16,8,15,5,5,8,13,14,13,3,12,11,6,9,3,3,6,6,10,9,3,0,0,8,7,7,1,0,7,1,4,6,5,4,3,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,4,1,2,11,8,10,6,9,7,5])))
    [(p0,p34),(p135,p36),(p135,p54),(p314,p334),(p135,p267),(p147,p36),(p147,p54),(p134,p334),(p147,p267),(p136,p75),(p132,p42),(p137,p39),(p134,p218),(p317,p48),(p135,p44),(p314,p271),(p135,p298),(p135,p194),(p313,p48),(p314,p363),(p135,p196),(p0,p34),(p142,p51),(p355,p58),(p135,p196),(p356,p39),(p318,p332),(p313,p48),(p142,p51),(p313,p54),(p318,p349),(p314,p197),(p142,p284),(p146,p272),(p142,p302),(p153,p352),(p315,p57),(p151,p46),(p0,p34),(p147,p194),(p0,p34),(p148,p54),(p261,p54),(p315,p39),(p261,p48),(p151,p46),(p134,p363),(p140,p337),(p142,p246),(p146,p190),(p234,p39),(p228,p364),(p176,p48),(p147,p44),(p134,p271),(p147,p298),(p142,p277),(p236,p272),(p146,p43),(p142,p284),(p322,p38),(p322,p54),(p169,p266),(p322,p38),(p0,p34),(p164,p51),(p164,p39),(p173,p269),(p322,p48),(p164,p190),(p322,p46),(p173,p297),(p164,p42),(p169,p193),(p322,p46),(p158,p57),(p0,p34),(p167,p54),(p322,p54),(p357,p188),(p0,p34),(p322,p38),(p158,p57),(p169,p266),(p322,p38),(p146,p276),(p237,p240),(p358,p39),(p156,p365),(p164,p190),(p134,p69),(p132,p42),(p142,p57),(p228,p59),(p152,p71),(p147,p194),(p142,p353),(p261,p48),(p321,p366),(p134,p363),(p147,p196),(p320,p39),(p0,p34),(p186,p190),(p0,p34),(p146,p38),(p345,p213),(p146,p46),(p320,p57),(p140,p188),(p164,p198),(p322,p38),(p237,p299),(p322,p54),(p156,p221),(p169,p266),(p322,p38),(p237,p39),(p182,p67),(p0,p34),(p0,p34),(p186,p304),(p173,p192),(p237,p39),(p359,p194),(p171,p42),(p151,p63),(p171,p42),(p158,p51),(p171,p51),(p164,p39),(p172,p190),(p237,p58),(p171,p51),(p360,p39),(p229,p67),(p184,p220),(p164,p190),(p237,p51),(p185,p250),(p182,p126),(p0,p34),(p361,p42),(p182,p127),(p361,p42),(p182,p126),(p361,p51),(p182,p126),(p362,p198),(p361,p51),(p293,p71),(p186,p256)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,3,4,1,2,11,8,10,6,9,7,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,3,4,1,2,11,8,10,6,9,7,5] data hints = true
  decide +kernel

end C030


namespace C031
def hints : List Nat := [18,17,18,16,21,18,20,19,10,21,18,20,14,13,13,14,19,12,13,21,7,20,21,12,20,14,13,19,14,1,19,19,17,18,16,17,15,17,16,16,16,9,8,9,7,7,9,2,9,2,15,15,2,10,6,6,15,14,8,11,13,11,11,12,11,10,8,6,9,8,7,6,6,3,2,5,5,3,5,1,5,3,4,4,4,4,3,2,1,1,0,0,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,4,1,2,11,8,10,7,9,6,5])))
    [(p0,p34),(p135,p36),(p135,p48),(p314,p334),(p135,p273),(p147,p36),(p147,p48),(p134,p334),(p147,p273),(p136,p75),(p132,p42),(p137,p39),(p134,p218),(p317,p48),(p135,p44),(p314,p271),(p135,p272),(p135,p194),(p128,p48),(p314,p363),(p128,p46),(p0,p34),(p142,p51),(p135,p196),(p318,p332),(p313,p48),(p318,p333),(p138,p51),(p314,p197),(p128,p38),(p142,p284),(p146,p272),(p142,p75),(p142,p75),(p146,p36),(p142,p281),(p315,p57),(p151,p46),(p129,p57),(p147,p194),(p129,p57),(p148,p54),(p261,p54),(p315,p39),(p134,p363),(p131,p46),(p140,p337),(p142,p246),(p142,p219),(p228,p101),(p228,p364),(p176,p48),(p147,p44),(p134,p271),(p147,p272),(p142,p277),(p142,p75),(p236,p272),(p142,p75),(p142,p277),(p140,p279),(p322,p38),(p367,p54),(p169,p266),(p158,p192),(p0,p34),(p164,p51),(p173,p269),(p322,p48),(p322,p46),(p162,p42),(p367,p48),(p173,p270),(p169,p193),(p158,p57),(p132,p57),(p167,p54),(p322,p54),(p357,p188),(p132,p57),(p322,p38),(p158,p57),(p367,p54),(p159,p38),(p169,p266),(p146,p276),(p237,p240),(p145,p199),(p146,p278),(p156,p365),(p134,p69),(p131,p42),(p142,p57),(p228,p75),(p142,p119),(p147,p194),(p320,p337),(p131,p48),(p140,p365),(p134,p363),(p131,p46),(p320,p39),(p129,p39),(p327,p340),(p146,p38),(p129,p39),(p327,p341),(p153,p194),(p320,p39),(p321,p192),(p145,p113),(p322,p38),(p145,p280),(p367,p54),(p359,p218),(p169,p266),(p158,p192),(p237,p39),(p186,p283),(p132,p39),(p132,p39),(p263,p240),(p172,p46),(p237,p57),(p156,p196),(p152,p100),(p151,p63),(p152,p98),(p158,p51),(p152,p97),(p145,p59),(p146,p217),(p145,p218),(p152,p96),(p145,p40),(p183,p219),(p184,p220),(p145,p221),(p171,p51),(p185,p222),(p186,p42),(p180,p120),(p163,p215),(p186,p223),(p163,p224),(p146,p42),(p163,p100),(p186,p225),(p187,p210),(p163,p98),(p178,p226),(p187,p227)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,3,4,1,2,11,8,10,7,9,6,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,3,4,1,2,11,8,10,7,9,6,5] data hints = true
  decide +kernel

end C031


namespace C032
def hints : List Nat := [17,16,17,17,20,15,20,12,12,18,21,21,19,21,19,11,21,19,18,18,20,13,20,8,18,19,18,3,2,12,3,16,15,17,16,16,11,11,15,10,14,14,14,13,14,15,14,5,9,13,3,13,12,1,9,8,7,10,4,9,4,11,10,4,5,5,10,8,9,8,8,0,8,7,6,6,7,7,2,6,6,5,5,4,1,4,3,2,1,2,0,0,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,4,1,2,11,10,8,6,9,7,5])))
    [(p0,p34),(p135,p43),(p135,p54),(p314,p334),(p135,p267),(p147,p43),(p147,p54),(p134,p334),(p147,p267),(p136,p59),(p131,p51),(p137,p39),(p134,p218),(p135,p35),(p317,p54),(p314,p271),(p135,p298),(p128,p38),(p313,p48),(p314,p363),(p135,p196),(p0,p34),(p138,p51),(p128,p46),(p318,p348),(p128,p48),(p142,p51),(p313,p54),(p318,p349),(p314,p197),(p142,p301),(p344,p298),(p142,p72),(p142,p72),(p142,p302),(p153,p352),(p315,p57),(p343,p196),(p129,p39),(p131,p38),(p129,p39),(p230,p54),(p131,p54),(p315,p39),(p261,p48),(p151,p46),(p134,p363),(p228,p350),(p320,p213),(p228,p351),(p140,p368),(p142,p119),(p147,p35),(p176,p54),(p134,p271),(p147,p298),(p142,p284),(p142,p72),(p146,p298),(p142,p72),(p146,p43),(p142,p284),(p158,p192),(p322,p54),(p169,p266),(p322,p38),(p0,p34),(p162,p51),(p173,p296),(p367,p48),(p158,p188),(p173,p297),(p164,p42),(p169,p193),(p322,p46),(p158,p57),(p132,p39),(p232,p54),(p367,p54),(p159,p46),(p132,p39),(p158,p192),(p158,p57),(p169,p266),(p322,p38),(p173,p201),(p145,p204),(p146,p104),(p185,p369),(p145,p208),(p134,p69),(p132,p42),(p142,p39),(p228,p59),(p142,p114),(p131,p38),(p142,p353),(p261,p48),(p321,p366),(p134,p363),(p147,p196),(p320,p57),(p129,p57),(p327,p354),(p129,p57),(p345,p213),(p146,p46),(p320,p57),(p140,p188),(p145,p199),(p158,p192),(p237,p299),(p322,p54),(p156,p221),(p169,p266),(p322,p38),(p237,p57),(p186,p303),(p172,p46),(p132,p57),(p132,p57),(p186,p304),(p173,p192),(p237,p39),(p359,p194),(p152,p98),(p184,p52),(p152,p100),(p166,p51),(p152,p96),(p145,p40),(p236,p208),(p184,p248),(p145,p249),(p152,p97),(p145,p68),(p185,p210),(p145,p218),(p237,p51),(p185,p250),(p186,p42),(p180,p102),(p163,p251),(p186,p252),(p163,p253),(p186,p254),(p186,p207),(p163,p108),(p178,p255),(p146,p51),(p163,p105),(p186,p256)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,3,4,1,2,11,10,8,6,9,7,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,3,4,1,2,11,10,8,6,9,7,5] data hints = true
  decide +kernel

end C032


namespace C033
def hints : List Nat := [18,18,17,16,18,17,16,12,12,18,21,16,11,11,21,21,11,19,19,21,6,4,4,20,11,19,5,19,18,17,16,5,17,16,10,14,8,14,13,12,14,13,8,13,15,14,13,13,5,5,12,8,10,6,10,11,1,9,9,10,9,1,3,3,6,8,0,3,7,3,6,0,5,4,0,3,0,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,3,4,1,2,11,10,8,7,9,6,5])))
    [(p0,p34),(p135,p43),(p135,p48),(p314,p334),(p135,p273),(p147,p43),(p147,p48),(p134,p334),(p147,p273),(p136,p59),(p131,p51),(p137,p39),(p134,p218),(p135,p35),(p317,p54),(p314,p271),(p135,p272),(p128,p38),(p128,p48),(p314,p363),(p128,p46),(p0,p34),(p138,p51),(p138,p190),(p128,p46),(p138,p39),(p318,p348),(p128,p48),(p318,p333),(p138,p51),(p314,p197),(p128,p38),(p142,p301),(p344,p298),(p146,p36),(p142,p281),(p315,p57),(p343,p196),(p0,p34),(p131,p38),(p0,p34),(p230,p54),(p131,p54),(p315,p39),(p134,p363),(p131,p46),(p228,p350),(p320,p213),(p140,p368),(p143,p190),(p236,p39),(p147,p35),(p176,p54),(p134,p271),(p147,p272),(p142,p284),(p146,p298),(p142,p277),(p140,p279),(p158,p192),(p367,p54),(p169,p266),(p158,p192),(p0,p34),(p162,p51),(p181,p39),(p173,p296),(p367,p48),(p171,p67),(p158,p188),(p162,p42),(p367,p48),(p173,p270),(p169,p193),(p158,p57),(p0,p34),(p232,p54),(p367,p54),(p159,p46),(p0,p34),(p158,p192),(p158,p57),(p367,p54),(p159,p38),(p169,p266),(p173,p201),(p145,p204),(p181,p39),(p185,p369),(p163,p190),(p134,p69),(p131,p42),(p142,p39),(p228,p75),(p143,p198),(p131,p38),(p320,p337),(p131,p48),(p140,p365),(p134,p363),(p131,p46),(p320,p57),(p0,p34),(p178,p71),(p0,p34),(p327,p341),(p153,p194),(p320,p39),(p321,p192),(p171,p74),(p158,p192),(p145,p280),(p367,p54),(p359,p218),(p169,p266),(p158,p192),(p237,p57),(p370,p198),(p0,p34),(p172,p46),(p0,p34),(p263,p240),(p172,p46),(p237,p57),(p156,p196),(p171,p42),(p184,p52),(p171,p42),(p166,p51),(p171,p51),(p181,p39),(p359,p58),(p184,p248),(p164,p190),(p171,p51),(p164,p39),(p163,p190),(p171,p67),(p171,p51),(p185,p222),(p263,p127),(p0,p34),(p361,p51),(p263,p126),(p361,p51),(p263,p127),(p370,p190),(p361,p42),(p264,p67),(p263,p127),(p361,p42),(p187,p227)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (45,atPair 45,[0,3,4,1,2,11,10,8,7,9,6,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D045 (.c18_9772,0) (.c18_9772,0) [0,3,4,1,2,11,10,8,7,9,6,5] data hints = true
  decide +kernel

end C033


namespace C034
def hints : List Nat := [19,19,19,13,20,19,12,12,12,21,17,11,20,17,8,10,6,20,3,8,1,17,20,19,14,15,16,10,16,18,17,13,16,13,15,16,3,14,15,14,13,9,11,7,6,11,12,3,11,0,10,10,9,9,3,8,0,7,5,4,5,7,7,6,5,2,4,1,4,5,4,3,1,0,2,2,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,3,2,1,11,6,7,8,9,10,5])))
    [(p0,p34),(p371,p48),(p371,p48),(p372,p37),(p373,p38),(p374,p48),(p374,p48),(p375,p37),(p376,p38),(p377,p57),(p378,p40),(p375,p41),(p376,p42),(p371,p54),(p371,p54),(p372,p45),(p373,p46),(p379,p54),(p380,p54),(p372,p66),(p373,p64),(p0,p34),(p0,p34),(p379,p48),(p381,p43),(p373,p42),(p380,p48),(p372,p408),(p372,p61),(p373,p60),(p377,p57),(p382,p38),(p383,p69),(p383,p69),(p384,p54),(p377,p39),(p385,p48),(p386,p57),(p375,p60),(p383,p57),(p383,p57),(p387,p54),(p386,p39),(p388,p54),(p389,p54),(p375,p66),(p376,p64),(p378,p115),(p383,p99),(p390,p39),(p383,p74),(p391,p75),(p374,p54),(p374,p54),(p375,p45),(p376,p46),(p377,p39),(p383,p69),(p382,p38),(p383,p69),(p384,p54),(p377,p39),(p385,p48),(p392,p48),(p393,p54),(p394,p56),(p395,p47),(p0,p34),(p0,p34),(p392,p54),(p396,p44),(p397,p42),(p393,p48),(p398,p409),(p394,p49),(p395,p50),(p395,p39),(p399,p57),(p392,p48),(p398,p50),(p399,p57),(p395,p39),(p393,p54),(p400,p48),(p394,p56),(p395,p47),(p399,p107),(p382,p114),(p401,p39),(p399,p71),(p402,p72),(p375,p41),(p376,p42),(p377,p57),(p378,p69),(p383,p104),(p387,p54),(p383,p67),(p388,p54),(p391,p68),(p375,p66),(p376,p64),(p386,p57),(p383,p39),(p378,p113),(p375,p64),(p383,p39),(p390,p57),(p386,p57),(p389,p48),(p399,p101),(p392,p48),(p399,p58),(p393,p54),(p402,p59),(p394,p56),(p395,p47),(p395,p39),(p382,p112),(p398,p47),(p399,p39),(p399,p39),(p401,p57),(p395,p57),(p400,p54),(p376,p97),(p375,p116),(p376,p96),(p0,p34),(p376,p105),(p399,p69),(p403,p410),(p404,p411),(p399,p90),(p376,p108),(p399,p69),(p405,p199),(p404,p411),(p399,p90),(p406,p42),(p407,p412),(p382,p51),(p387,p120),(p376,p121),(p382,p122),(p375,p123),(p376,p124),(p384,p51),(p376,p108),(p405,p199),(p384,p42),(p376,p105),(p403,p410)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (47,atPair 47,[0,4,3,2,1,11,6,7,8,9,10,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D047 (.c18_9772,0) (.c18_9772,0) [0,4,3,2,1,11,6,7,8,9,10,5] data hints = true
  decide +kernel

end C034


namespace C035
def hints : List Nat := [19,18,19,14,14,14,19,13,13,21,11,11,11,13,7,7,6,6,20,6,13,6,7,14,19,18,18,9,9,17,15,15,15,9,16,5,5,5,9,5,15,14,10,10,10,10,13,12,0,0,0,11,0,10,9,1,1,1,8,7,1,2,2,6,2,5,2,4,3,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,3,2,1,11,6,7,10,9,8,5])))
    [(p0,p34),(p371,p48),(p371,p48),(p373,p48),(p372,p37),(p374,p48),(p374,p48),(p376,p48),(p375,p37),(p377,p57),(p378,p41),(p0,p34),(p375,p41),(p371,p54),(p371,p54),(p372,p45),(p373,p54),(p379,p54),(p379,p54),(p372,p66),(p379,p54),(p0,p34),(p0,p34),(p379,p57),(p379,p57),(p379,p48),(p372,p92),(p0,p34),(p379,p48),(p372,p91),(p372,p61),(p379,p48),(p377,p57),(p382,p38),(p389,p43),(p383,p39),(p403,p36),(p386,p57),(p375,p60),(p0,p34),(p0,p34),(p387,p54),(p386,p39),(p387,p54),(p375,p64),(p375,p66),(p387,p54),(p375,p73),(p387,p57),(p378,p415),(p413,p41),(p386,p39),(p374,p54),(p374,p54),(p375,p45),(p376,p54),(p377,p39),(p382,p38),(p403,p44),(p383,p57),(p389,p35),(p392,p48),(p392,p54),(p394,p56),(p392,p54),(p0,p34),(p0,p34),(p414,p57),(p392,p54),(p414,p57),(p398,p86),(p0,p34),(p392,p48),(p398,p85),(p394,p49),(p392,p48),(p395,p39),(p0,p34),(p392,p48),(p398,p50),(p0,p34),(p395,p39),(p392,p54),(p398,p50),(p394,p56),(p392,p54),(p414,p57),(p383,p52),(p382,p416),(p394,p41),(p395,p39),(p375,p41),(p0,p34),(p377,p57),(p378,p41),(p387,p39),(p387,p54),(p386,p39),(p387,p54),(p413,p41),(p375,p66),(p387,p54),(p386,p57),(p0,p34),(p375,p73),(p0,p34),(p375,p64),(p378,p415),(p375,p64),(p386,p39),(p414,p39),(p392,p48),(p395,p39),(p392,p54),(p394,p41),(p394,p56),(p392,p54),(p395,p39),(p383,p52),(p0,p34),(p398,p47),(p0,p34),(p382,p416),(p398,p50),(p395,p39),(p397,p51),(p375,p116),(p397,p51),(p0,p34),(p397,p51),(p414,p57),(p394,p73),(p404,p411),(p414,p57),(p397,p51),(p414,p57),(p383,p52),(p404,p411),(p414,p57),(p0,p34),(p382,p126),(p0,p34),(p397,p42),(p382,p127),(p375,p123),(p397,p42),(p382,p127),(p383,p70),(p397,p42),(p382,p127),(p394,p63),(p397,p42)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (47,atPair 47,[0,4,3,2,1,11,6,7,10,9,8,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D047 (.c18_9772,0) (.c18_9772,0) [0,4,3,2,1,11,6,7,10,9,8,5] data hints = true
  decide +kernel

end C035


namespace C036
def hints : List Nat := [19,19,19,21,19,19,17,17,17,19,19,21,15,21,15,14,13,13,21,21,21,21,13,15,14,20,14,7,13,7,17,19,19,16,11,10,11,10,16,11,8,16,16,10,8,18,11,6,10,7,8,7,17,16,16,15,14,5,5,14,7,13,12,11,6,5,5,10,5,9,8,6,7,6,6,5,4,3,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,3,2,1,11,7,6,8,9,10,5])))
    [(p0,p34),(p373,p36),(p373,p35),(p372,p37),(p373,p38),(p376,p36),(p376,p35),(p375,p37),(p376,p38),(p377,p57),(p378,p40),(p375,p41),(p376,p42),(p373,p44),(p373,p43),(p372,p45),(p373,p46),(p373,p64),(p380,p54),(p372,p66),(p373,p64),(p0,p34),(p373,p42),(p373,p73),(p373,p60),(p380,p57),(p372,p191),(p381,p43),(p373,p42),(p380,p48),(p372,p408),(p372,p61),(p373,p60),(p383,p57),(p384,p54),(p377,p39),(p385,p48),(p386,p57),(p0,p34),(p376,p64),(p0,p34),(p382,p54),(p386,p39),(p388,p54),(p389,p54),(p375,p66),(p376,p64),(p376,p73),(p382,p57),(p390,p39),(p383,p74),(p391,p75),(p376,p44),(p376,p43),(p375,p45),(p376,p46),(p383,p57),(p384,p54),(p377,p39),(p385,p48),(p395,p50),(p393,p54),(p394,p56),(p395,p47),(p0,p34),(p397,p51),(p417,p57),(p398,p244),(p397,p70),(p395,p47),(p396,p44),(p397,p42),(p393,p48),(p398,p409),(p394,p49),(p395,p50),(p395,p39),(p0,p34),(p396,p54),(p0,p34),(p395,p50),(p395,p39),(p393,p54),(p400,p48),(p394,p56),(p395,p47),(p376,p39),(p397,p70),(p401,p39),(p399,p71),(p402,p72),(p375,p41),(p376,p42),(p377,p39),(p378,p69),(p376,p63),(p376,p64),(p383,p67),(p388,p54),(p391,p68),(p375,p66),(p376,p64),(p386,p39),(p0,p34),(p382,p39),(p0,p34),(p382,p48),(p390,p57),(p386,p57),(p389,p48),(p397,p52),(p395,p50),(p399,p58),(p393,p54),(p402,p59),(p394,p56),(p395,p47),(p395,p57),(p376,p57),(p0,p34),(p396,p48),(p0,p34),(p401,p57),(p395,p57),(p400,p54),(p397,p51),(p398,p57),(p397,p51),(p399,p51),(p397,p51),(p417,p57),(p418,p57),(p398,p421),(p395,p73),(p397,p51),(p419,p57),(p420,p39),(p394,p422),(p397,p70),(p406,p42),(p407,p412),(p0,p34),(p0,p34),(p397,p51),(p0,p34),(p398,p57),(p397,p51),(p0,p34),(p397,p51),(p418,p57),(p0,p34),(p397,p51),(p420,p39)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (47,atPair 47,[0,4,3,2,1,11,7,6,8,9,10,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D047 (.c18_9772,0) (.c18_9772,0) [0,4,3,2,1,11,7,6,8,9,10,5] data hints = true
  decide +kernel

end C036


namespace C037
def hints : List Nat := [21,21,21,21,8,19,16,15,18,18,8,19,21,20,20,20,13,11,10,10,10,20,8,19,14,16,13,5,4,13,19,10,18,17,17,17,14,11,15,11,9,16,9,17,9,7,7,7,16,9,5,4,15,3,7,15,12,12,12,14,13,12,4,11,10,2,6,9,5,4,8,7,2,6,3,1,1,5,4,1,6,6,5,4,3,1,0,3,2,2,1,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,3,2,1,11,7,6,10,9,8,5])))
    [(p0,p34),(p373,p36),(p373,p35),(p373,p48),(p372,p37),(p376,p36),(p376,p35),(p376,p48),(p375,p37),(p377,p57),(p378,p41),(p0,p34),(p375,p41),(p373,p44),(p373,p43),(p372,p45),(p373,p54),(p373,p64),(p379,p54),(p372,p66),(p379,p54),(p0,p34),(p373,p42),(p373,p60),(p372,p191),(p372,p92),(p0,p34),(p379,p48),(p372,p91),(p372,p61),(p379,p48),(p383,p57),(p383,p90),(p383,p90),(p389,p43),(p383,p39),(p403,p36),(p386,p57),(p383,p39),(p376,p64),(p383,p39),(p382,p54),(p386,p39),(p387,p54),(p375,p64),(p375,p66),(p387,p54),(p383,p95),(p378,p95),(p378,p415),(p413,p41),(p386,p39),(p376,p44),(p376,p43),(p375,p45),(p376,p54),(p383,p57),(p383,p90),(p383,p90),(p403,p44),(p383,p57),(p389,p35),(p395,p50),(p392,p54),(p394,p56),(p392,p54),(p0,p34),(p397,p51),(p398,p244),(p395,p47),(p398,p86),(p0,p34),(p392,p48),(p398,p85),(p394,p49),(p392,p48),(p395,p39),(p399,p39),(p396,p54),(p399,p39),(p395,p50),(p395,p39),(p392,p54),(p398,p50),(p394,p56),(p392,p54),(p382,p87),(p399,p88),(p382,p416),(p394,p41),(p395,p39),(p375,p41),(p0,p34),(p377,p39),(p378,p41),(p383,p93),(p376,p64),(p386,p39),(p387,p54),(p413,p41),(p375,p66),(p387,p54),(p386,p39),(p383,p57),(p378,p95),(p382,p48),(p383,p57),(p378,p415),(p375,p64),(p386,p39),(p399,p87),(p395,p50),(p395,p39),(p392,p54),(p394,p41),(p394,p56),(p392,p54),(p395,p57),(p382,p87),(p396,p48),(p399,p57),(p399,p57),(p382,p416),(p398,p50),(p395,p39),(p376,p96),(p398,p57),(p376,p97),(p399,p51),(p376,p108),(p399,p75),(p382,p107),(p398,p421),(p399,p75),(p376,p105),(p399,p72),(p404,p104),(p394,p422),(p399,p72),(p0,p34),(p382,p51),(p387,p102),(p376,p97),(p382,p51),(p398,p57),(p376,p96),(p382,p225),(p382,p101),(p376,p100),(p382,p254),(p404,p99),(p376,p98)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (47,atPair 47,[0,4,3,2,1,11,7,6,10,9,8,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D047 (.c18_9772,0) (.c18_9772,0) [0,4,3,2,1,11,7,6,10,9,8,5] data hints = true
  decide +kernel

end C037


namespace C038
def hints : List Nat := [21,20,19,18,15,17,17,13,15,7,8,1,1,14,18,18,0,10,3,7,0,0,16,11,11,10,11,8,6,16,6,11,4,3,16,17,16,14,9,15,14,14,13,12,12,6,12,13,12,2,9,5,9,11,10,5,4,9,2,5,7,8,7,6,5,4,4,3,2,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,2,1,4,3,11,8,10,6,9,7,5])))
    [(p0,p34),(p423,p39),(p423,p57),(p424,p57),(p425,p51),(p424,p39),(p426,p39),(p426,p57),(p427,p57),(p428,p51),(p427,p39),(p0,p34),(p425,p39),(p425,p57),(p429,p39),(p0,p34),(p429,p39),(p423,p39),(p425,p42),(p424,p57),(p430,p194),(p424,p46),(p431,p347),(p424,p48),(p432,p57),(p433,p42),(p434,p54),(p435,p198),(p430,p194),(p436,p57),(p437,p42),(p431,p244),(p424,p46),(p438,p42),(p439,p39),(p440,p42),(p441,p74),(p442,p39),(p443,p54),(p427,p54),(p444,p196),(p427,p38),(p442,p39),(p445,p48),(p446,p46),(p429,p363),(p442,p196),(p435,p51),(p447,p39),(p436,p192),(p448,p51),(p441,p46),(p447,p57),(p448,p188),(p426,p39),(p428,p42),(p427,p57),(p449,p42),(p450,p39),(p451,p39),(p438,p51),(p452,p38),(p453,p192),(p454,p238),(p455,p54),(p456,p39),(p457,p42),(p458,p74),(p452,p38),(p452,p54),(p459,p51),(p455,p54),(p460,p190),(p454,p62),(p461,p39),(p454,p46),(p453,p192),(p462,p54),(p455,p54),(p461,p57),(p452,p54),(p463,p192),(p464,p266),(p452,p38),(p465,p51),(p466,p39),(p467,p46),(p468,p42),(p451,p192),(p466,p39),(p469,p194),(p428,p198),(p442,p39),(p470,p38),(p437,p100),(p471,p57),(p428,p190),(p447,p67),(p437,p410),(p442,p330),(p447,p337),(p464,p38),(p442,p53),(p465,p202),(p465,p245),(p437,p246),(p465,p212),(p472,p71),(p473,p97),(p465,p211),(p448,p210),(p437,p338),(p474,p58),(p440,p115),(p453,p189),(p440,p280),(p453,p64),(p468,p217),(p440,p46),(p475,p212),(p475,p211),(p466,p240),(p475,p202),(p476,p57),(p477,p251),(p475,p203),(p440,p117),(p447,p98),(p446,p52),(p447,p100),(p453,p51),(p447,p121),(p440,p75),(p441,p247),(p440,p366),(p447,p124),(p440,p69),(p478,p300),(p479,p483),(p440,p365),(p466,p42),(p480,p484),(p481,p42),(p475,p102),(p458,p251),(p481,p252),(p458,p253),(p441,p42),(p458,p98),(p481,p103),(p482,p217),(p458,p100),(p473,p485),(p482,p486)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,2,1,4,3,11,8,10,6,9,7,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,2,1,4,3,11,8,10,6,9,7,5] data hints = true
  decide +kernel

end C038


namespace C039
def hints : List Nat := [21,20,19,18,17,17,0,9,8,9,0,0,12,18,18,15,15,12,9,6,15,6,16,10,7,10,11,10,8,5,4,5,11,5,11,17,13,14,14,16,6,13,4,14,3,16,15,2,1,14,13,12,4,11,10,8,9,7,1,1,8,7,6,5,4,2,3,3,2,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,2,1,4,3,11,10,8,7,9,6,5])))
    [(p0,p34),(p424,p39),(p424,p57),(p423,p57),(p425,p51),(p423,p39),(p427,p39),(p427,p57),(p426,p57),(p428,p51),(p426,p39),(p0,p34),(p429,p57),(p429,p39),(p425,p57),(p0,p34),(p425,p57),(p424,p57),(p425,p42),(p423,p57),(p424,p38),(p430,p196),(p431,p347),(p434,p48),(p432,p57),(p437,p42),(p424,p54),(p487,p71),(p424,p38),(p433,p42),(p434,p48),(p435,p198),(p431,p244),(p440,p42),(p488,p39),(p439,p57),(p438,p42),(p442,p39),(p489,p54),(p445,p54),(p446,p46),(p442,p194),(p442,p39),(p427,p48),(p444,p196),(p429,p363),(p427,p46),(p448,p42),(p447,p57),(p441,p38),(p435,p42),(p435,p194),(p447,p39),(p436,p192),(p427,p57),(p428,p42),(p426,p57),(p438,p42),(p451,p39),(p449,p51),(p441,p58),(p453,p192),(p452,p38),(p454,p238),(p452,p54),(p456,p39),(p459,p42),(p460,p198),(p453,p192),(p455,p54),(p490,p39),(p457,p51),(p454,p62),(p452,p38),(p461,p39),(p463,p188),(p452,p38),(p491,p54),(p452,p54),(p461,p57),(p455,p54),(p454,p38),(p464,p266),(p453,p192),(p468,p42),(p466,p57),(p469,p196),(p465,p51),(p467,p46),(p466,p57),(p468,p196),(p428,p198),(p442,p57),(p470,p38),(p437,p105),(p471,p39),(p428,p190),(p492,p67),(p437,p112),(p442,p347),(p437,p353),(p442,p50),(p448,p247),(p464,p38),(p465,p211),(p465,p212),(p447,p213),(p465,p245),(p437,p410),(p465,p202),(p493,p57),(p473,p251),(p466,p58),(p440,p117),(p453,p295),(p466,p299),(p440,p46),(p453,p191),(p475,p202),(p475,p203),(p440,p204),(p477,p97),(p475,p212),(p468,p217),(p440,p300),(p475,p211),(p494,p74),(p447,p100),(p479,p63),(p447,p98),(p461,p51),(p447,p124),(p440,p69),(p495,p338),(p479,p497),(p440,p368),(p447,p121),(p440,p72),(p480,p207),(p440,p366),(p496,p42),(p480,p498),(p481,p42),(p475,p120),(p458,p215),(p481,p223),(p458,p224),(p481,p106),(p481,p247),(p458,p105),(p473,p499),(p441,p51),(p458,p108),(p481,p500)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,2,1,4,3,11,10,8,7,9,6,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,2,1,4,3,11,10,8,7,9,6,5] data hints = true
  decide +kernel

end C039


namespace C040
def hints : List Nat := [12,16,16,15,12,18,21,18,18,20,19,1,18,17,17,13,15,17,17,9,7,13,16,9,16,8,14,4,15,7,13,15,5,4,4,15,1,14,14,14,13,12,11,11,10,11,11,11,10,10,9,9,2,8,6,5,3,8,3,9,2,8,0,8,7,6,7,2,1,6,6,5,3,5,5,4,0,3,2,1,0,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,2,3,4,1,5,8,10,6,9,7,11])))
    [(p432,p39),(p434,p48),(p424,p38),(p431,p195),(p424,p54),(p427,p48),(p427,p46),(p445,p54),(p429,p197),(p442,p194),(p442,p39),(p443,p54),(p444,p196),(p442,p39),(p446,p46),(p434,p48),(p430,p196),(p431,p53),(p424,p38),(p423,p57),(p425,p42),(p424,p57),(p0,p34),(p433,p42),(p423,p39),(p435,p198),(p423,p57),(p436,p57),(p437,p42),(p424,p57),(p425,p51),(p424,p39),(p447,p39),(p435,p196),(p441,p46),(p447,p57),(p448,p188),(p0,p34),(p426,p57),(p425,p57),(p426,p39),(p0,p34),(p427,p39),(p429,p39),(p428,p42),(p427,p57),(p435,p51),(p438,p42),(p439,p39),(p501,p74),(p448,p51),(p488,p57),(p440,p42),(p441,p74),(p470,p38),(p442,p50),(p464,p48),(p442,p347),(p479,p213),(p448,p112),(p437,p410),(p447,p213),(p453,p272),(p453,p44),(p464,p510),(p456,p57),(p459,p51),(p468,p511),(p502,p54),(p453,p35),(p457,p42),(p453,p48),(p468,p512),(p464,p271),(p453,p298),(p470,p57),(p503,p57),(p453,p298),(p479,p301),(p453,p48),(p453,p35),(p464,p282),(p441,p350),(p440,p301),(p440,p59),(p468,p194),(p441,p513),(p504,p267),(p440,p59),(p440,p301),(p468,p305),(p479,p337),(p505,p57),(p437,p209),(p437,p114),(p437,p98),(p426,p57),(p428,p42),(p427,p57),(p465,p202),(p465,p245),(p449,p51),(p465,p212),(p442,p57),(p437,p58),(p473,p97),(p465,p211),(p447,p57),(p450,p57),(p506,p39),(p451,p57),(p438,p42),(p440,p71),(p453,p267),(p440,p57),(p502,p48),(p480,p284),(p464,p275),(p453,p43),(p440,p281),(p481,p514),(p467,p298),(p440,p72),(p440,p72),(p507,p306),(p467,p43),(p440,p284),(p463,p192),(p442,p51),(p442,p42),(p461,p42),(p447,p42),(p440,p281),(p440,p301),(p447,p51),(p440,p302),(p448,p98),(p428,p201),(p440,p284),(p496,p51),(p451,p213),(p481,p42),(p475,p102),(p458,p307),(p481,p252),(p441,p105),(p458,p308),(p441,p42),(p507,p302),(p458,p515),(p481,p516),(p481,p103),(p508,p281),(p458,p517),(p509,p518),(p482,p98)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,2,3,4,1,5,8,10,6,9,7,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,2,3,4,1,5,8,10,6,9,7,11] data hints = true
  decide +kernel

end C040


namespace C041
def hints : List Nat := [9,2,8,20,20,15,21,2,20,20,19,18,2,0,16,15,16,16,14,9,12,12,12,17,10,9,11,8,17,10,11,1,17,10,17,5,3,11,1,11,8,16,13,15,15,14,14,13,14,4,13,13,0,7,7,7,12,11,10,6,3,4,7,9,8,0,5,6,3,4,7,1,0,5,6,3,4,6,5,4,3,2,1,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,2,3,4,1,5,10,8,7,9,6,11])))
    [(p432,p39),(p424,p46),(p430,p194),(p431,p195),(p434,p54),(p445,p48),(p442,p196),(p427,p54),(p429,p197),(p427,p38),(p442,p39),(p489,p54),(p446,p46),(p443,p48),(p442,p39),(p424,p48),(p424,p46),(p431,p53),(p430,p194),(p424,p57),(p423,p39),(p425,p42),(p0,p34),(p437,p42),(p424,p39),(p487,p71),(p424,p57),(p433,p42),(p423,p57),(p435,p198),(p425,p51),(p423,p39),(p447,p57),(p441,p38),(p435,p194),(p447,p39),(p436,p192),(p0,p34),(p429,p57),(p427,p57),(p427,p39),(p0,p34),(p426,p39),(p425,p57),(p428,p42),(p426,p57),(p448,p42),(p440,p42),(p488,p39),(p441,p74),(p435,p42),(p439,p57),(p438,p42),(p501,p74),(p470,p38),(p442,p53),(p464,p48),(p442,p330),(p442,p74),(p479,p213),(p437,p338),(p437,p246),(p453,p298),(p464,p510),(p453,p35),(p456,p57),(p457,p51),(p468,p522),(p453,p44),(p502,p48),(p468,p523),(p459,p42),(p453,p54),(p464,p271),(p453,p272),(p470,p57),(p479,p284),(p453,p272),(p503,p39),(p453,p54),(p464,p282),(p453,p44),(p468,p337),(p440,p284),(p441,p107),(p440,p68),(p469,p196),(p467,p273),(p440,p68),(p467,p44),(p440,p284),(p479,p337),(p447,p243),(p437,p119),(p448,p338),(p437,p108),(p427,p57),(p426,p39),(p428,p42),(p465,p211),(p465,p212),(p438,p51),(p465,p245),(p506,p57),(p437,p71),(p465,p202),(p447,p39),(p473,p251),(p451,p57),(p442,p39),(p449,p42),(p441,p71),(p440,p58),(p453,p273),(p440,p39),(p453,p36),(p480,p274),(p464,p275),(p502,p54),(p440,p274),(p481,p524),(p519,p272),(p440,p75),(p440,p75),(p481,p525),(p462,p54),(p440,p277),(p451,p279),(p442,p42),(p442,p51),(p453,p42),(p447,p51),(p440,p274),(p448,p108),(p464,p337),(p440,p284),(p447,p42),(p440,p281),(p440,p277),(p466,p51),(p468,p240),(p481,p42),(p475,p120),(p458,p286),(p481,p223),(p480,p108),(p458,p287),(p481,p106),(p520,p281),(p458,p526),(p521,p527),(p441,p51),(p507,p274),(p458,p528),(p482,p529),(p481,p100)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,2,3,4,1,5,10,8,7,9,6,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,2,3,4,1,5,10,8,7,9,6,11] data hints = true
  decide +kernel

end C041


namespace C042
def hints : List Nat := [21,16,20,16,20,12,21,21,21,19,6,16,18,17,10,7,20,20,19,10,18,17,19,6,18,17,19,3,18,18,17,16,12,16,11,15,10,14,13,4,0,11,9,12,12,8,8,8,11,7,6,8,1,7,2,11,2,0,9,9,9,4,10,9,5,0,8,5,3,1,7,5,0,3,1,6,5,4,4,0,1,3,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,1,2,3,5,8,10,6,9,7,11])))
    [(p432,p57),(p430,p192),(p530,p54),(p423,p54),(p531,p266),(p423,p38),(p426,p38),(p442,p192),(p446,p238),(p505,p54),(p532,p57),(p446,p38),(p443,p48),(p489,p48),(p532,p39),(p432,p38),(p430,p191),(p533,p48),(p430,p295),(p430,p272),(p531,p547),(p430,p44),(p432,p39),(p437,p51),(p534,p48),(p535,p548),(p430,p43),(p535,p549),(p433,p51),(p430,p54),(p531,p334),(p430,p267),(p442,p71),(p446,p285),(p437,p300),(p437,p550),(p432,p57),(p536,p39),(p442,p48),(p431,p284),(p442,p298),(p429,p339),(p442,p35),(p435,p201),(p437,p284),(p441,p267),(p437,p59),(p487,p99),(p437,p59),(p436,p192),(p441,p35),(p437,p281),(p426,p38),(p426,p54),(p446,p62),(p442,p192),(p537,p39),(p441,p46),(p448,p192),(p537,p39),(p538,p194),(p452,p57),(p539,p57),(p540,p51),(p0,p34),(p457,p42),(p458,p74),(p452,p57),(p452,p39),(p459,p51),(p539,p39),(p460,p190),(p540,p42),(p539,p57),(p0,p34),(p452,p39),(p428,p39),(p452,p57),(p0,p34),(p539,p57),(p464,p57),(p540,p51),(p539,p39),(p465,p51),(p457,p42),(p467,p71),(p541,p39),(p468,p42),(p542,p39),(p459,p51),(p543,p58),(p446,p201),(p537,p201),(p437,p117),(p435,p300),(p437,p74),(p442,p267),(p437,p57),(p442,p43),(p487,p302),(p429,p336),(p471,p48),(p437,p302),(p437,p72),(p544,p551),(p495,p298),(p437,p72),(p544,p552),(p489,p48),(p437,p302),(p435,p352),(p440,p105),(p452,p57),(p539,p57),(p540,p51),(p475,p212),(p475,p211),(p459,p51),(p475,p202),(p466,p57),(p477,p251),(p475,p57),(p461,p39),(p475,p203),(p545,p57),(p440,p67),(p546,p51),(p467,p67),(p442,p51),(p442,p42),(p461,p42),(p447,p42),(p440,p281),(p440,p301),(p447,p51),(p440,p302),(p448,p98),(p428,p201),(p440,p284),(p496,p51),(p451,p213),(p481,p42),(p475,p102),(p458,p307),(p481,p252),(p441,p105),(p458,p308),(p441,p42),(p507,p302),(p458,p515),(p481,p516),(p481,p103),(p508,p281),(p458,p517),(p509,p518),(p482,p98)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,4,1,2,3,5,8,10,6,9,7,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,4,1,2,3,5,8,10,6,9,7,11] data hints = true
  decide +kernel

end C042


namespace C043
def hints : List Nat := [21,20,4,19,16,20,12,12,21,12,21,21,18,17,4,19,8,8,19,20,20,18,19,6,19,18,17,1,18,17,17,16,16,9,16,15,14,13,2,0,11,7,9,12,12,11,11,11,6,3,9,6,5,10,10,10,10,9,7,7,4,8,8,5,3,2,2,2,1,5,0,1,7,6,5,4,3,3,2,1,1,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,1,2,3,5,10,8,7,9,6,11])))
    [(p432,p57),(p423,p38),(p423,p54),(p530,p54),(p531,p266),(p430,p192),(p505,p54),(p426,p38),(p446,p238),(p426,p54),(p532,p57),(p553,p192),(p489,p48),(p532,p39),(p446,p46),(p432,p38),(p430,p64),(p533,p48),(p430,p189),(p430,p298),(p430,p35),(p531,p547),(p432,p39),(p433,p51),(p430,p36),(p535,p557),(p534,p54),(p437,p51),(p430,p48),(p535,p558),(p531,p334),(p430,p273),(p446,p285),(p435,p115),(p437,p117),(p537,p285),(p432,p57),(p431,p277),(p442,p54),(p536,p57),(p442,p272),(p442,p44),(p429,p339),(p487,p276),(p437,p277),(p487,p559),(p554,p273),(p437,p68),(p437,p68),(p448,p188),(p437,p274),(p448,p342),(p442,p192),(p505,p54),(p446,p62),(p426,p38),(p537,p57),(p448,p192),(p441,p46),(p537,p57),(p435,p196),(p539,p57),(p540,p51),(p452,p39),(p0,p34),(p459,p42),(p460,p198),(p539,p57),(p539,p39),(p490,p39),(p457,p51),(p452,p39),(p540,p42),(p452,p57),(p0,p34),(p464,p39),(p539,p39),(p539,p57),(p0,p34),(p452,p57),(p428,p39),(p540,p51),(p452,p39),(p468,p42),(p459,p42),(p543,p71),(p542,p39),(p465,p51),(p541,p39),(p457,p51),(p467,p58),(p446,p201),(p445,p57),(p437,p239),(p437,p115),(p437,p67),(p442,p273),(p437,p39),(p471,p54),(p487,p284),(p429,p336),(p442,p36),(p437,p281),(p437,p75),(p544,p560),(p441,p272),(p437,p75),(p555,p285),(p441,p36),(p437,p281),(p444,p196),(p440,p100),(p539,p57),(p540,p51),(p452,p39),(p475,p202),(p475,p203),(p546,p51),(p477,p97),(p475,p212),(p466,p39),(p556,p57),(p545,p39),(p475,p211),(p461,p57),(p440,p74),(p475,p39),(p459,p51),(p442,p42),(p442,p51),(p453,p42),(p447,p51),(p440,p274),(p448,p108),(p464,p337),(p440,p284),(p447,p42),(p440,p281),(p440,p277),(p466,p51),(p468,p240),(p481,p42),(p475,p120),(p458,p286),(p481,p223),(p480,p108),(p458,p287),(p481,p106),(p520,p281),(p458,p526),(p521,p527),(p441,p51),(p507,p274),(p458,p528),(p482,p529),(p481,p100)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,4,1,2,3,5,10,8,7,9,6,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,4,1,2,3,5,10,8,7,9,6,11] data hints = true
  decide +kernel

end C043


namespace C044
def hints : List Nat := [18,17,18,16,21,18,20,19,10,21,18,20,14,13,13,14,19,12,13,21,7,20,21,12,20,14,13,19,14,1,19,19,17,18,16,17,15,17,16,16,16,9,8,9,7,7,9,2,9,2,15,15,2,10,6,6,15,14,8,11,13,11,11,12,11,10,8,6,9,8,7,6,6,3,2,5,5,3,5,1,5,3,4,4,4,4,3,2,1,1,0,0,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,3,2,1,11,8,10,6,9,7,5])))
    [(p0,p34),(p430,p43),(p430,p54),(p531,p334),(p430,p267),(p442,p43),(p442,p54),(p429,p334),(p442,p267),(p431,p59),(p427,p51),(p432,p39),(p429,p218),(p534,p54),(p430,p35),(p531,p271),(p430,p298),(p430,p188),(p423,p48),(p531,p193),(p423,p46),(p0,p34),(p437,p51),(p430,p192),(p535,p548),(p530,p54),(p535,p549),(p433,p51),(p531,p266),(p423,p38),(p437,p284),(p441,p267),(p437,p59),(p437,p59),(p441,p35),(p437,p281),(p532,p57),(p446,p38),(p424,p57),(p442,p188),(p424,p57),(p443,p48),(p505,p48),(p532,p39),(p429,p193),(p426,p46),(p435,p201),(p437,p204),(p437,p300),(p487,p99),(p487,p564),(p471,p54),(p442,p35),(p429,p271),(p442,p298),(p437,p301),(p437,p59),(p495,p267),(p437,p59),(p437,p301),(p435,p305),(p539,p46),(p561,p54),(p464,p197),(p453,p194),(p0,p34),(p459,p51),(p468,p511),(p539,p54),(p539,p38),(p457,p42),(p561,p48),(p468,p512),(p464,p363),(p453,p57),(p427,p57),(p462,p48),(p539,p48),(p562,p194),(p427,p57),(p539,p46),(p453,p57),(p561,p54),(p454,p38),(p464,p197),(p441,p350),(p496,p213),(p440,p410),(p441,p513),(p451,p221),(p429,p69),(p426,p42),(p437,p57),(p487,p59),(p437,p117),(p442,p188),(p537,p201),(p426,p48),(p435,p368),(p429,p193),(p426,p46),(p537,p57),(p424,p39),(p544,p551),(p441,p38),(p424,p39),(p544,p552),(p448,p188),(p537,p57),(p538,p196),(p440,p112),(p539,p46),(p440,p209),(p561,p54),(p563,p218),(p464,p197),(p453,p194),(p496,p57),(p481,p514),(p427,p39),(p427,p39),(p507,p306),(p467,p38),(p496,p39),(p451,p192),(p447,p98),(p446,p52),(p447,p100),(p453,p51),(p447,p121),(p440,p75),(p441,p247),(p440,p366),(p447,p124),(p440,p69),(p478,p300),(p479,p483),(p440,p365),(p466,p42),(p480,p484),(p481,p42),(p475,p102),(p458,p251),(p481,p252),(p458,p253),(p441,p42),(p458,p98),(p481,p103),(p482,p217),(p458,p100),(p473,p485),(p482,p486)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,4,3,2,1,11,8,10,6,9,7,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,4,3,2,1,11,8,10,6,9,7,5] data hints = true
  decide +kernel

end C044


namespace C045
def hints : List Nat := [21,21,21,21,17,16,4,13,13,17,12,12,11,19,11,19,11,14,18,12,19,17,18,0,12,11,14,20,19,18,14,18,17,16,4,17,13,9,9,8,8,16,16,8,15,5,5,8,13,14,13,3,12,11,6,9,3,3,6,6,10,9,3,0,0,8,7,7,1,0,7,1,4,6,5,4,3,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,3,2,1,11,8,10,7,9,6,5])))
    [(p0,p34),(p430,p43),(p430,p48),(p531,p334),(p430,p273),(p442,p43),(p442,p48),(p429,p334),(p442,p273),(p431,p59),(p427,p51),(p432,p39),(p429,p218),(p534,p54),(p430,p35),(p531,p271),(p430,p272),(p430,p188),(p530,p48),(p531,p193),(p430,p188),(p0,p34),(p437,p51),(p565,p74),(p430,p192),(p566,p57),(p535,p548),(p530,p54),(p437,p51),(p530,p54),(p535,p558),(p531,p266),(p437,p284),(p441,p267),(p437,p274),(p448,p342),(p532,p57),(p446,p38),(p0,p34),(p442,p188),(p0,p34),(p443,p48),(p505,p48),(p532,p39),(p505,p48),(p446,p46),(p429,p193),(p435,p201),(p437,p204),(p441,p198),(p493,p57),(p487,p564),(p471,p54),(p442,p35),(p429,p271),(p442,p272),(p437,p301),(p495,p267),(p441,p44),(p437,p284),(p539,p46),(p539,p54),(p464,p197),(p539,p38),(p0,p34),(p459,p51),(p459,p57),(p468,p511),(p539,p54),(p459,p198),(p539,p38),(p468,p523),(p459,p42),(p464,p363),(p539,p46),(p453,p57),(p0,p34),(p462,p48),(p539,p48),(p562,p194),(p0,p34),(p539,p46),(p453,p57),(p464,p197),(p539,p38),(p441,p350),(p496,p213),(p567,p57),(p451,p221),(p459,p198),(p429,p69),(p427,p42),(p437,p57),(p487,p75),(p447,p67),(p442,p188),(p437,p239),(p505,p48),(p538,p366),(p429,p193),(p442,p188),(p537,p57),(p0,p34),(p481,p190),(p0,p34),(p441,p38),(p555,p285),(p441,p38),(p537,p39),(p435,p194),(p459,p190),(p539,p46),(p496,p243),(p539,p54),(p451,p249),(p464,p197),(p539,p38),(p496,p57),(p477,p58),(p0,p34),(p0,p34),(p481,p525),(p468,p196),(p496,p57),(p563,p188),(p466,p42),(p446,p52),(p466,p42),(p453,p51),(p466,p42),(p459,p57),(p467,p198),(p496,p74),(p466,p42),(p568,p57),(p488,p71),(p479,p483),(p459,p198),(p496,p42),(p480,p498),(p477,p127),(p0,p34),(p569,p51),(p477,p126),(p569,p51),(p477,p126),(p569,p51),(p477,p126),(p570,p198),(p569,p51),(p520,p74),(p481,p500)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,4,3,2,1,11,8,10,7,9,6,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,4,3,2,1,11,8,10,7,9,6,5] data hints = true
  decide +kernel

end C045


namespace C046
def hints : List Nat := [18,18,17,16,18,17,16,12,12,18,21,16,11,11,21,21,11,19,19,21,6,4,4,20,11,19,5,19,18,17,16,5,17,16,10,14,8,14,13,12,14,13,8,13,15,14,13,13,5,5,12,8,10,6,10,11,1,9,9,10,9,1,3,3,6,8,0,3,7,3,6,0,5,4,0,3,0,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,3,2,1,11,10,8,6,9,7,5])))
    [(p0,p34),(p430,p36),(p430,p54),(p531,p334),(p430,p267),(p442,p36),(p442,p54),(p429,p334),(p442,p267),(p431,p75),(p426,p42),(p432,p39),(p429,p218),(p430,p44),(p534,p48),(p531,p271),(p430,p298),(p423,p46),(p423,p48),(p531,p193),(p423,p46),(p0,p34),(p433,p51),(p433,p198),(p423,p38),(p433,p57),(p535,p557),(p423,p54),(p535,p549),(p433,p51),(p531,p266),(p423,p38),(p437,p277),(p554,p273),(p441,p35),(p437,p281),(p532,p57),(p553,p192),(p0,p34),(p426,p46),(p0,p34),(p489,p48),(p426,p48),(p532,p39),(p429,p193),(p426,p46),(p487,p276),(p537,p240),(p435,p249),(p438,p198),(p495,p57),(p442,p44),(p471,p48),(p429,p271),(p442,p298),(p437,p284),(p441,p273),(p437,p301),(p435,p305),(p453,p196),(p561,p54),(p464,p197),(p453,p194),(p0,p34),(p457,p51),(p476,p57),(p468,p522),(p561,p54),(p466,p71),(p453,p194),(p457,p42),(p561,p48),(p468,p512),(p464,p363),(p453,p57),(p0,p34),(p491,p48),(p561,p48),(p454,p38),(p0,p34),(p453,p196),(p453,p57),(p561,p54),(p454,p38),(p464,p197),(p468,p337),(p440,p246),(p476,p57),(p480,p572),(p458,p198),(p429,p69),(p426,p42),(p437,p39),(p487,p59),(p438,p190),(p426,p46),(p537,p201),(p426,p48),(p435,p368),(p429,p193),(p426,p46),(p537,p39),(p0,p34),(p473,p74),(p0,p34),(p544,p552),(p448,p188),(p537,p57),(p538,p196),(p466,p58),(p453,p196),(p440,p209),(p561,p54),(p563,p218),(p464,p197),(p453,p194),(p496,p39),(p571,p198),(p0,p34),(p467,p46),(p0,p34),(p507,p306),(p467,p38),(p496,p39),(p451,p192),(p466,p42),(p479,p63),(p466,p42),(p461,p51),(p466,p42),(p476,p57),(p563,p74),(p479,p497),(p459,p198),(p466,p42),(p459,p57),(p458,p198),(p466,p71),(p466,p42),(p480,p484),(p507,p126),(p0,p34),(p569,p42),(p507,p127),(p569,p42),(p507,p127),(p571,p190),(p569,p42),(p508,p58),(p507,p127),(p569,p42),(p482,p486)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,4,3,2,1,11,10,8,6,9,7,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,4,3,2,1,11,10,8,6,9,7,5] data hints = true
  decide +kernel

end C046


namespace C047
def hints : List Nat := [17,16,17,17,20,15,20,12,12,18,21,21,19,21,19,11,21,19,18,18,20,13,20,8,18,19,18,3,2,12,3,16,15,17,16,16,11,11,15,10,14,14,14,13,14,15,14,5,9,13,3,13,12,1,9,8,7,10,4,9,4,11,10,4,5,5,10,8,9,8,8,0,8,7,6,6,7,7,2,6,6,5,5,4,1,4,3,2,1,2,0,0,2,1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 0 (Sync.value [0,4,3,2,1,11,10,8,7,9,6,5])))
    [(p0,p34),(p430,p36),(p430,p48),(p531,p334),(p430,p273),(p442,p36),(p442,p48),(p429,p334),(p442,p273),(p431,p75),(p426,p42),(p432,p39),(p429,p218),(p430,p44),(p534,p48),(p531,p271),(p430,p272),(p423,p46),(p530,p48),(p531,p193),(p430,p188),(p0,p34),(p433,p51),(p423,p38),(p535,p557),(p423,p54),(p437,p51),(p530,p54),(p535,p558),(p531,p266),(p437,p277),(p554,p273),(p437,p68),(p437,p68),(p437,p274),(p448,p342),(p532,p57),(p553,p192),(p424,p39),(p426,p46),(p424,p39),(p489,p48),(p426,p48),(p532,p39),(p505,p48),(p446,p46),(p429,p193),(p487,p276),(p537,p240),(p487,p559),(p435,p249),(p437,p117),(p442,p44),(p471,p48),(p429,p271),(p442,p272),(p437,p284),(p437,p68),(p441,p273),(p437,p68),(p441,p44),(p437,p284),(p453,p196),(p539,p54),(p464,p197),(p539,p38),(p0,p34),(p457,p51),(p468,p522),(p561,p54),(p453,p194),(p468,p523),(p459,p42),(p464,p363),(p539,p46),(p453,p57),(p427,p39),(p491,p48),(p561,p48),(p454,p38),(p427,p39),(p453,p196),(p453,p57),(p464,p197),(p539,p38),(p468,p337),(p440,p246),(p441,p107),(p480,p572),(p440,p338),(p429,p69),(p427,p42),(p437,p39),(p487,p75),(p437,p115),(p426,p46),(p437,p239),(p505,p48),(p538,p366),(p429,p193),(p442,p188),(p537,p39),(p424,p57),(p544,p560),(p424,p57),(p555,p285),(p441,p38),(p537,p39),(p435,p194),(p440,p410),(p453,p196),(p496,p243),(p539,p54),(p451,p249),(p464,p197),(p539,p38),(p496,p39),(p481,p524),(p467,p46),(p427,p57),(p427,p57),(p481,p525),(p468,p196),(p496,p57),(p563,p188),(p447,p100),(p479,p63),(p447,p98),(p461,p51),(p447,p124),(p440,p69),(p495,p338),(p479,p497),(p440,p368),(p447,p121),(p440,p72),(p480,p207),(p440,p366),(p496,p42),(p480,p498),(p481,p42),(p475,p120),(p458,p215),(p481,p223),(p458,p224),(p481,p106),(p481,p247),(p458,p105),(p473,p499),(p441,p51),(p458,p108),(p481,p500)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (48,atPair 48,[0,4,3,2,1,11,10,8,7,9,6,5]) := by
  refine ⟨data,hints,?_⟩
  change verify D048 (.c18_9772,0) (.c18_9772,0) [0,4,3,2,1,11,10,8,7,9,6,5] data hints = true
  decide +kernel

end C047


namespace C048
def hints : List Nat := [10,15,19,18,10,17,16,15,1,14,13,1,12,11,10,1,9,8,1,1,7,6,1,5,5,4,4,4,5,3,3,3,5,4,3,1,2,2,2,5,4,2,1,3,2,1,0,0,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 9 (Sync.value [0,1,2,6,7,8,3,4,5,9,10,11])))
    [(p0,p34),(p0,p34),(p573,p613),(p573,p614),(p0,p34),(p0,p34),(p573,p613),(p573,p614),(p0,p34),(p574,p615),(p575,p616),(p0,p34),(p0,p34),(p576,p615),(p574,p616),(p0,p34),(p575,p615),(p574,p615),(p575,p616),(p577,p617),(p578,p615),(p579,p616),(p0,p34),(p580,p615),(p581,p615),(p581,p615),(p579,p616),(p0,p34),(p581,p616),(p582,p618),(p583,p616),(p584,p615),(p574,p616),(p581,p616),(p580,p616),(p584,p616),(p585,p616),(p586,p615),(p0,p34),(p0,p34),(p587,p616),(p585,p615),(p0,p34),(p588,p616),(p589,p616),(p588,p615),(p590,p619),(p591,p616),(p579,p615),(p0,p34),(p579,p616),(p592,p616),(p592,p616),(p589,p615),(p592,p615),(p579,p615),(p0,p34),(p592,p615),(p593,p620),(p594,p615),(p595,p616),(p579,p615),(p595,p615),(p596,p54),(p597,p54),(p598,p48),(p599,p48),(p596,p48),(p598,p54),(p597,p48),(p600,p192),(p601,p54),(p602,p48),(p0,p34),(p603,p48),(p599,p54),(p602,p48),(p0,p34),(p600,p64),(p601,p48),(p603,p48),(p603,p54),(p603,p54),(p604,p121),(p0,p34),(p0,p34),(p605,p284),(p604,p54),(p604,p284),(p600,p54),(p595,p40),(p0,p34),(p605,p101),(p606,p48),(p604,p101),(p607,p48),(p604,p69),(p605,p281),(p604,p48),(p605,p107),(p606,p54),(p608,p333),(p597,p54),(p609,p48),(p0,p34),(p600,p99),(p610,p48),(p600,p99),(p610,p48),(p611,p69),(p604,p281),(p600,p48),(p597,p54),(p600,p104),(p610,p54),(p609,p549),(p602,p54),(p604,p107),(p607,p54),(p609,p48),(p600,p104),(p610,p54),(p602,p54),(p612,p411),(p604,p97),(p0,p34),(p595,p69),(p604,p40),(p611,p40)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (104,atPair 104,[0,1,2,6,7,8,3,4,5,9,10,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D104 (.c18_9772,9) (.c18_9772,9) [0,1,2,6,7,8,3,4,5,9,10,11] data hints = true
  decide +kernel

end C048


namespace C049
def hints : List Nat := [10,15,19,18,10,17,16,15,1,14,13,1,12,11,10,1,9,8,1,1,7,6,1,5,5,4,4,4,5,3,3,3,5,4,3,1,2,2,2,5,4,2,1,3,2,1,0,0,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 9 (Sync.value [0,2,1,7,6,8,4,3,5,9,10,11])))
    [(p0,p34),(p0,p34),(p621,p614),(p621,p614),(p0,p34),(p0,p34),(p621,p613),(p621,p613),(p0,p34),(p622,p615),(p623,p615),(p0,p34),(p0,p34),(p624,p616),(p622,p616),(p0,p34),(p623,p616),(p622,p615),(p623,p615),(p625,p660),(p626,p616),(p627,p615),(p0,p34),(p592,p616),(p628,p616),(p628,p615),(p627,p615),(p0,p34),(p628,p615),(p629,p661),(p630,p615),(p631,p616),(p622,p616),(p628,p616),(p592,p615),(p631,p615),(p632,p615),(p633,p616),(p0,p34),(p0,p34),(p634,p615),(p632,p616),(p0,p34),(p635,p615),(p636,p615),(p635,p616),(p637,p662),(p16,p616),(p627,p615),(p0,p34),(p627,p616),(p638,p616),(p638,p615),(p636,p616),(p638,p615),(p627,p615),(p0,p34),(p638,p616),(p639,p663),(p640,p615),(p641,p615),(p627,p615),(p641,p616),(p642,p54),(p643,p54),(p644,p54),(p645,p48),(p642,p48),(p644,p48),(p643,p48),(p646,p194),(p647,p48),(p648,p54),(p0,p34),(p649,p54),(p645,p54),(p648,p54),(p0,p34),(p646,p47),(p647,p54),(p649,p48),(p649,p48),(p649,p54),(p650,p97),(p0,p34),(p0,p34),(p651,p284),(p650,p48),(p650,p284),(p646,p48),(p652,p40),(p0,p34),(p651,p99),(p653,p54),(p650,p104),(p654,p48),(p650,p69),(p651,p281),(p650,p54),(p651,p104),(p653,p48),(p655,p297),(p643,p48),(p656,p54),(p0,p34),(p646,p101),(p657,p54),(p646,p107),(p657,p48),(p658,p69),(p650,p281),(p646,p54),(p643,p48),(p646,p107),(p657,p48),(p656,p523),(p648,p48),(p650,p99),(p654,p54),(p656,p54),(p646,p101),(p657,p54),(p648,p48),(p659,p118),(p650,p121),(p0,p34),(p652,p69),(p650,p40),(p658,p40)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (105,atPair 105,[0,2,1,7,6,8,4,3,5,9,10,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D105 (.c18_9772,9) (.c18_9772,9) [0,2,1,7,6,8,4,3,5,9,10,11] data hints = true
  decide +kernel

end C049


namespace C050
def hints : List Nat := [10,15,19,18,10,17,16,15,1,14,13,1,12,11,10,1,9,8,1,1,7,6,1,5,5,4,4,4,5,3,3,3,5,4,3,1,2,2,2,5,4,2,1,3,2,1,0,0,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 9 (Sync.value [1,0,2,6,8,7,3,5,4,9,10,11])))
    [(p0,p34),(p0,p34),(p664,p614),(p664,p613),(p0,p34),(p0,p34),(p664,p614),(p664,p613),(p0,p34),(p555,p615),(p544,p616),(p0,p34),(p0,p34),(p665,p615),(p555,p616),(p0,p34),(p473,p615),(p481,p615),(p473,p616),(p666,p696),(p407,p615),(p667,p616),(p0,p34),(p667,p615),(p668,p616),(p668,p616),(p667,p616),(p0,p34),(p668,p615),(p371,p697),(p374,p616),(p669,p615),(p481,p616),(p668,p615),(p667,p616),(p669,p616),(p670,p616),(p671,p615),(p0,p34),(p0,p34),(p672,p616),(p670,p615),(p0,p34),(p671,p616),(p670,p616),(p671,p615),(p673,p661),(p674,p616),(p667,p615),(p0,p34),(p675,p616),(p676,p615),(p676,p615),(p670,p615),(p676,p616),(p667,p615),(p0,p34),(p676,p616),(p677,p660),(p678,p615),(p679,p616),(p675,p615),(p679,p615),(p680,p54),(p681,p54),(p682,p48),(p683,p48),(p680,p48),(p682,p54),(p681,p48),(p684,p60),(p685,p54),(p686,p54),(p0,p34),(p649,p54),(p683,p54),(p686,p54),(p0,p34),(p684,p188),(p685,p48),(p649,p54),(p649,p48),(p649,p48),(p687,p121),(p0,p34),(p0,p34),(p688,p107),(p689,p54),(p687,p107),(p690,p54),(p687,p40),(p0,p34),(p688,p281),(p687,p48),(p687,p281),(p684,p48),(p669,p69),(p688,p101),(p689,p48),(p688,p284),(p687,p54),(p691,p523),(p692,p54),(p683,p48),(p0,p34),(p684,p99),(p693,p48),(p684,p99),(p693,p48),(p694,p69),(p687,p101),(p690,p48),(p692,p54),(p684,p104),(p693,p54),(p695,p118),(p686,p48),(p687,p284),(p684,p54),(p683,p48),(p684,p104),(p693,p54),(p686,p48),(p692,p297),(p687,p97),(p0,p34),(p687,p69),(p669,p40),(p694,p40)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (106,atPair 106,[1,0,2,6,8,7,3,5,4,9,10,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D106 (.c18_9772,9) (.c18_9772,9) [1,0,2,6,8,7,3,5,4,9,10,11] data hints = true
  decide +kernel

end C050


namespace C051
def hints : List Nat := [10,15,19,18,10,17,16,15,1,14,13,1,12,11,10,1,9,8,1,1,7,6,1,5,5,4,4,4,5,3,3,3,5,4,3,1,2,2,2,5,4,2,1,3,2,1,0,0,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 9 (Sync.value [1,2,0,8,6,7,5,3,4,9,10,11])))
    [(p0,p34),(p0,p34),(p698,p614),(p698,p614),(p0,p34),(p0,p34),(p698,p613),(p698,p613),(p0,p34),(p699,p615),(p699,p615),(p0,p34),(p0,p34),(p699,p616),(p699,p616),(p0,p34),(p700,p616),(p700,p615),(p700,p615),(p701,p697),(p388,p615),(p702,p616),(p0,p34),(p676,p615),(p703,p615),(p703,p616),(p702,p616),(p0,p34),(p703,p616),(p701,p696),(p388,p616),(p676,p615),(p700,p616),(p703,p615),(p676,p616),(p676,p616),(p704,p615),(p704,p616),(p0,p34),(p0,p34),(p704,p615),(p704,p616),(p0,p34),(p705,p615),(p705,p615),(p705,p616),(p706,p722),(p707,p616),(p702,p616),(p0,p34),(p708,p615),(p694,p616),(p694,p615),(p705,p616),(p694,p615),(p702,p616),(p0,p34),(p694,p616),(p706,p723),(p707,p615),(p708,p616),(p708,p616),(p708,p615),(p709,p48),(p709,p48),(p710,p54),(p710,p48),(p709,p54),(p710,p48),(p709,p54),(p711,p44),(p712,p54),(p713,p48),(p0,p34),(p649,p48),(p710,p54),(p713,p48),(p0,p34),(p711,p43),(p712,p48),(p649,p54),(p649,p54),(p649,p48),(p711,p121),(p0,p34),(p0,p34),(p711,p101),(p714,p54),(p711,p101),(p714,p54),(p715,p69),(p0,p34),(p711,p104),(p716,p48),(p711,p99),(p716,p54),(p717,p40),(p711,p107),(p714,p48),(p711,p99),(p716,p54),(p649,p118),(p718,p54),(p719,p54),(p0,p34),(p711,p284),(p711,p48),(p711,p281),(p711,p54),(p712,p40),(p711,p107),(p714,p48),(p718,p54),(p711,p281),(p711,p54),(p720,p523),(p713,p54),(p711,p104),(p716,p48),(p719,p54),(p711,p284),(p711,p48),(p713,p54),(p721,p297),(p711,p97),(p0,p34),(p715,p40),(p717,p69),(p712,p69)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (107,atPair 107,[1,2,0,8,6,7,5,3,4,9,10,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D107 (.c18_9772,9) (.c18_9772,9) [1,2,0,8,6,7,5,3,4,9,10,11] data hints = true
  decide +kernel

end C051


namespace C052
def hints : List Nat := [10,15,19,18,10,17,16,15,1,14,13,1,12,11,10,1,9,8,1,1,7,6,1,5,5,4,4,4,5,3,3,3,5,4,3,1,2,2,2,5,4,2,1,3,2,1,0,0,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 9 (Sync.value [2,0,1,7,8,6,4,5,3,9,10,11])))
    [(p0,p34),(p0,p34),(p7,p613),(p7,p613),(p0,p34),(p0,p34),(p7,p614),(p7,p614),(p0,p34),(p370,p616),(p263,p615),(p0,p34),(p0,p34),(p724,p616),(p370,p615),(p0,p34),(p362,p616),(p725,p616),(p362,p615),(p26,p723),(p726,p615),(p727,p616),(p0,p34),(p727,p615),(p728,p615),(p728,p616),(p727,p616),(p0,p34),(p728,p616),(p729,p722),(p730,p616),(p731,p616),(p725,p615),(p728,p615),(p727,p616),(p731,p615),(p732,p616),(p733,p616),(p0,p34),(p0,p34),(p734,p615),(p732,p615),(p0,p34),(p733,p615),(p732,p616),(p733,p616),(p29,p618),(p735,p615),(p727,p616),(p0,p34),(p736,p615),(p737,p615),(p737,p616),(p732,p615),(p737,p616),(p727,p616),(p0,p34),(p737,p615),(p738,p617),(p739,p616),(p653,p615),(p736,p616),(p653,p616),(p740,p48),(p741,p54),(p742,p48),(p743,p48),(p740,p54),(p742,p54),(p741,p48),(p744,p50),(p745,p48),(p746,p48),(p0,p34),(p747,p54),(p743,p54),(p746,p48),(p0,p34),(p744,p196),(p745,p54),(p747,p48),(p747,p48),(p747,p54),(p748,p97),(p0,p34),(p0,p34),(p749,p104),(p750,p48),(p748,p99),(p751,p54),(p748,p40),(p0,p34),(p749,p281),(p748,p54),(p748,p281),(p744,p54),(p752,p69),(p749,p99),(p750,p54),(p749,p284),(p748,p48),(p753,p549),(p754,p48),(p743,p54),(p0,p34),(p744,p107),(p755,p48),(p744,p101),(p755,p54),(p756,p69),(p748,p104),(p751,p48),(p754,p48),(p744,p101),(p755,p54),(p757,p411),(p746,p54),(p748,p284),(p744,p48),(p743,p54),(p744,p107),(p755,p48),(p746,p54),(p754,p333),(p748,p121),(p0,p34),(p748,p69),(p752,p40),(p756,p40)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (108,atPair 108,[2,0,1,7,8,6,4,5,3,9,10,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D108 (.c18_9772,9) (.c18_9772,9) [2,0,1,7,8,6,4,5,3,9,10,11] data hints = true
  decide +kernel

end C052


namespace C053
def hints : List Nat := [10,15,19,18,10,17,16,15,1,14,13,1,12,11,10,1,9,8,1,1,7,6,1,5,5,4,4,4,5,3,3,3,5,4,3,1,2,2,2,5,4,2,1,3,2,1,0,0,0,0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def data : List Row :=
  List.zip ((rows 13).filter (fastRemain .c18_9772 .c18_9772 9 (Sync.value [2,1,0,8,7,6,5,4,3,9,10,11])))
    [(p0,p34),(p0,p34),(p758,p613),(p758,p613),(p0,p34),(p0,p34),(p758,p614),(p758,p614),(p0,p34),(p759,p616),(p759,p615),(p0,p34),(p0,p34),(p759,p616),(p759,p615),(p0,p34),(p760,p616),(p760,p616),(p760,p615),(p31,p663),(p761,p615),(p762,p615),(p0,p34),(p763,p616),(p764,p615),(p764,p616),(p762,p615),(p0,p34),(p764,p616),(p31,p662),(p761,p616),(p763,p615),(p760,p615),(p764,p615),(p763,p615),(p763,p616),(p733,p616),(p733,p616),(p0,p34),(p0,p34),(p733,p615),(p733,p615),(p0,p34),(p732,p615),(p732,p616),(p732,p616),(p29,p620),(p739,p616),(p762,p615),(p0,p34),(p765,p616),(p727,p616),(p727,p615),(p732,p615),(p727,p615),(p762,p615),(p0,p34),(p727,p616),(p29,p619),(p739,p615),(p765,p616),(p765,p615),(p765,p615),(p766,p48),(p766,p54),(p767,p54),(p767,p54),(p766,p54),(p767,p48),(p766,p48),(p768,p35),(p769,p54),(p770,p54),(p0,p34),(p771,p48),(p767,p48),(p770,p54),(p0,p34),(p768,p36),(p769,p48),(p771,p54),(p771,p54),(p771,p48),(p768,p121),(p0,p34),(p0,p34),(p768,p99),(p772,p54),(p768,p104),(p772,p48),(p773,p69),(p0,p34),(p768,p107),(p774,p48),(p768,p107),(p774,p48),(p775,p40),(p768,p104),(p772,p48),(p768,p101),(p774,p54),(p771,p411),(p776,p48),(p777,p48),(p0,p34),(p768,p281),(p768,p54),(p768,p284),(p768,p48),(p769,p40),(p768,p99),(p772,p54),(p776,p48),(p768,p284),(p768,p48),(p778,p549),(p770,p48),(p768,p101),(p774,p54),(p777,p48),(p768,p281),(p768,p54),(p770,p48),(p779,p333),(p768,p97),(p0,p34),(p773,p40),(p775,p69),(p769,p69)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem checked : Checked (109,atPair 109,[2,1,0,8,7,6,5,4,3,9,10,11]) := by
  refine ⟨data,hints,?_⟩
  change verify D109 (.c18_9772,9) (.c18_9772,9) [2,1,0,8,7,6,5,4,3,9,10,11] data hints = true
  decide +kernel

end C053


set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
def family : List Entry := [
  (44,atPair 44,[0,3,4,1,2,11,6,7,8,9,10,5]),
  (44,atPair 44,[0,3,4,1,2,11,6,7,10,9,8,5]),
  (44,atPair 44,[0,3,4,1,2,11,7,6,8,9,10,5]),
  (44,atPair 44,[0,3,4,1,2,11,7,6,10,9,8,5]),
  (45,atPair 45,[0,1,2,3,4,11,8,10,7,9,6,5]),
  (45,atPair 45,[0,1,2,3,4,11,10,8,6,9,7,5]),
  (45,atPair 45,[0,1,4,3,2,5,8,10,7,9,6,11]),
  (45,atPair 45,[0,1,4,3,2,5,10,8,6,9,7,11]),
  (45,atPair 45,[0,3,2,1,4,5,8,10,7,9,6,11]),
  (45,atPair 45,[0,3,2,1,4,5,10,8,6,9,7,11]),
  (45,atPair 45,[0,3,4,1,2,11,8,10,6,9,7,5]),
  (45,atPair 45,[0,3,4,1,2,11,8,10,7,9,6,5]),
  (45,atPair 45,[0,3,4,1,2,11,10,8,6,9,7,5]),
  (45,atPair 45,[0,3,4,1,2,11,10,8,7,9,6,5]),
  (47,atPair 47,[0,4,3,2,1,11,6,7,8,9,10,5]),
  (47,atPair 47,[0,4,3,2,1,11,6,7,10,9,8,5]),
  (47,atPair 47,[0,4,3,2,1,11,7,6,8,9,10,5]),
  (47,atPair 47,[0,4,3,2,1,11,7,6,10,9,8,5]),
  (48,atPair 48,[0,2,1,4,3,11,8,10,6,9,7,5]),
  (48,atPair 48,[0,2,1,4,3,11,10,8,7,9,6,5]),
  (48,atPair 48,[0,2,3,4,1,5,8,10,6,9,7,11]),
  (48,atPair 48,[0,2,3,4,1,5,10,8,7,9,6,11]),
  (48,atPair 48,[0,4,1,2,3,5,8,10,6,9,7,11]),
  (48,atPair 48,[0,4,1,2,3,5,10,8,7,9,6,11]),
  (48,atPair 48,[0,4,3,2,1,11,8,10,6,9,7,5]),
  (48,atPair 48,[0,4,3,2,1,11,8,10,7,9,6,5]),
  (48,atPair 48,[0,4,3,2,1,11,10,8,6,9,7,5]),
  (48,atPair 48,[0,4,3,2,1,11,10,8,7,9,6,5]),
  (104,atPair 104,[0,1,2,6,7,8,3,4,5,9,10,11]),
  (105,atPair 105,[0,2,1,7,6,8,4,3,5,9,10,11]),
  (106,atPair 106,[1,0,2,6,8,7,3,5,4,9,10,11]),
  (107,atPair 107,[1,2,0,8,6,7,5,3,4,9,10,11]),
  (108,atPair 108,[2,0,1,7,8,6,4,5,3,9,10,11]),
  (109,atPair 109,[2,1,0,8,7,6,5,4,3,9,10,11])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem covers : selected = family := by rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem census : selected.length = 34 := by rw [covers]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem verifiedFreeKernel : Replayed := by
  unfold Replayed
  rw [covers]
  exact insert C020.checked (
    insert C021.checked (
    insert C022.checked (
    insert C023.checked (
    insert C024.checked (
    insert C025.checked (
    insert C026.checked (
    insert C027.checked (
    insert C028.checked (
    insert C029.checked (
    insert C030.checked (
    insert C031.checked (
    insert C032.checked (
    insert C033.checked (
    insert C034.checked (
    insert C035.checked (
    insert C036.checked (
    insert C037.checked (
    insert C038.checked (
    insert C039.checked (
    insert C040.checked (
    insert C041.checked (
    insert C042.checked (
    insert C043.checked (
    insert C044.checked (
    insert C045.checked (
    insert C046.checked (
    insert C047.checked (
    insert C048.checked (
    insert C049.checked (
    insert C050.checked (
    insert C051.checked (
    insert C052.checked (
    insert C053.checked (empty))))))))))))))))))))))))))))))))))

end Circles.Space.Buckets.Pack


-- TwoCentersKernel.lean
section
/- SPDX-License-Identifier: MIT
   A uniform bound for two centers of valence at least eighteen.
   All numerical evaluation hypotheses are explicit in this module. -/

namespace Circles.TwoCenters.Kernel
open Lean.Grind Space Space.Retained Space.Buckets Classify.Twelve

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

theorem remainder (hr : allReduced = true)
    (hf : Coarse.census 51 = true) (hg : Pack.Replayed) :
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
    cases t : (atIndex n).fixed with
    | true =>
      obtain ⟨hc,ht,_⟩ := Reduced.specialize a t hv.2.2.2.2.2 (Sync.value s)
      exact Nat.le_trans (Coarse.checked hf hm t hc ht hz) (Nat.add_le_add_right (by decide : 51 ≤ 53) _)
    | false =>
      have hu : e.b.1.admissible T.right.param := by rw [hv.2.1]; exact T.right.allowed
      exact Pack.checkedFreeKernel hg hm t hu hz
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
    FinishedOn K 53 [1] [1] :=
  finish (TwoCenters.Kernel.remainder TwoCenters.Kernel.reduced_table Coarse.verifiedKernel Buckets.Pack.verifiedFreeKernel)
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
  ∀ x y : Nat, x ≤ y → y < 17 → x ∈ ([1] : List Nat) → y ∈ ([1] : List Nat) →
    mark i ranked[x]! → mark j ranked[y]! → m ≤ 53

end Circles.Space.Retained.Projected

open Circles.Space.Retained.Projected in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H2_R1_H3_R1.H1 := by
  change realSlice @realCard
  rw [realCard_eq]
  exact fun _ _ _ hsplit hne _ _ hs sep full _ _ hxy hy hxA hyB hi hj =>
    slice_bound hsplit hne hs sep full hxy hy hi hj hxA hyB
      (Circles.FreeFree.complete (K:=ℝ)) (Circles.Space.Retained.ff_in_all) (Circles.Space.Retained.Sync.tail (K:=ℝ))
