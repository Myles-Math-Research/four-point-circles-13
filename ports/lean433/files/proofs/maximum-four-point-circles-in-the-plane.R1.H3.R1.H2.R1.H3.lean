import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H3_R1_H2_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/- SPDX-License-Identifier: MIT -/
/- Ranks [0,2] × [7,13], with the left rank at most the right rank. -/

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
theorem check_p18_2528 : Packing p18_2528 ∧ p18_2528.length = 18 ∧
    checkLeave (leave p18_2528) [] = true := by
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
theorem check_p18_4701 : Packing p18_4701 ∧ p18_4701.length = 18 ∧
    checkLeave (leave p18_4701) [] = true := by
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
theorem check_p18_6056 : Packing p18_6056 ∧ p18_6056.length = 18 ∧
    checkLeave (leave p18_6056) [] = true := by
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
theorem check_p19_488 : Packing p19_488 ∧ p19_488.length = 19 ∧
    checkLeave (leave p19_488) [] = true := by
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

def activeSlice : List Nat := [0, 2, 7, 13]

theorem Model.valid (m : Model) :
    Packing m.table ∧ m.table.length = m.level ∧
    (m.rank ∈ activeSlice → checkLeave (leave m.table) m.extra = true) := by
  cases m
  · exact ⟨check_p18_1673.1,check_p18_1673.2,fun hact => False.elim ((by decide +kernel : Model.c18_1673.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_2498.1,check_p18_2498.2,fun hact => False.elim ((by decide +kernel : Model.c18_2498.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_2527.1,check_p18_2527.2,fun hact => False.elim ((by decide +kernel : Model.c18_2527.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_2528.1,check_p18_2528.2.1,fun _ => check_p18_2528.2.2⟩
  · exact ⟨check_p18_2587.1,check_p18_2587.2,fun hact => False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_2588.1,check_p18_2588.2,fun hact => False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_4701.1,check_p18_4701.2.1,fun _ => check_p18_4701.2.2⟩
  · exact ⟨check_p18_5241.1,check_p18_5241.2,fun hact => False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_5243.1,check_p18_5243.2,fun hact => False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_5253.1,check_p18_5253.2,fun hact => False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_6056.1,check_p18_6056.2.1,fun _ => check_p18_6056.2.2⟩
  · exact ⟨check_p18_8302.1,check_p18_8302.2,fun hact => False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_9099.1,check_p18_9099.2,fun hact => False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_9772.1,check_p18_9772.2,fun hact => False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p19_238.1,check_p19_238.2,fun hact => False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p19_488.1,check_p19_488.2.1,fun _ => check_p19_488.2.2⟩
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
def T : List Row := [(0,1,4),(0,2,5),(0,3,8),(0,7,11),(1,2,3),(1,5,6),(1,8,10),(2,4,7),(2,6,9),(3,4,11),(3,5,10),(3,6,7),(4,5,9),(4,6,8),(5,7,8),(6,10,11),(7,9,10),(8,9,11)]
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def ops : List (Step I) := [.meet 0 1 4 2 5,.line 3 1 2 0,.line 6 1 5 0,.meet 7 2 4 3 6,.meet 8 0 3 4 6,.meet 9 2 6 4 5,.meet 10 1 8 3 5,.meet 11 0 7 3 4]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pack : Classify.Twelve.Packing T := by
  unfold Classify.Twelve.Packing
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem base : Base T 1 4 2 5 := by
  exact ⟨0,by decide +kernel,by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem plan_ok : plan T [1,4,2,5] ops := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def q (x y : K) := run (start 1 4 2) [x,y] ops

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def raw (x y : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (1,0,x)
  | 4 => (0,1,0)
  | 5 => (1,1,1)
  | 6 => (y+1,y,y)
  | 7 => (0,y,-x*y-x+y)
  | 8 => (-x*y-x,-x*y-x+y,-x*y)
  | 9 => (-y-1,-y,-y-1)
  | 10 => (x^2*y+x^2-x*y-x+y,x^2*y+x^2-x*y,x^2*y)
  | _ => (-x*y-x+y,-x+y,-x^2*y-x^2+x*y)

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

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem raw_eq (x y : K) (i : I) : q x y i = raw x y i := by
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [q,ops,run,start,Step.write,Step.supply,Step.out,Step.cost,
      e₁,e₂,e₃,ones,add,scale,raw,cross,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem fit1 (x y : K) : vol (raw x y 5) (raw x y 7) (raw x y 8) = x*y^2+2*x*y-y^2 := by
  simp [vol,raw,show (5:I).val=5 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem fit2 (x y : K) : vol (raw x y 7) (raw x y 9) (raw x y 10) = x^3*y^2+2*x^3*y+x^3-2*x^2*y^2-2*x^2*y+x*y^2+x*y-y^2 := by
  simp [vol,raw,show (7:I).val=7 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl] <;> grind

variable [Lean.Grind.IsCharP K 0]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem eliminate (x y : K) (_hx : x ≠ 0) (_hy : y ≠ 0)
    (h1 : vol (q x y 5) (q x y 7) (q x y 8) = 0)
    (h2 : vol (q x y 7) (q x y 9) (q x y 10) = 0)
    : y^3+5*y^2+7*y+4 = 0 ∧ x-y^2-3*y-2 = 0 := by
  simp only [raw_eq,fit1,fit2] at h1 h2
  have : x*y+2*x-y = 0 := by grind
  grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem table_eq (x y : K) (_hx : x ≠ 0) (_hg0 : y^3+5*y^2+7*y+4 = 0) (_hg1 : x-y^2-3*y-2 = 0)
    (i : I) : ∃ u : K, u ≠ 0 ∧ table y i = scale u (q x y i) := by
  rw [raw_eq]
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨1,by grind,?_⟩
  all_goals simp [raw,table,scale,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem covered : Claim (K:=K) T table (fun t => t^3+5*t^2+7*t+4 = 0) := by
  intro p hh
  obtain ⟨us,M,hl,hu,hm,he,hZ⟩ := from_packing3 hh base plan_ok
  change us.length = 2 at hl
  obtain ⟨x,y,rfl⟩ := pair hl
  have e1 := hh 5 7 8 (by decide +kernel) 8
  have e2 := hh 7 9 10 (by decide +kernel) 10
  simp only [det_vol] at e1 e2
  obtain ⟨hg0,hg1⟩ := eliminate x y (hu x (by simp)) (hu y (by simp))
    ((hZ 5 7 8).mpr (e1.mpr (by simp)))
    ((hZ 7 9 10).mpr (e2.mpr (by simp)))
  refine ⟨y,M,hg0,hm,?_⟩
  intro i
  exact rescale (table_eq x y (hu x (by simp)) hg0 hg1 i) (he i)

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
def T : List Row := [(0,1,2),(0,3,5),(0,4,6),(0,8,10),(1,3,10),(1,4,11),(1,5,7),(1,6,9),(2,3,11),(2,4,10),(2,5,9),(2,6,7),(3,4,7),(3,6,8),(4,5,8),(5,6,11),(7,8,9),(9,10,11)]
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def ops : List (Step I) := [.meet 0 1 2 3 5,.line 7 1 5 0,.line 4 7 3 0,.meet 6 0 4 7 2,.meet 8 3 6 4 5,.meet 9 1 6 2 5,.meet 10 0 8 1 3,.meet 11 1 4 2 3]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pack : Classify.Twelve.Packing T := by
  unfold Classify.Twelve.Packing
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem base : Base T 1 2 3 5 := by
  exact ⟨0,by decide +kernel,by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem plan_ok : plan T [1,2,3,5] ops := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def q (x y : K) := run (start 1 2 3) [x,y] ops

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def raw (x y : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,0,1)
  | 4 => (x+1,x,x+y)
  | 5 => (1,1,1)
  | 6 => (x^2+x*y+x+y,x^2+x*y+y,x^2+x*y)
  | 7 => (x+1,x,x)
  | 8 => (x^2+x*y+x+y,x^2+x*y+y,x^2+2*x*y+y)
  | 9 => (x^2+x*y,x^2+x*y+y,x^2+x*y)
  | 10 => (x,0,x^2+2*x*y+y)
  | _ => (0,x,x+y)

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

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem raw_eq (x y : K) (i : I) : q x y i = raw x y i := by
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [q,ops,run,start,Step.write,Step.supply,Step.out,Step.cost,
      e₁,e₂,e₃,ones,add,scale,raw,cross,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem fit1 (x y : K) : vol (raw x y 2) (raw x y 4) (raw x y 10) = -x^3-2*x^2*y-2*x*y-y := by
  simp [vol,raw,show (4:I).val=4 from rfl,show (10:I).val=10 from rfl] <;> grind

variable [Lean.Grind.IsCharP K 0]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem eliminate (x y : K) (_hx : x ≠ 0) (_hy : y ≠ 0)
    (h1 : vol (q x y 2) (q x y 4) (q x y 10) = 0)
    : x^3+2*x^2*y+2*x*y+y = 0 := by
  simp only [raw_eq,fit1] at h1
  grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem table_eq (x y : K) (_hx : x ≠ 0) (_hg0 : x^3+2*x^2*y+2*x*y+y = 0)
    (i : I) : ∃ u : K, u ≠ 0 ∧ table x i = scale u (q x y i) := by
  rw [raw_eq]
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by grind,?_⟩
    simp [raw,table,scale] <;> grind
  · refine ⟨1,by grind,?_⟩
    simp [raw,table,scale] <;> grind
  · refine ⟨1,by grind,?_⟩
    simp [raw,table,scale] <;> grind
  · refine ⟨1,by grind,?_⟩
    simp [raw,table,scale,show (3:I).val=3 from rfl] <;> grind
  · refine ⟨2*x^2+2*x+1,by grind,?_⟩
    simp [raw,table,scale,show (4:I).val=4 from rfl] <;> grind
  · refine ⟨1,by grind,?_⟩
    simp [raw,table,scale,show (5:I).val=5 from rfl] <;> grind
  · refine ⟨2*x^2+2*x+1,by grind,?_⟩
    simp [raw,table,scale,show (6:I).val=6 from rfl] <;> grind
  · refine ⟨1,by grind,?_⟩
    simp [raw,table,scale,show (7:I).val=7 from rfl] <;> grind
  · refine ⟨2*x^2+2*x+1,by grind,?_⟩
    simp [raw,table,scale,show (8:I).val=8 from rfl] <;> grind
  · refine ⟨2*x^2+2*x+1,by grind,?_⟩
    simp [raw,table,scale,show (9:I).val=9 from rfl] <;> grind
  · refine ⟨2*x^2+2*x+1,by grind,?_⟩
    simp [raw,table,scale,show (10:I).val=10 from rfl] <;> grind
  · refine ⟨2*x^2+2*x+1,by grind,?_⟩
    simp [raw,table,scale,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem covered : Claim (K:=K) T table (fun _ => True) := by
  intro p hh
  obtain ⟨us,M,hl,hu,hm,he,hZ⟩ := from_packing3 hh base plan_ok
  change us.length = 2 at hl
  obtain ⟨x,y,rfl⟩ := pair hl
  have e1 := hh 2 4 10 (by decide +kernel) 10
  simp only [det_vol] at e1
  have hg0 := eliminate x y (hu x (by simp)) (hu y (by simp))
    ((hZ 2 4 10).mpr (e1.mpr (by simp)))
  refine ⟨x,M,trivial,hm,?_⟩
  intro i
  exact rescale (table_eq x y (hu x (by simp)) hg0 i) (he i)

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
def T : List Row := [(0,1,4),(0,2,5),(0,3,6),(0,8,11),(1,2,6),(1,3,5),(1,7,9),(2,3,4),(2,7,8),(2,10,11),(3,7,11),(3,8,9),(4,5,7),(4,6,9),(4,8,10),(5,6,8),(5,9,10),(6,7,10)]
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def ops : List (Step I) := [.meet 0 1 4 2 5,.meet 3 5 1 4 2,.meet 6 0 3 1 2,.line 7 4 5 0,.meet 8 2 7 5 6,.meet 9 1 7 3 8,.meet 10 4 8 5 9,.meet 11 0 8 2 10]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pack : Classify.Twelve.Packing T := by
  unfold Classify.Twelve.Packing
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem base : Base T 1 4 2 5 := by
  exact ⟨0,by decide +kernel,by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem plan_ok : plan T [1,4,2,5] ops := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def q (x : K) := run (start 1 4 2) [x] ops

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def raw (x : K) (i : I) : V K :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (1,0,0)
  | 2 => (0,0,1)
  | 3 => (0,-1,-1)
  | 4 => (0,1,0)
  | 5 => (1,1,1)
  | 6 => (1,0,-1)
  | 7 => (x,x+1,x)
  | 8 => (-x,-x-1,-x-2)
  | 9 => (-x,x+1,x)
  | 10 => (2*x^2,2*x^2+4*x+2,2*x^2+4*x)
  | _ => (-2*x^2,-2*x^2-4*x-2,-4*x^2-10*x-4)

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
private theorem fit1 (x : K) : vol (raw x 3) (raw x 7) (raw x 11) = -2*x^3-8*x^2-2*x := by
  simp [vol,raw,show (3:I).val=3 from rfl,show (7:I).val=7 from rfl,show (11:I).val=11 from rfl] <;> grind

variable [Lean.Grind.IsCharP K 0]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem eliminate (x : K) (_hx : x ≠ 0)
    (h1 : vol (q x 3) (q x 7) (q x 11) = 0)
    : x^2+4*x+1 = 0 := by
  simp only [raw_eq,fit1] at h1
  grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem table_eq (x : K) (_hx : x ≠ 0) (_hg0 : x^2+4*x+1 = 0)
    (i : I) : ∃ u : K, u ≠ 0 ∧ table x i = scale u (q x i) := by
  rw [raw_eq]
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨1,by grind,?_⟩
  all_goals simp [raw,table,scale,show (3:I).val=3 from rfl,show (4:I).val=4 from rfl,show (5:I).val=5 from rfl,show (6:I).val=6 from rfl,show (7:I).val=7 from rfl,show (8:I).val=8 from rfl,show (9:I).val=9 from rfl,show (10:I).val=10 from rfl,show (11:I).val=11 from rfl] <;> grind

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem covered : Claim (K:=K) T table (fun t => t^2+4*t+1 = 0) := by
  intro p hh
  obtain ⟨us,M,hl,hu,hm,he,hZ⟩ := from_packing3 hh base plan_ok
  change us.length = 1 at hl
  obtain ⟨x,rfl⟩ := single hl
  have e1 := hh 3 7 11 (by decide +kernel) 11
  simp only [det_vol] at e1
  have hg0 := eliminate x (hu x (by simp))
    ((hZ 3 7 11).mpr (e1.mpr (by simp)))
  refine ⟨x,M,hg0,hm,?_⟩
  intro i
  exact rescale (table_eq x (hu x (by simp)) hg0 i) (he i)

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
def T : List Row := [(0,1,2),(0,3,6),(0,4,7),(0,5,8),(0,10,11),(1,3,7),(1,4,8),(1,5,11),(1,6,10),(2,3,11),(2,4,6),(2,5,7),(2,8,10),(3,4,5),(3,8,9),(4,9,11),(5,6,9),(6,7,8),(7,9,10)]
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def ops : List (Step I) := [.meet 0 1 2 3 6,.line 4 6 2 0,.meet 7 0 4 1 3,.meet 5 7 2 3 4,.meet 8 0 5 1 4,.meet 9 3 8 5 6,.meet 10 1 6 2 8,.meet 11 0 10 1 5]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pack : Classify.Twelve.Packing T := by
  unfold Classify.Twelve.Packing
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem base : Base T 1 2 3 6 := by
  exact ⟨0,by decide +kernel,by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem plan_ok : plan T [1,2,3,6] ops := by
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
  | 4 => (1,x+1,1)
  | 5 => (x,x^2+x,-1)
  | 6 => (1,1,1)
  | 7 => (-x,0,1)
  | 8 => (-x^2-x-1,-x-1,-1)
  | 9 => (x^4+x^3+x^2,x^3+x^2,x^4+2*x^3+2*x^2)
  | 10 => (-x^2-x-1,-1,-1)
  | _ => (0,-x^2-x,1)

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
  · exact C18_2528.covered
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) ha)
  · exact C18_4701.covered
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) ha)
  · exact C18_6056.covered
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) ha)
  · exact C19_488.covered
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
  private theorem test_c18_2528 : ∀ r, Model.c18_2528.test r := by decide +kernel
  private theorem test_c18_4701 : ∀ r, Model.c18_4701.test r := by decide +kernel
  private theorem test_c18_6056 : ∀ r, Model.c18_6056.test r := by decide +kernel
  private theorem test_c19_488 : ∀ r, Model.c19_488.test r := by decide +kernel
end

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Model.tested (m : Model) (hact : m.rank ∈ activeSlice) : ∀ r, m.test r := by
  cases m
  · exact False.elim ((by decide +kernel : Model.c18_1673.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2498.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2527.rank ∉ activeSlice) hact)
  · exact test_c18_2528
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)
  · exact test_c18_4701
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact test_c18_6056
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)
  · exact test_c19_488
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
  private theorem enum_c18_2528 : ∀ r, Model.c18_2528.enum r := by decide +kernel
  private theorem enum_c18_4701 : ∀ r, Model.c18_4701.enum r := by decide +kernel
  private theorem enum_c18_6056 : ∀ r, Model.c18_6056.enum r := by decide +kernel
  private theorem enum_c19_488 : ∀ r, Model.c19_488.enum r := by decide +kernel
end

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Model.enumerated (m : Model) (hact : m.rank ∈ activeSlice) : ∀ r, m.enum r := by
  cases m
  · exact False.elim ((by decide +kernel : Model.c18_1673.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2498.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2527.rank ∉ activeSlice) hact)
  · exact enum_c18_2528
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)
  · exact enum_c18_4701
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact enum_c18_6056
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)
  · exact enum_c19_488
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

-- From compatFormulas.lean
section
/- SPDX-License-Identifier: MIT
   Generated by compat_inverse.py. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Audit.Rows
variable {K : Type} [Lean.Grind.Field K]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def Model.formula (m : Model) (r : V) : Formula K :=
  match m, r.val with
  | .c18_4701, 0 => ⟨-1,0,0,0,0,2,-1⟩
  | .c18_4701, 1 => ⟨0,1,0,0,0,1,-1⟩
  | .c18_4701, 8 => ⟨-1,1,0,0,0,2,-1⟩
  | .c18_9772, 0 => ⟨1,0,0,0,0,0,-1⟩
  | .c18_9772, 9 => ⟨1,1,0,0,0,0,-2⟩
  | .c19_488, 0 => ⟨-1,2,0,0,0,1,-1⟩
  | .c19_488, 1 => ⟨0,1,0,0,0,1,-1⟩
  | .c19_488, 9 => ⟨-1,2,0,0,0,1,-1⟩
  | .c19_491, 0 => ⟨2,0,0,0,0,-1,-1⟩
  | .c19_491, 9 => ⟨-1,-1,0,0,0,1,-1⟩
  | _, _ => ⟨0,0,0,0,0,0,0⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def Model.resolves (K : Type) [Lean.Grind.Field K] (m : Model) (r : V) :=
  (m.formula r : Formula K).good ∧ ∀ t : K, m.condition t →
  (m.formula r).ident (m.num r t 3) (m.den r t 3) t
end Circles.Space.Retained
end

-- From FreeInverses.lean
section
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Audit.Rows
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c18_4701_0 : Model.resolves K .c18_4701 0 := by
  constructor
  · change (⟨-1,0,0,0,0,2,-1⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨-1,0,0,0,0,2,-1⟩ : Formula K).ident (d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 7) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 3)) (d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 3) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 7)) t
    clear _ht
    simp [Formula.ident,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c18_4701_1 : Model.resolves K .c18_4701 1 := by
  constructor
  · change (⟨0,1,0,0,0,1,-1⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨0,1,0,0,0,1,-1⟩ : Formula K).ident (d3 (C18_4701.table t 1) (C18_4701.table t 6) (C18_4701.table t 8) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 0)) (d3 (C18_4701.table t 1) (C18_4701.table t 6) (C18_4701.table t 0) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 8)) t
    clear _ht
    simp [Formula.ident,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (6:V).val=6 from rfl,show (8:V).val=8 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c18_4701_8 : Model.resolves K .c18_4701 8 := by
  constructor
  · change (⟨-1,1,0,0,0,2,-1⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨-1,1,0,0,0,2,-1⟩ : Formula K).ident (d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 1) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 11)) (d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 11) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 1)) t
    clear _ht
    simp [Formula.ident,d3,d2,C18_4701.table,show (4:V).val=4 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c18_9772_0 : Model.resolves K .c18_9772 0 := by
  constructor
  · change (⟨1,0,0,0,0,0,-1⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨1,0,0,0,0,0,-1⟩ : Formula K).ident (d3 (C18_9772.table t 0) (C18_9772.table t 6) (C18_9772.table t 9) * d3 (C18_9772.table t 0) (C18_9772.table t 2) (C18_9772.table t 1)) (d3 (C18_9772.table t 0) (C18_9772.table t 6) (C18_9772.table t 1) * d3 (C18_9772.table t 0) (C18_9772.table t 2) (C18_9772.table t 9)) t
    clear _ht
    simp [Formula.ident,d3,d2,C18_9772.table,show (6:V).val=6 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c18_9772_9 : Model.resolves K .c18_9772 9 := by
  constructor
  · change (⟨1,1,0,0,0,0,-2⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨1,1,0,0,0,0,-2⟩ : Formula K).ident (d3 (C18_9772.table t 9) (C18_9772.table t 4) (C18_9772.table t 0) * d3 (C18_9772.table t 9) (C18_9772.table t 10) (C18_9772.table t 1)) (d3 (C18_9772.table t 9) (C18_9772.table t 4) (C18_9772.table t 1) * d3 (C18_9772.table t 9) (C18_9772.table t 10) (C18_9772.table t 0)) t
    clear _ht
    simp [Formula.ident,d3,d2,C18_9772.table,show (4:V).val=4 from rfl,show (9:V).val=9 from rfl,show (10:V).val=10 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c19_488_0 : Model.resolves K .c19_488 0 := by
  constructor
  · change (⟨-1,2,0,0,0,1,-1⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨-1,2,0,0,0,1,-1⟩ : Formula K).ident (d3 (C19_488.table t 0) (C19_488.table t 5) (C19_488.table t 9) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 0) (C19_488.table t 5) (C19_488.table t 3) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 9)) t
    clear _ht
    simp [Formula.ident,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c19_488_1 : Model.resolves K .c19_488 1 := by
  constructor
  · change (⟨0,1,0,0,0,1,-1⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨0,1,0,0,0,1,-1⟩ : Formula K).ident (d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 9) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 3)) (d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 3) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 9)) t
    clear _ht
    simp [Formula.ident,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (5:V).val=5 from rfl,show (6:V).val=6 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c19_488_9 : Model.resolves K .c19_488 9 := by
  constructor
  · change (⟨-1,2,0,0,0,1,-1⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨-1,2,0,0,0,1,-1⟩ : Formula K).ident (d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 0) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 3) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 0)) t
    clear _ht
    simp [Formula.ident,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c19_491_0 : Model.resolves K .c19_491 0 := by
  constructor
  · change (⟨2,0,0,0,0,-1,-1⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨2,0,0,0,0,-1,-1⟩ : Formula K).ident (d3 (C19_491.table t 0) (C19_491.table t 5) (C19_491.table t 9) * d3 (C19_491.table t 0) (C19_491.table t 3) (C19_491.table t 1)) (d3 (C19_491.table t 0) (C19_491.table t 5) (C19_491.table t 1) * d3 (C19_491.table t 0) (C19_491.table t 3) (C19_491.table t 9)) t
    clear _ht
    simp [Formula.ident,d3,d2,C19_491.table,show (3:V).val=3 from rfl,show (5:V).val=5 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem row_c19_491_9 : Model.resolves K .c19_491 9 := by
  constructor
  · change (⟨-1,-1,0,0,0,1,-1⟩ : Formula K).good
    unfold Formula.good
    grind
  · intro t _ht
    change (⟨-1,-1,0,0,0,1,-1⟩ : Formula K).ident (d3 (C19_491.table t 9) (C19_491.table t 4) (C19_491.table t 0) * d3 (C19_491.table t 9) (C19_491.table t 3) (C19_491.table t 1)) (d3 (C19_491.table t 9) (C19_491.table t 4) (C19_491.table t 1) * d3 (C19_491.table t 9) (C19_491.table t 3) (C19_491.table t 0)) t
    clear _ht
    simp [Formula.ident,d3,d2,C19_491.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem Model.resolved_free (m : Model) (r : V) (hf : m.free = true)
    (hr : r ∈ m.roots) : Model.resolves K m r := by
  cases m <;> simp [Model.free] at hf
  · simp [Model.roots] at hr
    rcases hr with rfl|rfl|rfl
    · exact row_c18_4701_0
    · exact row_c18_4701_1
    · exact row_c18_4701_8
  · simp [Model.roots] at hr
    rcases hr with rfl|rfl
    · exact row_c18_9772_0
    · exact row_c18_9772_9
  · simp [Model.roots] at hr
    rcases hr with rfl|rfl|rfl
    · exact row_c19_488_0
    · exact row_c19_488_1
    · exact row_c19_488_9
  · simp [Model.roots] at hr
    rcases hr with rfl|rfl
    · exact row_c19_491_0
    · exact row_c19_491_9
end Circles.Space.Retained
end

-- From RecoverFree.lean
section
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Ratios Directions
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {m : Model} {t : K}
/- Conditions on the second pencil, written as equalities and
    nonvanishing conditions after recovering the first parameter. -/
def Model.testPair (m : Model) (r : V) (B : m.Dir r → m.Dir r → K) : Prop :=
  let x := m.query r B
  let s := (m.formula r).get x
  (m.formula r).bottom x ≠ 0 ∧ m.admissible s ∧
    ∀ i : m.Dir r, 3 ≤ i.val →
      (m.pair r B i).2 ≠ 0 ∧ m.den r s i.val ≠ 0 ∧
      m.num r s i.val * (m.pair r B i).2 =
        m.den r s i.val * (m.pair r B i).1
theorem Model.recover (h : m.admissible t) (r : V) (hf : m.free = true) (hr : r ∈ m.roots) :
    (m.formula r).bottom (m.ratio r t 3) ≠ 0 ∧
    (m.formula r).get (m.ratio r t 3) = t := by
  obtain ⟨good, f⟩ := m.resolved_free (K:=K) r hf hr
  apply Formula.extract good (f t h.1)
  obtain ⟨a,b⟩ := Model.frame_ne h.2 r
  unfold Model.den Model.br
  grind

/- For any two actual pencils, the parameter of the first projection is
    determined by one ratio of the second. The remaining ratios satisfy all
    cross-multiplied tests including the pivot ratio itself. -/
theorem Model.forced (h : m.admissible t) {r : V} {B : m.Dir r → m.Dir r → K}
    (hp : Projective (m.rays r t) B) (hf : m.free = true) (hr : r ∈ m.roots) :
    (m.formula r).get (m.query r B) = t ∧ m.testPair r B := by
  have e : m.ratio r t 3 = m.query r B :=
    (Model.same_pair h hp (m.idx r 3) (Nat.le_refl 3)).2.2
  have h₀ := Model.recover h r hf hr
  rw [e] at h₀
  refine ⟨h₀.2,?_⟩
  unfold Model.testPair
  dsimp only
  rw [h₀.2]
  refine ⟨h₀.1,h,?_⟩
  intro i hi
  obtain ⟨a,b,c⟩ := Model.same_pair h hp i hi
  refine ⟨b,a,?_⟩
  have left : m.ratio r t i.val * m.den r t i.val = m.num r t i.val :=
    Lean.Grind.Field.div_mul_cancel a
  have right : m.ratio r t i.val * (m.pair r B i).2 = (m.pair r B i).1 := by
    rw [c]; exact Lean.Grind.Field.div_mul_cancel b
  rw [← left, ← right]
  grind

end Circles.Space.Retained

namespace Circles.Reduction
open Lean.Grind Space Space.Retained
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {P : Idx → Vec K} {i j : Idx}
  {T : Twins P i j} {H : T.Pairing}

theorem Compatible.left (hc : Compatible H) (hf : T.left.m.free = true) :
    (T.left.m.formula T.left.root).get (T.left.m.query T.left.root H.rightTable) =
       T.left.param ∧ T.left.m.testPair T.left.root H.rightTable :=
  Model.forced T.left.allowed hc.projective hf T.left.mem
end Circles.Reduction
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

theorem SortedBound.of_slice (hm : m.rank ∈ ([0, 2] : List Nat)) (hn : n.rank ∈ ([7, 13] : List Nat)) (ho : m.rank ≤ n.rank)
    (hb : SliceBranch table K ([0, 2] : List Nat) ([7, 13] : List Nat)) (inc : ∀ z ∈ table, z ∈ allMatches)
    (ht : FinishedOn K 53 ([0, 2] : List Nat) ([7, 13] : List Nat)) : SortedBound K m n := by
  have ha : ∀ i ∈ ([0, 2] : List Nat), i ∈ activeSlice := by
    intro i hi
    simp [activeSlice] at hi ⊢ <;> omega
  have hb' : ∀ i ∈ ([7, 13] : List Nat), i ∈ activeSlice := by
    intro i hi
    simp [activeSlice] at hi ⊢ <;> omega
  refine ⟨ha _ hm,hb' _ hn,?_⟩
  intro Q u v q T H hc hs hr
  have e : T.left.m.rank = m.rank ∧ T.right.m.rank = n.rank := by
    have := Twins.orderedRank hs
    rcases hr with h|h
    · exact h
    · omega
  have l : T.left.m.rank ∈ ([0, 2] : List Nat) := e.1.symm ▸ hm
  have r : T.right.m.rank ∈ ([7, 13] : List Nat) := e.2.symm ▸ hn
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
    (hxA : x ∈ ([0, 2] : List Nat)) (hyB : y ∈ ([7, 13] : List Nat))
    (branch : SliceBranch tbl K ([0, 2] : List Nat) ([7, 13] : List Nat))
    (inc : ∀ z ∈ tbl, z ∈ allMatches) (tail : FinishedOn K 53 ([0, 2] : List Nat) ([7, 13] : List Nat)) :
    m ≤ 53 := by
  apply ranked_bound hsplit hne hs sep full hxy hy hi hj
  intro a b ha hb
  exact SortedBound.of_slice (ha.symm ▸ hxA) (hb.symm ▸ hyB)
    (by rw [ha,hb]; exact hxy) branch inc tail

end Circles.Space.Retained.Projected
end
end

-- globalSymmetric.lean
section
/- SPDX-License-Identifier: MIT
Optional compression of the mixed direction tests by symmetric functions.
This module is separate from the coverage theorem in globalFD.lean.
-/
namespace Circles.Symmetric
open Lean.Grind Ratios
variable {K I J : Type} [Lean.Grind.Field K]

/- Coefficient of X^j in the product of y + x X over the pairs (x,y). -/
def coeff : List (K × K) → Nat → K
  | [], j => if j=0 then 1 else 0
  | p::l, 0 => p.2 * coeff l 0
  | p::l, j+1 => p.2 * coeff l (j+1) + p.1 * coeff l j

theorem invariant {l r : List (K × K)} (p : l.Perm r) : coeff l = coeff r := by
  induction p with
  | nil => rfl
  | cons a _ ih => funext j; cases j <;> simp only [coeff,ih]
  | swap a b l =>
    funext j
    match j with
    | 0 | 1 | j+2 => simp only [coeff] <;> grind
  | trans _ _ ih ih' => exact ih.trans ih'

def proportional (p q : K × K) := ∃ k : K, k ≠ 0 ∧ p.1 = k*q.1 ∧ p.2 = k*q.2

theorem common_scale (L R : I → K × K) (l : List I)
    (h : ∀ i, proportional (L i) (R i)) :
    ∃ t : K, t ≠ 0 ∧ ∀ j, coeff (l.map L) j = t * coeff (l.map R) j := by
  induction l with
  | nil => exact ⟨1,by grind,fun _ => by grind⟩
  | cons i l ih =>
    obtain ⟨s,hs,hx,hy⟩ := h i
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨s*t,by grind,?_⟩
    intro j
    cases j <;> simp only [List.map,coeff,hx,hy,he] <;> grind

/- Lower-degree terms are homogenized with index zero. -/
abbrev Term := Int × Nat × Nat × Nat

def form (e : Nat → K) : List Term → K
  | [] => 0
  | (z,a,b,c)::w => @Int.cast K Lean.Grind.Ring.intCast z * e a * e b * e c + form e w

theorem homogeneous {u v : Nat → K} {k : K} (h : ∀ j, u j = k*v j) (w : List Term) :
    form u w = k^3 * form v w := by
  induction w with
  | nil => simp only [form]; grind
  | cons a w ih =>
    obtain ⟨z,i,j,l⟩ := a
    simp only [form,h,ih]
    grind

def coords (M : I → I → K) (a b c i : I) :=
  (xCoord M a b c i,yCoord M a b c i)

def test (M : I → I → K) (a b c : I) (l : List I) (w : List Term) : K :=
  form (coeff (l.map (coords M a b c))) w

theorem transfer (L : I → I → K) (R : J → J → K) (f : I → J)
    (hp : Projective L (fun i j => R (f i) (f j))) {a b c : I}
    {l : List I} {r : List J} (p : (l.map f).Perm r) (w : List Term)
    (h : test L a b c l w = 0) :
    test R (f a) (f b) (f c) r w = 0 := by
  let F := coords R (f a) (f b) (f c)
  obtain ⟨k,hk,hc⟩ := common_scale (coords L a b c) (F ∘ f) l (fun i => hp.sameXY a b c i)
  have he := invariant (p.map F)
  rw [List.map_map] at he
  rw [he] at hc
  unfold test at h
  rw [homogeneous hc w] at h
  change form (coeff (r.map F)) w = 0
  grind

end Circles.Symmetric
end

-- compatRing.lean
section
/- SPDX-License-Identifier: MIT
   Arithmetic on polynomials of degree at most four.
   Multiplication uses the relation T^5 = c(T). -/
namespace Circles.P5
open Lean.Grind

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
  (@Int.cast K Lean.Grind.Ring.intCast p.1 : K) + t * ((@Int.cast K Lean.Grind.Ring.intCast p.2.1 : K) + t * ((@Int.cast K Lean.Grind.Ring.intCast p.2.2.1 : K) +
    t * ((@Int.cast K Lean.Grind.Ring.intCast p.2.2.2.1 : K) + t * (@Int.cast K Lean.Grind.Ring.intCast p.2.2.2.2 : K))))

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
theorem eval_scale (t : K) (a : Int) (p : Z) : eval t (scale a p) = (@Int.cast K Lean.Grind.Ring.intCast a : K)*eval t p := by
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

-- globalRules.lean
section
/- SPDX-License-Identifier: MIT
Generated by global_rules.py. For each free mark, every later
cross ratio is a rational function of the fourth coordinate.
-/

namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve Audit.Rows
variable {K : Type} [Lean.Grind.Field K]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
abbrev Rule := Nat × P5.Z × P5.Z
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
abbrev Mark := Model × V

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def hor (p : P5.Z) (x y : K) :=
  (@Int.cast K Lean.Grind.Ring.intCast p.1 : K)*y^4 + (@Int.cast K Lean.Grind.Ring.intCast p.2.1 : K)*x*y^3 +
  (@Int.cast K Lean.Grind.Ring.intCast p.2.2.1 : K)*x^2*y^2 + (@Int.cast K Lean.Grind.Ring.intCast p.2.2.2.1 : K)*x^3*y +
  (@Int.cast K Lean.Grind.Ring.intCast p.2.2.2.2 : K)*x^4

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def Fit (z : Rule) (n d u v : K) :=
  hor z.2.1 n d * v = hor z.2.2 n d * u

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def Identity (K : Type) [Lean.Grind.Field K] (A : Mark) (z : Rule) : Prop :=
  3 ≤ z.1 ∧ z.1 < (A.1.blocks A.2).length ∧
  ∀ s : K, Fit z (A.1.num A.2 s 3) (A.1.den A.2 s 3)
      (A.1.num A.2 s z.1) (A.1.den A.2 s z.1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def profiles : List (Mark × List Rule) := [
  ((.c18_4701,0), [(4,(0,4,-6,4,-1),(1,0,0,0,0)),(5,(0,3,-3,1,0),(1,0,0,0,0)),(6,(2,-2,1,0,0),(1,0,0,0,0))]),
  ((.c18_4701,1), [(4,(0,0,0,1,0),(1,-1,1,0,0)),(5,(0,0,1,0,0),(1,-1,1,0,0))]),
  ((.c18_4701,8), [(4,(0,4,-6,4,-1),(1,0,0,0,0)),(5,(0,3,-3,1,0),(1,0,0,0,0)),(6,(2,-2,1,0,0),(1,0,0,0,0))]),
  ((.c18_9772,0), [(4,(0,2,-1,0,0),(1,0,0,0,0)),(5,(2,-1,0,0,0),(1,0,0,0,0))]),
  ((.c18_9772,9), [(4,(-1,2,3,0,0),(0,4,0,0,0)),(5,(0,0,4,0,0),(1,2,1,0,0)),(6,(0,-1,3,0,0),(1,1,0,0,0)),(7,(-1,3,0,0,0),(1,1,0,0,0))]),
  ((.c19_488,0), [(4,(1,-2,2,0,0),(0,1,0,0,0)),(5,(1,-3,3,0,0),(0,0,1,0,0))]),
  ((.c19_488,1), [(4,(0,2,-2,1,0),(1,-1,1,0,0)),(5,(0,1,0,0,0),(1,-1,1,0,0))]),
  ((.c19_488,9), [(4,(-1,2,-2,0,0),(-1,1,0,0,0)),(5,(0,1,-2,2,0),(1,-3,3,0,0)),(6,(0,-1,0,0,0),(-1,1,0,0,0))]),
  ((.c19_491,0), [(4,(-1,0,0,0,0),(1,0,0,0,0)),(5,(0,-1,0,0,0),(1,0,0,0,0))]),
  ((.c19_491,9), [(4,(0,0,4,0,0),(1,2,1,0,0)),(5,(-1,3,0,0,0),(1,1,0,0,0)),(6,(0,-1,3,0,0),(1,1,0,0,0))])]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_0_4 : Identity K (.c18_4701,0) (4,(0,4,-6,4,-1),(1,0,0,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (4,(0,4,-6,4,-1),(1,0,0,0,0)) (d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 7) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 3)) (d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 3) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 7))
    (d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 7) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 3)) (d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 3) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 7))
  simp [Fit,hor,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_0_5 : Identity K (.c18_4701,0) (5,(0,3,-3,1,0),(1,0,0,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (5,(0,3,-3,1,0),(1,0,0,0,0)) (d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 7) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 3)) (d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 3) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 7))
    (d3 (C18_4701.table t 0) (C18_4701.table t 11) (C18_4701.table t 7) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 3)) (d3 (C18_4701.table t 0) (C18_4701.table t 11) (C18_4701.table t 3) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 7))
  simp [Fit,hor,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_0_6 : Identity K (.c18_4701,0) (6,(2,-2,1,0,0),(1,0,0,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (6,(2,-2,1,0,0),(1,0,0,0,0)) (d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 7) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 3)) (d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 3) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 7))
    (d3 (C18_4701.table t 0) (C18_4701.table t 1) (C18_4701.table t 7) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 3)) (d3 (C18_4701.table t 0) (C18_4701.table t 1) (C18_4701.table t 3) * d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 7))
  simp [Fit,hor,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_1_4 : Identity K (.c18_4701,1) (4,(0,0,0,1,0),(1,-1,1,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (4,(0,0,0,1,0),(1,-1,1,0,0)) (d3 (C18_4701.table t 1) (C18_4701.table t 6) (C18_4701.table t 8) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 0)) (d3 (C18_4701.table t 1) (C18_4701.table t 6) (C18_4701.table t 0) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 8))
    (d3 (C18_4701.table t 1) (C18_4701.table t 4) (C18_4701.table t 8) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 0)) (d3 (C18_4701.table t 1) (C18_4701.table t 4) (C18_4701.table t 0) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 8))
  simp [Fit,hor,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (6:V).val=6 from rfl,show (8:V).val=8 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_1_5 : Identity K (.c18_4701,1) (5,(0,0,1,0,0),(1,-1,1,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (5,(0,0,1,0,0),(1,-1,1,0,0)) (d3 (C18_4701.table t 1) (C18_4701.table t 6) (C18_4701.table t 8) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 0)) (d3 (C18_4701.table t 1) (C18_4701.table t 6) (C18_4701.table t 0) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 8))
    (d3 (C18_4701.table t 1) (C18_4701.table t 5) (C18_4701.table t 8) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 0)) (d3 (C18_4701.table t 1) (C18_4701.table t 5) (C18_4701.table t 0) * d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 8))
  simp [Fit,hor,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (5:V).val=5 from rfl,show (6:V).val=6 from rfl,show (8:V).val=8 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_2_4 : Identity K (.c18_4701,8) (4,(0,4,-6,4,-1),(1,0,0,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (4,(0,4,-6,4,-1),(1,0,0,0,0)) (d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 1) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 11)) (d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 11) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 1))
    (d3 (C18_4701.table t 8) (C18_4701.table t 2) (C18_4701.table t 1) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 11)) (d3 (C18_4701.table t 8) (C18_4701.table t 2) (C18_4701.table t 11) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 1))
  simp [Fit,hor,d3,d2,C18_4701.table,show (2:V).val=2 from rfl,show (4:V).val=4 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_2_5 : Identity K (.c18_4701,8) (5,(0,3,-3,1,0),(1,0,0,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (5,(0,3,-3,1,0),(1,0,0,0,0)) (d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 1) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 11)) (d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 11) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 1))
    (d3 (C18_4701.table t 8) (C18_4701.table t 3) (C18_4701.table t 1) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 11)) (d3 (C18_4701.table t 8) (C18_4701.table t 3) (C18_4701.table t 11) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 1))
  simp [Fit,hor,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_2_6 : Identity K (.c18_4701,8) (6,(2,-2,1,0,0),(1,0,0,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (6,(2,-2,1,0,0),(1,0,0,0,0)) (d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 1) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 11)) (d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 11) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 1))
    (d3 (C18_4701.table t 8) (C18_4701.table t 7) (C18_4701.table t 1) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 11)) (d3 (C18_4701.table t 8) (C18_4701.table t 7) (C18_4701.table t 11) * d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 1))
  simp [Fit,hor,d3,d2,C18_4701.table,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_5_4 : Identity K (.c19_488,0) (4,(1,-2,2,0,0),(0,1,0,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (4,(1,-2,2,0,0),(0,1,0,0,0)) (d3 (C19_488.table t 0) (C19_488.table t 5) (C19_488.table t 9) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 0) (C19_488.table t 5) (C19_488.table t 3) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 9))
    (d3 (C19_488.table t 0) (C19_488.table t 1) (C19_488.table t 9) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 0) (C19_488.table t 1) (C19_488.table t 3) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 9))
  simp [Fit,hor,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_5_5 : Identity K (.c19_488,0) (5,(1,-3,3,0,0),(0,0,1,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (5,(1,-3,3,0,0),(0,0,1,0,0)) (d3 (C19_488.table t 0) (C19_488.table t 5) (C19_488.table t 9) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 0) (C19_488.table t 5) (C19_488.table t 3) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 9))
    (d3 (C19_488.table t 0) (C19_488.table t 10) (C19_488.table t 9) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 0) (C19_488.table t 10) (C19_488.table t 3) * d3 (C19_488.table t 0) (C19_488.table t 4) (C19_488.table t 9))
  simp [Fit,hor,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (9:V).val=9 from rfl,show (10:V).val=10 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_6_4 : Identity K (.c19_488,1) (4,(0,2,-2,1,0),(1,-1,1,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (4,(0,2,-2,1,0),(1,-1,1,0,0)) (d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 9) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 3)) (d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 3) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 9))
    (d3 (C19_488.table t 1) (C19_488.table t 0) (C19_488.table t 9) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 3)) (d3 (C19_488.table t 1) (C19_488.table t 0) (C19_488.table t 3) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 9))
  simp [Fit,hor,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (5:V).val=5 from rfl,show (6:V).val=6 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_6_5 : Identity K (.c19_488,1) (5,(0,1,0,0,0),(1,-1,1,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (5,(0,1,0,0,0),(1,-1,1,0,0)) (d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 9) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 3)) (d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 3) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 9))
    (d3 (C19_488.table t 1) (C19_488.table t 4) (C19_488.table t 9) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 3)) (d3 (C19_488.table t 1) (C19_488.table t 4) (C19_488.table t 3) * d3 (C19_488.table t 1) (C19_488.table t 5) (C19_488.table t 9))
  simp [Fit,hor,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (6:V).val=6 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_7_4 : Identity K (.c19_488,9) (4,(-1,2,-2,0,0),(-1,1,0,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (4,(-1,2,-2,0,0),(-1,1,0,0,0)) (d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 0) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 3) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 0))
    (d3 (C19_488.table t 9) (C19_488.table t 1) (C19_488.table t 0) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 9) (C19_488.table t 1) (C19_488.table t 3) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 0))
  simp [Fit,hor,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_7_5 : Identity K (.c19_488,9) (5,(0,1,-2,2,0),(1,-3,3,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (5,(0,1,-2,2,0),(1,-3,3,0,0)) (d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 0) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 3) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 0))
    (d3 (C19_488.table t 9) (C19_488.table t 2) (C19_488.table t 0) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 9) (C19_488.table t 2) (C19_488.table t 3) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 0))
  simp [Fit,hor,d3,d2,C19_488.table,show (2:V).val=2 from rfl,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rule_7_6 : Identity K (.c19_488,9) (6,(0,-1,0,0,0),(-1,1,0,0,0)) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  change Fit (6,(0,-1,0,0,0),(-1,1,0,0,0)) (d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 0) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 3) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 0))
    (d3 (C19_488.table t 9) (C19_488.table t 7) (C19_488.table t 0) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 3)) (d3 (C19_488.table t 9) (C19_488.table t 7) (C19_488.table t 3) * d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 0))
  simp [Fit,hor,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (7:V).val=7 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem rules : ∀ row ∈ profiles, row.1.1.rank ∈ activeSlice → ∀ z ∈ row.2, Identity K row.1 z := by
  unfold profiles
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro _
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨rule_0_4,rule_0_5,rule_0_6⟩
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro _
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨rule_1_4,rule_1_5⟩
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro _
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨rule_2_4,rule_2_5,rule_2_6⟩
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro h
    exact False.elim ((by decide : ¬ (Model.c18_9772).rank ∈ activeSlice) h)
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro h
    exact False.elim ((by decide : ¬ (Model.c18_9772).rank ∈ activeSlice) h)
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro _
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨rule_5_4,rule_5_5⟩
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro _
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨rule_6_4,rule_6_5⟩
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro _
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨rule_7_4,rule_7_5,rule_7_6⟩
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro h
    exact False.elim ((by decide : ¬ (Model.c19_491).rank ∈ activeSlice) h)
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro h
    exact False.elim ((by decide : ¬ (Model.c19_491).rank ∈ activeSlice) h)
  intro z hz
  contradiction

end Circles.Space.Retained.FD
end

-- globalTransfer.lean
section
/- SPDX-License-Identifier: MIT
The ten free fourth-coordinate inverses and transfer of the 26 identities
to the second chart. The argument uses no arithmetic search. -/

namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve
variable {K : Type} [Lean.Grind.Field K]

theorem profiles_exact : profiles.map Prod.fst = marks true := by rfl

abbrev Four := Int × Int × Int × Int

def coeffs (A : Mark) : Four :=
  match A.1,A.2.val with
  | .c18_4701,0 => (-1,0,2,-1)
  | .c18_4701,1 => (0,1,1,-1)
  | .c18_4701,8 => (-1,1,2,-1)
  | .c18_9772,0 => (1,0,0,-1)
  | .c18_9772,9 => (1,1,0,-2)
  | .c19_488,0 => (-1,2,1,-1)
  | .c19_488,1 => (0,1,1,-1)
  | .c19_488,9 => (-1,2,1,-1)
  | .c19_491,0 => (2,0,-1,-1)
  | .c19_491,9 => (-1,-1,1,-1)
  | _,_ => (0,0,0,0)

def lin (p : Four) : Formula K :=
  ⟨@Int.cast K Lean.Grind.Ring.intCast p.1,@Int.cast K Lean.Grind.Ring.intCast p.2.1,0,0,0,@Int.cast K Lean.Grind.Ring.intCast p.2.2.1,@Int.cast K Lean.Grind.Ring.intCast p.2.2.2⟩

theorem formulas (A : Mark) (h : A ∈ marks true) :
    A.1.formula A.2 = (lin (coeffs A) : Formula K) := by
  rw [← profiles_exact] at h
  simp only [profiles,List.map,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (⟨-1,0,0,0,0,2,-1⟩ : Formula K) = lin (-1,0,2,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨0,1,0,0,0,1,-1⟩ : Formula K) = lin (0,1,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨-1,1,0,0,0,2,-1⟩ : Formula K) = lin (-1,1,2,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨1,0,0,0,0,0,-1⟩ : Formula K) = lin (1,0,0,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨1,1,0,0,0,0,-2⟩ : Formula K) = lin (1,1,0,-2)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨-1,2,0,0,0,1,-1⟩ : Formula K) = lin (-1,2,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨0,1,0,0,0,1,-1⟩ : Formula K) = lin (0,1,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨-1,2,0,0,0,1,-1⟩ : Formula K) = lin (-1,2,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨2,0,0,0,0,-1,-1⟩ : Formula K) = lin (2,0,-1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨-1,-1,0,0,0,1,-1⟩ : Formula K) = lin (-1,-1,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind

theorem hor_scale (p : P5.Z) (n d u : K) :
    hor p (u*n) (u*d) = u^4 * hor p n d := by
  unfold hor
  grind

theorem Fit.rescale {z : Rule} {n d u v : K} (h : Fit z n d u v) (s t : K) :
    Fit z (s*n) (s*d) (t*u) (t*v) := by
  unfold Fit at *
  rw [hor_scale,hor_scale]
  grind

theorem Fit.transfer {z : Rule} {n d u v N D U V : K} (h : Fit z n d u v)
    (hd : d ≠ 0) (hv : v ≠ 0) (hn : n * D = N * d) (hu : u * V = U * v) :
    Fit z N D U V := by
  have h₁ : D / d * d = D := Lean.Grind.Field.div_mul_cancel hd
  have h₂ : V / v * v = V := Lean.Grind.Field.div_mul_cancel hv
  have h₃ : D / d * n = N := by grind
  have h₄ : V / v * u = U := by grind
  have ht := h.rescale (D/d) (V/v)
  rw [h₁,h₂,h₃,h₄] at ht
  exact ht

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}

def rightPair (H : T.Pairing) (s : T.left.Slot) :=
  T.left.m.pair T.left.root H.rightTable s

theorem cross (hc : Reduction.Compatible H) (s : T.left.Slot) (hs : 3 ≤ s.val) :
    T.left.m.den T.left.root T.left.param s.val ≠ 0 ∧
    (rightPair H s).2 ≠ 0 ∧
    T.left.m.num T.left.root T.left.param s.val * (rightPair H s).2 =
      (rightPair H s).1 * T.left.m.den T.left.root T.left.param s.val := by
  obtain ⟨a,b,c⟩ := hc.cross s hs
  exact ⟨b,a,by unfold rightPair; rw [c]; grind⟩

theorem transfer (hc : Reduction.Compatible H) {z : Rule}
    (r : Identity K (T.left.m,T.left.root) z) :
    ∃ s : T.left.Slot, s.val = z.1 ∧
      let p := rightPair H (T.left.m.idx T.left.root 3)
      let q := rightPair H s
      Fit z p.1 p.2 q.1 q.2 := by
  obtain ⟨h₀,h₁,h₂⟩ := r
  let s : T.left.Slot := ⟨z.1,h₁⟩
  obtain ⟨u,_,v⟩ := cross hc (T.left.m.idx T.left.root 3) (Nat.le_refl 3)
  obtain ⟨a,_,b⟩ := cross hc s h₀
  exact ⟨s,rfl,(h₂ T.left.param).transfer u a v b⟩

end Circles.Space.Retained.FD
end

-- globalSymProfiles.lean
section
/- SPDX-License-Identifier: MIT
Generated by global_sym.py. -/

namespace Circles.Space.Retained.FD.Sym
open Lean.Grind Classify.Twelve Audit.Rows Circles.Symmetric
variable {K : Type} [Lean.Grind.Field K]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
abbrev Row := Mark × Nat × Nat × Nat × List Nat × List Term

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
def Valid (K : Type) [Lean.Grind.Field K] (z : Row) : Prop :=
  let (A,a,b,c,l,w) := z
  ∀ t : K, Symmetric.test (A.1.br A.2 t) a b c l w = 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
def rows : List Row := [
  ((.c18_4701,0),5,0,4,[1, 2, 3, 6],[(1,1,2,0),(-6,0,4,0),(-3,0,3,0),(-1,0,2,0)]),
  ((.c18_4701,1),0,3,2,[1, 4, 5],[(1,3,3,0),(-1,2,3,0),(2,1,3,0),(-7,0,3,0),(2,0,2,0),(-1,0,1,0),(1,0,0,0)]),
  ((.c18_4701,8),4,0,1,[2, 3, 5, 6],[(13,2,2,4),(404,2,2,3),(-184,2,2,2),(-13,1,4,4),(-391,1,3,4),(313,1,3,3),(-2579,1,2,4),(1618,1,2,3),(404,1,2,2),(-1376,1,1,4),(313,1,1,3),(283,0,4,4),(-4360,0,3,4),(-1376,0,3,3),(-9697,0,2,4),(-2579,0,2,3),(13,0,2,2),(-4360,0,1,4),(-391,0,1,3),(283,0,0,4),(-13,0,0,3)]),
  ((.c18_9772,0),0,4,1,[2, 3, 5],[(1,2,0,0),(1,1,0,0)]),
  ((.c18_9772,9),3,6,7,[0, 1, 2, 4, 5],[(48,5,5,0),(-16,4,5,0),(-9,4,4,0),(40,3,5,0),(-19,2,5,0),(19,1,5,0)]),
  ((.c19_488,0),0,2,5,[1, 3, 4],[(2,3,0,0),(-1,2,0,0)]),
  ((.c19_488,1),0,2,3,[1, 4, 5],[(1,3,3,0),(-1,2,3,0),(1,2,2,0),(-1,1,3,0),(-1,1,2,0),(2,0,3,0),(2,0,2,0),(-1,0,1,0),(1,0,0,0)]),
  ((.c19_488,9),5,4,0,[1, 2, 3, 6],[(-1,4,0,0),(1,0,0,0)]),
  ((.c19_491,0),0,1,2,[3, 4, 5],[(1,3,0,0),(1,2,0,0)]),
  ((.c19_491,9),1,0,4,[2, 3, 5, 6],[(-1,3,3,0),(1,2,3,0),(2,1,4,0),(-1,1,3,0)])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem small_0 (s t : K) :
    form (fun j => s*([(-1+t*(-6+t*(-18+t*(-32+t*(-36+t*(-24+t*(-8))))))),(-1+t*(-6+t*(-15+t*(-14+t*(15+t*(60+t*(76+t*(48+t*(12))))))))),(0+t*(1+t*(9+t*(37+t*(87+t*(123+t*(97+t*(24+t*(-24+t*(-20+t*(-4))))))))))),(0+t*(0+t*(0+t*(-1+t*(-9+t*(-36+t*(-82+t*(-114+t*(-96+t*(-45+t*(-9))))))))))),(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(6+t*(15+t*(20+t*(15+t*(6+t*(1)))))))))))))] : List K)[j]?.getD 0) [(1,1,2,0),(-6,0,4,0),(-3,0,3,0),(-1,0,2,0)] = 0 := by
  simp [form] <;> grind

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem sig_0 : Valid K ((.c18_4701,0),5,0,4,[1, 2, 3, 6],[(1,1,2,0),(-6,0,4,0),(-3,0,3,0),(-1,0,2,0)]) := by
  intro t
  let u := coeff [
    (d3 (C18_4701.table t 0) (C18_4701.table t 3) (C18_4701.table t 7)*d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 11), d3 (C18_4701.table t 0) (C18_4701.table t 3) (C18_4701.table t 11)*d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 7)),
    (d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 7)*d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 11), d3 (C18_4701.table t 0) (C18_4701.table t 4) (C18_4701.table t 11)*d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 7)),
    (d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 7)*d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 11), d3 (C18_4701.table t 0) (C18_4701.table t 8) (C18_4701.table t 11)*d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 7)),
    (d3 (C18_4701.table t 0) (C18_4701.table t 1) (C18_4701.table t 7)*d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 11), d3 (C18_4701.table t 0) (C18_4701.table t 1) (C18_4701.table t 11)*d3 (C18_4701.table t 0) (C18_4701.table t 9) (C18_4701.table t 7))]
  change form u [(1,1,2,0),(-6,0,4,0),(-3,0,3,0),(-1,0,2,0)] = 0
  have e0 : u 0 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(-1+t*(-16+t*(-115+t*(-490+t*(-1375+t*(-2668+t*(-3653+t*(-3530+t*(-2360+t*(-1040+t*(-272+t*(-32)))))))))))))))))))))))))*(-1+t*(-6+t*(-18+t*(-32+t*(-36+t*(-24+t*(-8))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (9:V).val=9 from rfl,show (11:V).val=11 from rfl] <;> grind
  have e1 : u 1 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(-1+t*(-16+t*(-115+t*(-490+t*(-1375+t*(-2668+t*(-3653+t*(-3530+t*(-2360+t*(-1040+t*(-272+t*(-32)))))))))))))))))))))))))*(-1+t*(-6+t*(-15+t*(-14+t*(15+t*(60+t*(76+t*(48+t*(12))))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (9:V).val=9 from rfl,show (11:V).val=11 from rfl] <;> grind
  have e2 : u 2 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(-1+t*(-16+t*(-115+t*(-490+t*(-1375+t*(-2668+t*(-3653+t*(-3530+t*(-2360+t*(-1040+t*(-272+t*(-32)))))))))))))))))))))))))*(0+t*(1+t*(9+t*(37+t*(87+t*(123+t*(97+t*(24+t*(-24+t*(-20+t*(-4))))))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (9:V).val=9 from rfl,show (11:V).val=11 from rfl] <;> grind
  have e3 : u 3 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(-1+t*(-16+t*(-115+t*(-490+t*(-1375+t*(-2668+t*(-3653+t*(-3530+t*(-2360+t*(-1040+t*(-272+t*(-32)))))))))))))))))))))))))*(0+t*(0+t*(0+t*(-1+t*(-9+t*(-36+t*(-82+t*(-114+t*(-96+t*(-45+t*(-9))))))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (9:V).val=9 from rfl,show (11:V).val=11 from rfl] <;> grind
  have e4 : u 4 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(-1+t*(-16+t*(-115+t*(-490+t*(-1375+t*(-2668+t*(-3653+t*(-3530+t*(-2360+t*(-1040+t*(-272+t*(-32)))))))))))))))))))))))))*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(6+t*(15+t*(20+t*(15+t*(6+t*(1))))))))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (9:V).val=9 from rfl,show (11:V).val=11 from rfl] <;> grind
  simp only [form,e0,e1,e2,e3,e4]
  exact small_0 (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(-1+t*(-16+t*(-115+t*(-490+t*(-1375+t*(-2668+t*(-3653+t*(-3530+t*(-2360+t*(-1040+t*(-272+t*(-32))))))))))))))))))))))))) t

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem sig_1 : Valid K ((.c18_4701,1),0,3,2,[1, 4, 5],[(1,3,3,0),(-1,2,3,0),(2,1,3,0),(-7,0,3,0),(2,0,2,0),(-1,0,1,0),(1,0,0,0)]) := by
  intro t
  change form (coeff [
    (d3 (C18_4701.table t 1) (C18_4701.table t 0) (C18_4701.table t 6)*d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 8), d3 (C18_4701.table t 1) (C18_4701.table t 0) (C18_4701.table t 8)*d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 6)),
    (d3 (C18_4701.table t 1) (C18_4701.table t 4) (C18_4701.table t 6)*d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 8), d3 (C18_4701.table t 1) (C18_4701.table t 4) (C18_4701.table t 8)*d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 6)),
    (d3 (C18_4701.table t 1) (C18_4701.table t 5) (C18_4701.table t 6)*d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 8), d3 (C18_4701.table t 1) (C18_4701.table t 5) (C18_4701.table t 8)*d3 (C18_4701.table t 1) (C18_4701.table t 3) (C18_4701.table t 6))]) [(1,3,3,0),(-1,2,3,0),(2,1,3,0),(-7,0,3,0),(2,0,2,0),(-1,0,1,0),(1,0,0,0)] = 0
  simp [coeff,form,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (6:V).val=6 from rfl,show (8:V).val=8 from rfl] <;> grind

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem small_2 (s t : K) :
    form (fun j => s*([(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(1+t*(1))))))))))))),(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(6+t*(15+t*(23+t*(23+t*(14+t*(4))))))))))))),(0+t*(0+t*(0+t*(1+t*(8+t*(32+t*(82+t*(146+t*(185+t*(165+t*(99+t*(36+t*(6))))))))))))),(0+t*(1+t*(10+t*(48+t*(147+t*(318+t*(505+t*(594+t*(513+t*(317+t*(133+t*(34+t*(4))))))))))))),(1+t*(11+t*(56+t*(175+t*(375+t*(582+t*(672+t*(582+t*(375+t*(175+t*(56+t*(11+t*(1)))))))))))))] : List K)[j]?.getD 0) [(13,2,2,4),(404,2,2,3),(-184,2,2,2),(-13,1,4,4),(-391,1,3,4),(313,1,3,3),(-2579,1,2,4),(1618,1,2,3),(404,1,2,2),(-1376,1,1,4),(313,1,1,3),(283,0,4,4),(-4360,0,3,4),(-1376,0,3,3),(-9697,0,2,4),(-2579,0,2,3),(13,0,2,2),(-4360,0,1,4),(-391,0,1,3),(283,0,0,4),(-13,0,0,3)] = 0 := by
  simp [form] <;> grind

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem sig_2 : Valid K ((.c18_4701,8),4,0,1,[2, 3, 5, 6],[(13,2,2,4),(404,2,2,3),(-184,2,2,2),(-13,1,4,4),(-391,1,3,4),(313,1,3,3),(-2579,1,2,4),(1618,1,2,3),(404,1,2,2),(-1376,1,1,4),(313,1,1,3),(283,0,4,4),(-4360,0,3,4),(-1376,0,3,3),(-9697,0,2,4),(-2579,0,2,3),(13,0,2,2),(-4360,0,1,4),(-391,0,1,3),(283,0,0,4),(-13,0,0,3)]) := by
  intro t
  let u := coeff [
    (d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 1)*d3 (C18_4701.table t 8) (C18_4701.table t 11) (C18_4701.table t 2), d3 (C18_4701.table t 8) (C18_4701.table t 0) (C18_4701.table t 2)*d3 (C18_4701.table t 8) (C18_4701.table t 11) (C18_4701.table t 1)),
    (d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 1)*d3 (C18_4701.table t 8) (C18_4701.table t 11) (C18_4701.table t 2), d3 (C18_4701.table t 8) (C18_4701.table t 4) (C18_4701.table t 2)*d3 (C18_4701.table t 8) (C18_4701.table t 11) (C18_4701.table t 1)),
    (d3 (C18_4701.table t 8) (C18_4701.table t 3) (C18_4701.table t 1)*d3 (C18_4701.table t 8) (C18_4701.table t 11) (C18_4701.table t 2), d3 (C18_4701.table t 8) (C18_4701.table t 3) (C18_4701.table t 2)*d3 (C18_4701.table t 8) (C18_4701.table t 11) (C18_4701.table t 1)),
    (d3 (C18_4701.table t 8) (C18_4701.table t 7) (C18_4701.table t 1)*d3 (C18_4701.table t 8) (C18_4701.table t 11) (C18_4701.table t 2), d3 (C18_4701.table t 8) (C18_4701.table t 7) (C18_4701.table t 2)*d3 (C18_4701.table t 8) (C18_4701.table t 11) (C18_4701.table t 1))]
  change form u [(13,2,2,4),(404,2,2,3),(-184,2,2,2),(-13,1,4,4),(-391,1,3,4),(313,1,3,3),(-2579,1,2,4),(1618,1,2,3),(404,1,2,2),(-1376,1,1,4),(313,1,1,3),(283,0,4,4),(-4360,0,3,4),(-1376,0,3,3),(-9697,0,2,4),(-2579,0,2,3),(13,0,2,2),(-4360,0,1,4),(-391,0,1,3),(283,0,0,4),(-13,0,0,3)] = 0
  have e0 : u 0 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(12+t*(66+t*(220+t*(495+t*(792+t*(924+t*(792+t*(495+t*(220+t*(66+t*(12+t*(1))))))))))))))))))))))))))))))))))))*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(1+t*(1))))))))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind
  have e1 : u 1 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(12+t*(66+t*(220+t*(495+t*(792+t*(924+t*(792+t*(495+t*(220+t*(66+t*(12+t*(1))))))))))))))))))))))))))))))))))))*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(6+t*(15+t*(23+t*(23+t*(14+t*(4))))))))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind
  have e2 : u 2 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(12+t*(66+t*(220+t*(495+t*(792+t*(924+t*(792+t*(495+t*(220+t*(66+t*(12+t*(1))))))))))))))))))))))))))))))))))))*(0+t*(0+t*(0+t*(1+t*(8+t*(32+t*(82+t*(146+t*(185+t*(165+t*(99+t*(36+t*(6))))))))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind
  have e3 : u 3 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(12+t*(66+t*(220+t*(495+t*(792+t*(924+t*(792+t*(495+t*(220+t*(66+t*(12+t*(1))))))))))))))))))))))))))))))))))))*(0+t*(1+t*(10+t*(48+t*(147+t*(318+t*(505+t*(594+t*(513+t*(317+t*(133+t*(34+t*(4))))))))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind
  have e4 : u 4 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(12+t*(66+t*(220+t*(495+t*(792+t*(924+t*(792+t*(495+t*(220+t*(66+t*(12+t*(1))))))))))))))))))))))))))))))))))))*(1+t*(11+t*(56+t*(175+t*(375+t*(582+t*(672+t*(582+t*(375+t*(175+t*(56+t*(11+t*(1))))))))))))) := by
    simp [u,coeff,d3,d2,C18_4701.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (7:V).val=7 from rfl,show (8:V).val=8 from rfl,show (11:V).val=11 from rfl] <;> grind
  simp only [form,e0,e1,e2,e3,e4]
  exact small_2 (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(1+t*(12+t*(66+t*(220+t*(495+t*(792+t*(924+t*(792+t*(495+t*(220+t*(66+t*(12+t*(1)))))))))))))))))))))))))))))))))))) t

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem sig_5 : Valid K ((.c19_488,0),0,2,5,[1, 3, 4],[(2,3,0,0),(-1,2,0,0)]) := by
  intro t
  change form (coeff [
    (d3 (C19_488.table t 0) (C19_488.table t 3) (C19_488.table t 4)*d3 (C19_488.table t 0) (C19_488.table t 10) (C19_488.table t 9), d3 (C19_488.table t 0) (C19_488.table t 3) (C19_488.table t 9)*d3 (C19_488.table t 0) (C19_488.table t 10) (C19_488.table t 4)),
    (d3 (C19_488.table t 0) (C19_488.table t 5) (C19_488.table t 4)*d3 (C19_488.table t 0) (C19_488.table t 10) (C19_488.table t 9), d3 (C19_488.table t 0) (C19_488.table t 5) (C19_488.table t 9)*d3 (C19_488.table t 0) (C19_488.table t 10) (C19_488.table t 4)),
    (d3 (C19_488.table t 0) (C19_488.table t 1) (C19_488.table t 4)*d3 (C19_488.table t 0) (C19_488.table t 10) (C19_488.table t 9), d3 (C19_488.table t 0) (C19_488.table t 1) (C19_488.table t 9)*d3 (C19_488.table t 0) (C19_488.table t 10) (C19_488.table t 4))]) [(2,3,0,0),(-1,2,0,0)] = 0
  simp [coeff,form,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (9:V).val=9 from rfl,show (10:V).val=10 from rfl] <;> grind

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem sig_6 : Valid K ((.c19_488,1),0,2,3,[1, 4, 5],[(1,3,3,0),(-1,2,3,0),(1,2,2,0),(-1,1,3,0),(-1,1,2,0),(2,0,3,0),(2,0,2,0),(-1,0,1,0),(1,0,0,0)]) := by
  intro t
  change form (coeff [
    (d3 (C19_488.table t 1) (C19_488.table t 3) (C19_488.table t 5)*d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 9), d3 (C19_488.table t 1) (C19_488.table t 3) (C19_488.table t 9)*d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 5)),
    (d3 (C19_488.table t 1) (C19_488.table t 0) (C19_488.table t 5)*d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 9), d3 (C19_488.table t 1) (C19_488.table t 0) (C19_488.table t 9)*d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 5)),
    (d3 (C19_488.table t 1) (C19_488.table t 4) (C19_488.table t 5)*d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 9), d3 (C19_488.table t 1) (C19_488.table t 4) (C19_488.table t 9)*d3 (C19_488.table t 1) (C19_488.table t 6) (C19_488.table t 5))]) [(1,3,3,0),(-1,2,3,0),(1,2,2,0),(-1,1,3,0),(-1,1,2,0),(2,0,3,0),(2,0,2,0),(-1,0,1,0),(1,0,0,0)] = 0
  simp [coeff,form,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (6:V).val=6 from rfl,show (9:V).val=9 from rfl] <;> grind

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem small_7 (s t : K) :
    form (fun j => s*([(1+t*(4+t*(7+t*(7+t*(4+t*(1)))))),(4+t*(16+t*(32+t*(40+t*(34+t*(20+t*(7+t*(1)))))))),(6+t*(24+t*(50+t*(66+t*(60+t*(38+t*(18+t*(6+t*(1))))))))),(4+t*(16+t*(32+t*(40+t*(34+t*(20+t*(7+t*(1)))))))),(1+t*(4+t*(7+t*(7+t*(4+t*(1))))))] : List K)[j]?.getD 0) [(-1,4,0,0),(1,0,0,0)] = 0 := by
  simp [form] <;> grind

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem sig_7 : Valid K ((.c19_488,9),5,4,0,[1, 2, 3, 6],[(-1,4,0,0),(1,0,0,0)]) := by
  intro t
  let u := coeff [
    (d3 (C19_488.table t 9) (C19_488.table t 3) (C19_488.table t 1)*d3 (C19_488.table t 9) (C19_488.table t 0) (C19_488.table t 2), d3 (C19_488.table t 9) (C19_488.table t 3) (C19_488.table t 2)*d3 (C19_488.table t 9) (C19_488.table t 0) (C19_488.table t 1)),
    (d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 1)*d3 (C19_488.table t 9) (C19_488.table t 0) (C19_488.table t 2), d3 (C19_488.table t 9) (C19_488.table t 4) (C19_488.table t 2)*d3 (C19_488.table t 9) (C19_488.table t 0) (C19_488.table t 1)),
    (d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 1)*d3 (C19_488.table t 9) (C19_488.table t 0) (C19_488.table t 2), d3 (C19_488.table t 9) (C19_488.table t 5) (C19_488.table t 2)*d3 (C19_488.table t 9) (C19_488.table t 0) (C19_488.table t 1)),
    (d3 (C19_488.table t 9) (C19_488.table t 7) (C19_488.table t 1)*d3 (C19_488.table t 9) (C19_488.table t 0) (C19_488.table t 2), d3 (C19_488.table t 9) (C19_488.table t 7) (C19_488.table t 2)*d3 (C19_488.table t 9) (C19_488.table t 0) (C19_488.table t 1))]
  change form u [(-1,4,0,0),(1,0,0,0)] = 0
  have e0 : u 0 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(16+t*(128+t*(480+t*(1120+t*(1816+t*(2160+t*(1936+t*(1320+t*(681+t*(260+t*(70+t*(12+t*(1)))))))))))))))))))))))))))))*(1+t*(4+t*(7+t*(7+t*(4+t*(1)))))) := by
    simp [u,coeff,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (7:V).val=7 from rfl,show (9:V).val=9 from rfl] <;> grind
  have e4 : u 4 = (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(16+t*(128+t*(480+t*(1120+t*(1816+t*(2160+t*(1936+t*(1320+t*(681+t*(260+t*(70+t*(12+t*(1)))))))))))))))))))))))))))))*(1+t*(4+t*(7+t*(7+t*(4+t*(1)))))) := by
    simp [u,coeff,d3,d2,C19_488.table,show (3:V).val=3 from rfl,show (4:V).val=4 from rfl,show (5:V).val=5 from rfl,show (7:V).val=7 from rfl,show (9:V).val=9 from rfl] <;> grind
  simp only [form,e0,e4]
  exact small_7 (0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(0+t*(16+t*(128+t*(480+t*(1120+t*(1816+t*(2160+t*(1936+t*(1320+t*(681+t*(260+t*(70+t*(12+t*(1))))))))))))))))))))))))))))) t

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem all_valid : ∀ z ∈ rows, z.1.1.rank ∈ activeSlice → Valid K z := by
  unfold rows
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · exact fun _ => sig_0
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · exact fun _ => sig_1
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · exact fun _ => sig_2
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro h
    exact False.elim ((by decide : ¬ (Model.c18_9772).rank ∈ activeSlice) h)
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro h
    exact False.elim ((by decide : ¬ (Model.c18_9772).rank ∈ activeSlice) h)
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · exact fun _ => sig_5
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · exact fun _ => sig_6
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · exact fun _ => sig_7
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro h
    exact False.elim ((by decide : ¬ (Model.c19_491).rank ∈ activeSlice) h)
  rw [List.forall_mem_cons]
  refine ⟨?_,?_⟩
  · intro h
    exact False.elim ((by decide : ¬ (Model.c19_491).rank ∈ activeSlice) h)
  intro z hz
  contradiction

end Circles.Space.Retained.FD.Sym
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
def Model.arg (m : Model) (t : K) := @Int.cast K Lean.Grind.Ring.intCast m.unit * t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def Model.factor (m : Model) : K := (@Int.cast K Lean.Grind.Ring.intCast m.unit : K)^4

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
private theorem rows_c18_2528 (t : K) (i : V) : Model.represents K .c18_2528 t i := by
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
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (2,3,1,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^2+3*t+2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t+1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (2,3,1,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^2+3*t+2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (2,2,1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (2,3,1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (4,5,2,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^2+2*t+2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^2+3*t+2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(2*t^2+5*t+4))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-2,-3,-2,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,-1,-1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-4,-7,-4,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-2*t^2-3*t-2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t^2-t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-4*t^2-7*t-4))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (2,3,1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-2,-2,-1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,1,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^2+3*t+2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t^2-2*t-2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^2+t))
    simp only [eval,Prod.mk.injEq]
    grind
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem rows_c18_4701 (t : K) (i : V) : Model.represents K .c18_4701 t i := by
  rcases pivotCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,3,4,2,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,2,2,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,2,1,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(2*t^3+4*t^2+3*t+1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(2*t^3+2*t^2+t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^3+2*t^2+t))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,3,3,1),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,1,1),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,2,1)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+3*t^3+3*t^2+t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+t^3+t^2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+2*t^3+t^2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t+1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,3,3,1),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,1,1),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,1,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+3*t^3+3*t^2+t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+t^3+t^2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^3+t^2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,2,1),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,1,1),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,2,1)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+2*t^3+t^2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+t^3+t^2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+2*t^3+t^2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,2,2,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,1,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(2*t^3+2*t^2+t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^3+t^2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,2,2,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,2,1,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(2*t^3+2*t^2+t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^3+2*t^2+t))
    simp only [eval,Prod.mk.injEq]
    grind
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem rows_c18_6056 (t : K) (i : V) : Model.represents K .c18_6056 t i := by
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
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t+1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-2,-1,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t-2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t+1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-2,-8,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,-4,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-2,-4,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-8*t-2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-4*t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-4*t-2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (2,8,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,4,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,6,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(8*t+2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(4*t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(6*t))
    simp only [eval,Prod.mk.injEq]
    grind
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem rows_c19_488 (t : K) (i : V) : Model.represents K .c19_488 t i := by
  rcases pivotCases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t+1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,1,1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^2+t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,-1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t^2-t-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,1,1),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,1,1,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,2,2,1)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+t^3+t^2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^3+t^2),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(t^4+2*t^3+2*t^2))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,-1,-1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (-1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t^2-t-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-1))
    simp only [eval,Prod.mk.injEq]
    grind
  · change (eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,0,0,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (0,-1,-1,0,0),eval (@Int.cast K Lean.Grind.Ring.intCast 1 * t) (1,0,0,0,0)) = ((@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(0),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(-t^2-t),(@Int.cast K Lean.Grind.Ring.intCast 1 : K)^4*(1))
    simp only [eval,Prod.mk.injEq]
    grind
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem Model.poly_rep (m : Model) (t : K) (i : V) (hact : m.rank ∈ activeSlice) : Model.represents K m t i := by
  cases m
  · exact False.elim ((by decide +kernel : Model.c18_1673.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2498.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2527.rank ∉ activeSlice) hact)
  · exact rows_c18_2528 t i
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)
  · exact rows_c18_4701 t i
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact rows_c18_6056 t i
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)
  · exact rows_c19_488 t i
  · exact False.elim ((by decide +kernel : Model.c19_491.rank ∉ activeSlice) hact)

end Circles.Space.Retained
end

-- compatOps.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Circles.P5
open Lean.Grind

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

-- globalEuclid.lean
section
/- SPDX-License-Identifier: MIT
A bounded integer pseudo-Euclidean test. A success proves nonvanishing at
every nonzero root of the defining quintic, including complex roots.
-/

namespace Circles.P5
open Lean.Grind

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
  have nz (x : Int) (hx : x ≠ 0) : (@Int.cast K Lean.Grind.Ring.intCast x : K) ≠ 0 := by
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

-- globalMixed.lean
section
/- SPDX-License-Identifier: MIT
Finite mixed (free on left, discrete on right) test. All quantities
are scaled integers or remainders modulo a monic quintic.
-/

namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve P5

abbrev Mat := List (List Z)

def matrix (B : Mark) : Mat :=
  let ix := List.range (B.1.blocks B.2).length
  ix.map fun i => ix.map fun j => B.1.polyBr B.2 i j

def entry (M : Mat) (s : List Nat) (i j : Nat) : Z :=
  let u := (s[i]?).getD 0
  let v := (s[j]?).getD 0
  ((((M[u]?).getD [])[v]?).getD zero)

def pair (M : Mat) (c : Z) (s : List Nat) (k : Nat) : Z × Z :=
  let D := entry M s
  (mul c (D k 0) (D 2 1),mul c (D k 1) (D 2 0))

def quartic (c n d : Z) : Z × Z × Z × Z × Z :=
  let x := mul c n n
  let y := mul c n d
  let z := mul c d d
  (mul c z z,mul c z y,mul c x z,mul c x y,mul c x x)

def combine (p : Z) (a : Z × Z × Z × Z × Z) : Z :=
  add (scale p.1 a.1) (add (scale p.2.1 a.2.1) (add (scale p.2.2.1 a.2.2.1)
    (add (scale p.2.2.2.1 a.2.2.2.1) (scale p.2.2.2.2 a.2.2.2.2))))

def obstruction (c : Z) (p q : Z × Z) (r : Rule) :=
  let a := quartic c p.1 p.2
  P5.det2 c (combine r.2.1 a) (combine r.2.2 a) q.1 q.2

def blocked (M : Mat) (c : Z) (s : List Nat) (rs : List Rule) : Bool :=
  let p := pair M c s 3
  rs.any fun r => nonzero c (obstruction c p (pair M c s r.1) r)

def poly (c : Z) : List Int → Z
  | [] => zero
  | a::l => add (scale a one) (shift c (poly c l))

def sameMark (a b : Mark) := a.1.rank == b.1.rank && a.2 == b.2

def inverseOK (c : Z) (f : Four) (p : Z × Z) (e : MatchRow) : Bool :=
  let u := add (scale f.1 p.2) (scale f.2.1 p.1)
  let v := add (scale f.2.2.1 p.2) (scale f.2.2.2 p.1)
  nonzero c (poly c e.V) && vanish c (poly c e.g) &&
    vanish c (P5.det2 c u v (poly c e.U) (poly c e.V))

def approve (A B : Mark) (s : List Nat) (p : Z × Z) (e : MatchRow) : Bool :=
  sameMark e.a A && sameMark e.b B && e.sigma == s && B.1.unit == 1 &&
    inverseOK B.1.modulus (coeffs A) p e

end Circles.Space.Retained.FD
end

-- globalSound.lean
section
/- SPDX-License-Identifier: MIT
Correctness of the mixed free-discrete direction checker, independently
of the method used to evaluate the finite Boolean computation.
-/

namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve P5

variable {K : Type} [Lean.Grind.Field K] {t : K} {c : Z}

theorem eval_combine (hv : P5.Valid c t) (f n d : Z) :
    eval t (combine f (quartic c n d)) = hor f (eval t n) (eval t d) := by
  simp only [combine,quartic,eval_add,eval_scale,eval_mul hv,hor]
  grind

theorem eval_obstruction (hv : P5.Valid c t) (p q : Z × Z) (r : Rule)
    (h : Fit r (eval t p.1) (eval t p.2) (eval t q.1) (eval t q.2)) :
    eval t (obstruction c p q r) = 0 := by
  simp only [obstruction,P5.det2,eval_sub,eval_mul hv,eval_combine hv]
  unfold Fit at h
  grind

theorem eval_poly (hv : P5.Valid c t) (l : List Int) :
    eval t (poly c l) = ev l t := by
  induction l with
  | nil => rw [ev,poly,eval_zero]
  | cons a l ih =>
    rw [poly,eval_add,eval_scale,eval_one,eval_shift hv,ev,ih]
    grind

theorem matrix_at (B : Mark) (u v : B.1.Dir B.2) :
    (((matrix B)[u.val]?).getD [])[v.val]? = some (B.1.polyBr B.2 u.val v.val) := by
  have hu : u.val < (List.range (B.1.blocks B.2).length).length := by simp
  have hv : v.val < (List.range (B.1.blocks B.2).length).length := by simp
  simp only [matrix,List.getElem?_map,List.getElem?_eq_getElem hu,List.getElem?_eq_getElem hv,
    Option.map_some,List.getElem_range,Option.getD_some]

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}

abbrev left (T : Twins P i j) : Mark := (T.left.m,T.left.root)
abbrev right (T : Twins P i j) : Mark := (T.right.m,T.right.root)

theorem entry_at (H : T.Pairing) (u v : T.left.Slot) :
    entry (matrix (right T)) H.sigma u.val v.val =
    T.right.m.polyBr T.right.root (H.perm u).val (H.perm v).val := by
  simp only [entry,H.sigma_at,Option.getD_some]
  rw [matrix_at (right T) (H.perm u) (H.perm v)]
  simp only [right,Option.getD_some]

variable [Lean.Grind.IsCharP K 0]

theorem eval_pair (H : T.Pairing) (hf : T.right.m.free = false) (u : T.left.Slot) :
    let q := pair (matrix (right T)) T.right.m.modulus H.sigma u.val
    let x := T.right.m.arg T.right.param
    let p := rightPair H u
    let a : K := T.right.m.factor ^ 6
    (eval x q.1,eval x q.2) = (a*p.1,a*p.2) := by
  have hv := (Model.valid_arg T.right.allowed.1 hf).1
  have f (u v : T.left.Slot) :
      eval (T.right.m.arg T.right.param) (entry (matrix (right T)) H.sigma u.val v.val) =
      T.right.m.factor ^ 3 * H.rightTable u v := by
    rw [entry_at]
    exact Model.eval_br T.right.allowed.1 hf T.right.allowed.2.2 _ _ _
  let h := T.left.m.idx T.left.root
  have f0 := f u (h 0)
  have f1 := f u (h 1)
  have f20 := f (h 2) (h 0)
  have f21 := f (h 2) (h 1)
  change eval _ (entry _ _ u.val 0) = _ at f0
  change eval _ (entry _ _ u.val 1) = _ at f1
  change eval _ (entry _ _ 2 0) = _ at f20
  change eval _ (entry _ _ 2 1) = _ at f21
  simp only [pair,eval_mul hv,f0,f1,f20,f21,rightPair,Model.pair,Ratios.xCoord,Ratios.yCoord]
  dsimp only [h]
  have mulPair (a b d : K) : a^3*b*(a^3*d) = a^6*(b*d) := by grind
  rw [mulPair,mulPair]

theorem blocked_false (hc : Reduction.Compatible H) (hf : T.right.m.free = false)
    {rs : List Rule} (hr : ∀ z ∈ rs, Identity K (left T) z) :
    blocked (matrix (right T)) T.right.m.modulus H.sigma rs = false := by
  obtain ⟨hv,hn⟩ := Model.valid_arg T.right.allowed.1 hf
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨z,hz,he⟩ := List.any_eq_true.mp h
  obtain ⟨s,hs,fit⟩ := transfer hc (hr z hz)
  rw [← hs] at he
  apply nonzero_sound hv hn he
  apply eval_obstruction hv
  have h₁ := eval_pair H hf (T.left.m.idx T.left.root 3)
  have h₂ := eval_pair H hf s
  have ea := congrArg Prod.fst h₁
  have eb := congrArg Prod.snd h₁
  have ec := congrArg Prod.fst h₂
  have ed := congrArg Prod.snd h₂
  dsimp only at ea eb
  rw [show (T.left.m.idx T.left.root 3).val = 3 by rfl] at ea eb
  dsimp only at ec ed
  rw [ea,eb,ec,ed]
  exact Fit.rescale fit _ _

end Circles.Space.Retained.FD
end

-- globalValidation.lean
section
/- SPDX-License-Identifier: MIT
Every actual mixed pair rejected by no necessary test is present
in the table with the correct parameter relation.
-/

namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve P5

theorem same_iff {a b : Mark} (h : sameMark a b = true) : a = b := by
  have inv (m : Model) : (ranked true ++ ranked false)[m.rank]? = some m := by
    cases m <;> rfl
  simp only [sameMark,Bool.and_eq_true,beq_iff_eq] at h
  have e := inv a.1
  rw [h.1,inv] at e
  exact Prod.ext (Option.some.inj e.symm) h.2

variable {K : Type} [Lean.Grind.Field K]

def relation (a : Four) (n d u v : K) :=
  (@Int.cast K Lean.Grind.Ring.intCast a.1 * d + @Int.cast K Lean.Grind.Ring.intCast a.2.1 * n) * v =
    (@Int.cast K Lean.Grind.Ring.intCast a.2.2.1 * d + @Int.cast K Lean.Grind.Ring.intCast a.2.2.2 * n) * u

theorem solve {f : Four} {n d s u v : K} (hd : d ≠ 0)
    (hb : (lin f).bottom (n/d) ≠ 0)
    (hs : (lin f).get (n/d) = s) (h : relation f n d u v) :
    s*v = u := by
  have ee : n/d*d = n := Lean.Grind.Field.div_mul_cancel hd
  have ht : s * (lin f).bottom (n/d) = (lin f).top (n/d) := by
    rw [← hs]
    exact Lean.Grind.Field.div_mul_cancel hb
  have ex : (lin f).top (n/d)*d = @Int.cast K Lean.Grind.Ring.intCast f.1 * d + @Int.cast K Lean.Grind.Ring.intCast f.2.1 * n := by
    simp only [lin,Formula.top]
    grind
  have ey : (lin f).bottom (n/d)*d = @Int.cast K Lean.Grind.Ring.intCast f.2.2.1 * d + @Int.cast K Lean.Grind.Ring.intCast f.2.2.2 * n := by
    simp only [lin,Formula.bottom]
    grind
  unfold relation at h
  rw [← ex,← ey,← ht] at h
  grind

variable [Lean.Grind.IsCharP K 0]

theorem inverse_sound {c : Z} {p : Z × Z} {t : K} {f : Four} {e : MatchRow}
    (hv : P5.Valid c t) (hn : t ≠ 0)
    (h : inverseOK c f p e = true) :
    ev e.V t ≠ 0 ∧ ev e.g t = 0 ∧
      relation f (eval t p.1) (eval t p.2) (ev e.U t) (ev e.V t) := by
  simp only [inverseOK,Bool.and_eq_true] at h
  have hc := nonzero_sound hv hn h.1.1
  have hg := vanish_sound hv hn h.1.2
  have he := vanish_sound hv hn h.2
  rw [eval_poly hv] at hc hg
  refine ⟨hc,hg,?_⟩
  simp only [P5.det2,eval_sub,eval_mul hv,eval_add,eval_scale,eval_poly hv] at he
  unfold relation
  grind

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}

theorem approved (hc : Reduction.Compatible H)
    (hf : T.left.m.free = true) (hd : T.right.m.free = false) {e : MatchRow}
    (h : approve (left T) (right T) H.sigma
      (pair (matrix (right T)) T.right.m.modulus H.sigma 3) e = true) :
    e.Valid H := by
  simp only [approve,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hs⟩,unit⟩,hi⟩ := h
  change T.right.m.unit = 1 at unit
  have he : T.right.m.arg T.right.param = T.right.param := by
    rw [Model.arg,unit]
    grind
  have hx : T.right.m.factor (K:=K) = 1 := by
    rw [Model.factor,unit]
    grind
  obtain ⟨hv,hn⟩ := Model.valid_arg T.right.allowed.1 hd
  rw [he] at hv hn
  obtain ⟨hV,hg,hr⟩ := inverse_sound hv hn hi
  refine ⟨same_iff ha,same_iff hb,fun s => by rw [hs,H.sigma_at s],hV,?_,hg⟩
  have hp := eval_pair H hd (T.left.m.idx T.left.root 3)
  have ea := congrArg Prod.fst hp
  have eb := congrArg Prod.snd hp
  dsimp only at ea eb
  rw [show (T.left.m.idx T.left.root 3).val = 3 by rfl,he,hx] at ea eb
  have h1 : (1:K)^6 = 1 := by grind
  rw [h1] at ea eb
  have mul_one (x : K) : 1*x = x := by grind
  rw [ea,eb,mul_one,mul_one] at hr
  obtain ⟨_,hdn,_⟩ := cross hc (T.left.m.idx T.left.root 3) (Nat.le_refl 3)
  have ht := (hc.left hf).1
  have hw := (hc.left hf).2.1
  have hform := formulas (K:=K) (left T) (mark_mem hf T.left.mem)
  change T.left.m.formula T.left.root = _ at hform
  rw [hform] at ht hw
  exact solve hdn hw ht hr

end Circles.Space.Retained.FD
end

-- globalSymCheck.lean
section
/- SPDX-License-Identifier: MIT
The optional frame check, reduced to quintic remainders.
-/
namespace Circles.Space.Retained.FD.Sym
open Lean.Grind Classify.Twelve P5 Circles.Symmetric

abbrev Frame := Nat × Nat × Nat × List Nat

def weights (r : Row) : List Term := r.2.2.2.2.2

def frame (r : Row) : Frame :=
  (r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1)

def route (s : List Nat) (k : Nat) : Nat := s[k]?.getD 0

def bucket (f : Frame) (s : List Nat) : Frame :=
  let a := route s
  (a f.1,a f.2.1,a f.2.2.1,(f.2.2.2.map a).mergeSort)

def coeffZ (m : Z) : List (Z × Z) → Nat → Z
  | [], j => if j=0 then one else zero
  | p::l,0 => mul m p.2 (coeffZ m l 0)
  | p::l,j+1 => add (mul m p.2 (coeffZ m l (j+1))) (mul m p.1 (coeffZ m l j))

def formZ (m : Z) (e : Nat → Z) : List Term → Z
  | [] => zero
  | (z,a,b,c)::w => add (scale z (mul m (mul m (e a) (e b)) (e c))) (formZ m e w)

def readMat (M : Mat) (x y : Nat) : Z := (((M[x]?).getD [])[y]?).getD zero

def coordsZ (m : Z) (D : Nat → Nat → Z) (a b c i : Nat) : Z × Z :=
  (mul m (D i b) (D c a),mul m (D i a) (D c b))

def signature (m : Z) (M : Mat) (f : Frame) : Nat → Z :=
  let (a,b,c,l) := f
  coeffZ m (l.map (coordsZ m (readMat M) a b c))

def reject (m : Z) (M : Mat) (f : Frame) (w : List Term) : Bool :=
  nonzero m (formZ m (signature m M f) w)

variable {K : Type} [Lean.Grind.Field K] {t : K} {m : Z}
def ev2 (t : K) (p : Z × Z) := (eval t p.1,eval t p.2)

theorem coeff_eval (h : P5.Valid m t) (l : List (Z × Z)) (j : Nat) :
    eval t (coeffZ m l j) = coeff (l.map (ev2 t)) j := by
  induction l generalizing j with
  | nil =>
    rw [coeffZ,List.map,coeff]
    split <;> simp only [eval_one,eval_zero]
  | cons p l ih =>
    cases j <;> simp only [coeffZ,eval_add,eval_mul h,ih,List.map,coeff,ev2]

theorem form_eval (h : P5.Valid m t) (e : Nat → Z) (w : List Term) :
    eval t (formZ m e w) = form (fun i => eval t (e i)) w := by
  induction w with
  | nil => simp only [formZ,form,eval_zero]
  | cons p w ih =>
    obtain ⟨z,a,b,c⟩ := p
    simp only [formZ,eval_add,eval_scale,eval_mul h,ih,form]
    grind

def realMat (t : K) (M : Mat) (x y : Nat) := eval t (readMat M x y)

theorem sig_eval (h : P5.Valid m t) (M : Mat) (a b c : Nat) (l : List Nat) :
    (fun i => eval t (signature m M (a,b,c,l) i)) =
    coeff (l.map (coords (realMat t M) a b c)) := by
  funext i
  simp only [signature,coeff_eval h,List.map_map]
  congr 2
  funext j
  simp only [Function.comp_apply,ev2,coordsZ,eval_mul h,coords,Ratios.xCoord,
    Ratios.yCoord,realMat]

theorem rule_reject [Lean.Grind.IsCharP K 0] (h : P5.Valid m t) (hn : t ≠ 0) (M : Mat)
    (a b c : Nat) (l : List Nat) (w : List Term)
    (ht : Symmetric.test (realMat t M) a b c l w = 0) :
    reject m M (a,b,c,l) w = false := by
  apply Bool.eq_false_iff.mpr
  intro q
  apply nonzero_sound h hn q
  rw [form_eval h,sig_eval h]
  exact ht

end Circles.Space.Retained.FD.Sym
end

-- globalCut.lean
section
/- SPDX-License-Identifier: MIT
Groups of right frames excluded simultaneously by the same free model.
-/
namespace Circles.Space.Retained.FD.Sym

abbrev Slice := Mark × Nat × List Frame

def sliceOK (d : Slice) : Bool :=
  let B := d.1
  let w := ((rows[d.2.1]?).map weights).getD []
  d.2.2.all fun f => reject B.1.modulus (matrix B) f w

def ValidSlices (d : List Slice) := ∀ e ∈ d, sliceOK e = true

end Circles.Space.Retained.FD.Sym
end

-- globalSymBridge.lean
section
/- SPDX-License-Identifier: MIT
The three-direction test is necessary for every actual mixed match.
-/
namespace Circles.Space.Retained.FD.Sym
open Lean.Grind Classify.Twelve P5 Circles.Symmetric

variable {K : Type} [Lean.Grind.Field K]

theorem local_scale (L R : Nat → K × K) (l : List Nat)
    (h : ∀ i ∈ l, proportional (L i) (R i)) :
    ∃ t : K, t ≠ 0 ∧ ∀ j, coeff (l.map L) j = t * coeff (l.map R) j := by
  induction l with
  | nil => exact ⟨1,by grind,fun _ => by grind⟩
  | cons i l ih =>
    obtain ⟨s,hs,hx,hy⟩ := h i List.mem_cons_self
    obtain ⟨t,ht,he⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨s*t,by grind,?_⟩
    intro j
    cases j <;> simp only [List.map,coeff,hx,hy,he] <;> grind

def within (A : Mark) (f : Frame) : Prop :=
  let n := (A.1.blocks A.2).length
  f.1 < n ∧ f.2.1 < n ∧ f.2.2.1 < n ∧ ∀ k ∈ f.2.2.2, k < n

theorem first_marks : rows.map Prod.fst = marks true := by rfl

theorem row_bounds : ∀ r ∈ rows, within r.1 (frame r) := by
  simp only [rows,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  simp only [within,frame,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' first | apply And.intro | decide +kernel

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}
variable [Lean.Grind.IsCharP K 0]

def realRight (T : Twins P i j) : Nat → Nat → K :=
  realMat (T.right.m.arg T.right.param) (matrix (right T))

theorem matrix_eval (H : T.Pairing) (hf : T.right.m.free = false)
    (u v : T.left.Slot) :
    realRight T (route H.sigma u.val) (route H.sigma v.val) =
    T.right.m.factor ^ 3 * H.rightTable u v := by
  change eval _ (entry (matrix (right T)) H.sigma u.val v.val) = _
  rw [entry_at]
  exact Model.eval_br T.right.allowed.1 hf T.right.allowed.2.2 _ _ _

theorem pointwise (hc : Reduction.Compatible H) (hf : T.right.m.free = false)
    (a b c u : T.left.Slot) :
    proportional
      (coords (T.left.m.br T.left.root T.left.param) a.val b.val c.val u.val)
      (coords (realRight T) (route H.sigma a.val) (route H.sigma b.val)
        (route H.sigma c.val) (route H.sigma u.val)) := by
  obtain ⟨s,hs,hx,hy⟩ := hc.projective.sameXY a b c u
  have hf₀ := Model.factor_ne (K:=K) T.right.m
  let q := T.right.m.factor (K:=K) ^ 6
  have hq : q ≠ 0 := by unfold q; grind
  have hu : s / q * q = s := Lean.Grind.Field.div_mul_cancel hq
  have hn : s / q ≠ 0 := by grind
  have ex (x y : K) :
      s / q * (T.right.m.factor ^ 3 * x * (T.right.m.factor ^ 3 * y)) = s*(x*y) := by
    have hw : (T.right.m.factor ^ 3 * x * (T.right.m.factor ^ 3 * y)) = q*(x*y) := by
      unfold q
      grind
    rw [hw]
    grind
  refine ⟨s/q,hn,?_,?_⟩
  · simp only [coords,Ratios.xCoord,matrix_eval H hf,ex]
    exact hx
  · simp only [coords,Ratios.yCoord,matrix_eval H hf,ex]
    exact hy

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::l => if x ≤ y then x::y::l else y::insert x l

def sorted : List Nat → List Nat
  | [] => []
  | x::l => insert x (sorted l)

theorem insert_perm (x : Nat) (l : List Nat) : (insert x l).Perm (x::l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    rw [insert]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)

theorem sorted_perm (l : List Nat) : (sorted l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (insert_perm _ _).trans (List.Perm.cons x ih)

def classified (f : Frame) (s : List Nat) : Frame :=
  let q := route s
  (q f.1,q f.2.1,q f.2.2.1,sorted (f.2.2.2.map q))

theorem frame_reject (hc : Reduction.Compatible H) (hf : T.right.m.free = false)
    {r : Row} (hm : r ∈ rows) (he : r.1 = left T) :
    reject T.right.m.modulus (matrix (right T)) (classified (frame r) H.sigma)
      (weights r) = false := by
  obtain ⟨A,a,b,c,l,w⟩ := r
  change A = left T at he
  subst A
  have hr := all_valid (K:=K) _ hm T.left.allowed.2.2 T.left.param
  obtain ⟨ha,hb,hd,hl⟩ := row_bounds _ hm
  let q := route H.sigma
  let L := coords (T.left.m.br T.left.root T.left.param) a b c
  let R := coords (realRight T) (q a) (q b) (q c)
  have prop (u : Nat) (hu : u ∈ l) : proportional (L u) ((R ∘ q) u) :=
    pointwise hc hf ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hd⟩ ⟨u,hl u hu⟩
  obtain ⟨d,dn,he⟩ := local_scale L (R ∘ q) l prop
  obtain ⟨hv,hn⟩ := Model.valid_arg T.right.allowed.1 hf
  apply rule_reject hv hn
  change form (coeff ((sorted (l.map q)).map R)) w = 0
  have p := sorted_perm (l.map q)
  have hp := invariant (p.map R)
  rw [hp,List.map_map]
  change form (coeff (l.map L)) w = 0 at hr
  rw [homogeneous he] at hr
  grind

end Circles.Space.Retained.FD.Sym
end

-- globalLive.lean
section
/- SPDX-License-Identifier: MIT
The residual orders use the original homogeneous and inverse tests.
-/
namespace Circles.Space.Retained.FD.Sym
open Lean.Grind

abbrev Bundle := Mark × Nat × List (List Nat)

def markOf (k : Nat) : Mark :=
  ((rows[k]?).map Prod.fst).getD (.c18_4701,0)

def rulesOf (k : Nat) : List Rule :=
  ((profiles[k]?).map Prod.snd).getD []

def accepted (B : Mark) (k : Nat) (s : List Nat) :=
  let M := matrix B
  let c := B.1.modulus
  blocked M c s (rulesOf k) || fd.any (approve (markOf k) B s (pair M c s 3))

def bundleOK (d : Bundle) : Bool := d.2.2.all (accepted d.1 d.2.1)

def ValidBundles (d : List Bundle) := ∀ e ∈ d, bundleOK e = true

theorem same_marks : profiles.map Prod.fst = rows.map Prod.fst :=
  profiles_exact.trans first_marks.symm

theorem rule_mem (k : Nat) (hk : k < rows.length) : (markOf k, rulesOf k) ∈ profiles := by
  have h := congrArg (fun l => l[k]?) same_marks
  simp only [List.getElem?_map,List.getElem?_eq_getElem hk] at h
  have hp : k < profiles.length := by
    have h₁ := congrArg List.length same_marks
    simp only [List.length_map] at h₁
    exact h₁.symm ▸ hk
  rw [List.getElem?_eq_getElem hp] at h
  have eq := Option.some.inj h
  simp only [markOf,rulesOf,List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hp,
    Option.map_some,Option.getD_some,← eq]
  exact List.getElem_mem hp

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {P : Idx → Vec K} {i j : Idx}
    {T : Twins P i j} {H : T.Pairing}

theorem accepted_sound (hc : Reduction.Compatible H)
    (hf : T.left.m.free = true) (hd : T.right.m.free = false) {k : Nat}
    (hk : k < rows.length) (he : markOf k = left T)
    (h : accepted (right T) k H.sigma = true) :
    ∃ e ∈ fd, e.Valid H := by
  have hm := rule_mem k hk
  unfold accepted at h
  rw [he] at h hm
  have hn := blocked_false hc hd (rs:=rulesOf k) (rules _ hm T.left.allowed.2.2)
  have ok := (Bool.or_eq_true_iff.mp h).resolve_left (by rw [hn]; decide)
  obtain ⟨e,he,ht⟩ := List.any_eq_true.mp ok
  exact ⟨e,he,approved hc hf hd ht⟩

end Circles.Space.Retained.FD.Sym
end

-- globalGroups.lean
section
/- SPDX-License-Identifier: MIT
Generated by global_live.py.
-/

namespace Circles.Space.Retained.FD.Sym
abbrev Group := Frame × List (List Nat)

def tables : List (List Group) := [
  [((1,0,2,[3,4,5,6]),[[0,3,4,5,2,1,6],[0,3,4,6,2,1,5],[0,3,5,4,2,1,6],[0,3,5,6,2,1,4],[0,3,6,4,2,1,5],[0,3,6,5,2,1,4],[0,4,3,5,2,1,6],[0,4,3,6,2,1,5],[0,4,5,3,2,1,6],[0,4,5,6,2,1,3],[0,4,6,3,2,1,5],[0,4,6,5,2,1,3],[0,5,3,4,2,1,6],[0,5,3,6,2,1,4],[0,5,4,3,2,1,6],[0,5,4,6,2,1,3],[0,5,6,3,2,1,4],[0,5,6,4,2,1,3],[0,6,3,4,2,1,5],[0,6,3,5,2,1,4],[0,6,4,3,2,1,5],[0,6,4,5,2,1,3],[0,6,5,3,2,1,4],[0,6,5,4,2,1,3]]),
   ((2,0,1,[3,4,5,6]),[[0,3,4,5,1,2,6],[0,3,4,6,1,2,5],[0,3,5,4,1,2,6],[0,3,5,6,1,2,4],[0,3,6,4,1,2,5],[0,3,6,5,1,2,4],[0,4,3,5,1,2,6],[0,4,3,6,1,2,5],[0,4,5,3,1,2,6],[0,4,5,6,1,2,3],[0,4,6,3,1,2,5],[0,4,6,5,1,2,3],[0,5,3,4,1,2,6],[0,5,3,6,1,2,4],[0,5,4,3,1,2,6],[0,5,4,6,1,2,3],[0,5,6,3,1,2,4],[0,5,6,4,1,2,3],[0,6,3,4,1,2,5],[0,6,3,5,1,2,4],[0,6,4,3,1,2,5],[0,6,4,5,1,2,3],[0,6,5,3,1,2,4],[0,6,5,4,1,2,3]]),
   ((0,1,2,[3,4,5,6]),[[1,3,4,5,2,0,6],[1,3,4,6,2,0,5],[1,3,5,4,2,0,6],[1,3,5,6,2,0,4],[1,3,6,4,2,0,5],[1,3,6,5,2,0,4],[1,4,3,5,2,0,6],[1,4,3,6,2,0,5],[1,4,5,3,2,0,6],[1,4,5,6,2,0,3],[1,4,6,3,2,0,5],[1,4,6,5,2,0,3],[1,5,3,4,2,0,6],[1,5,3,6,2,0,4],[1,5,4,3,2,0,6],[1,5,4,6,2,0,3],[1,5,6,3,2,0,4],[1,5,6,4,2,0,3],[1,6,3,4,2,0,5],[1,6,3,5,2,0,4],[1,6,4,3,2,0,5],[1,6,4,5,2,0,3],[1,6,5,3,2,0,4],[1,6,5,4,2,0,3]]),
   ((2,1,0,[3,4,5,6]),[[1,3,4,5,0,2,6],[1,3,4,6,0,2,5],[1,3,5,4,0,2,6],[1,3,5,6,0,2,4],[1,3,6,4,0,2,5],[1,3,6,5,0,2,4],[1,4,3,5,0,2,6],[1,4,3,6,0,2,5],[1,4,5,3,0,2,6],[1,4,5,6,0,2,3],[1,4,6,3,0,2,5],[1,4,6,5,0,2,3],[1,5,3,4,0,2,6],[1,5,3,6,0,2,4],[1,5,4,3,0,2,6],[1,5,4,6,0,2,3],[1,5,6,3,0,2,4],[1,5,6,4,0,2,3],[1,6,3,4,0,2,5],[1,6,3,5,0,2,4],[1,6,4,3,0,2,5],[1,6,4,5,0,2,3],[1,6,5,3,0,2,4],[1,6,5,4,0,2,3]]),
   ((0,2,1,[3,4,5,6]),[[2,3,4,5,1,0,6],[2,3,4,6,1,0,5],[2,3,5,4,1,0,6],[2,3,5,6,1,0,4],[2,3,6,4,1,0,5],[2,3,6,5,1,0,4],[2,4,3,5,1,0,6],[2,4,3,6,1,0,5],[2,4,5,3,1,0,6],[2,4,5,6,1,0,3],[2,4,6,3,1,0,5],[2,4,6,5,1,0,3],[2,5,3,4,1,0,6],[2,5,3,6,1,0,4],[2,5,4,3,1,0,6],[2,5,4,6,1,0,3],[2,5,6,3,1,0,4],[2,5,6,4,1,0,3],[2,6,3,4,1,0,5],[2,6,3,5,1,0,4],[2,6,4,3,1,0,5],[2,6,4,5,1,0,3],[2,6,5,3,1,0,4],[2,6,5,4,1,0,3]]),
   ((1,2,0,[3,4,5,6]),[[2,3,4,5,0,1,6],[2,3,4,6,0,1,5],[2,3,5,4,0,1,6],[2,3,5,6,0,1,4],[2,3,6,4,0,1,5],[2,3,6,5,0,1,4],[2,4,3,5,0,1,6],[2,4,3,6,0,1,5],[2,4,5,3,0,1,6],[2,4,5,6,0,1,3],[2,4,6,3,0,1,5],[2,4,6,5,0,1,3],[2,5,3,4,0,1,6],[2,5,3,6,0,1,4],[2,5,4,3,0,1,6],[2,5,4,6,0,1,3],[2,5,6,3,0,1,4],[2,5,6,4,0,1,3],[2,6,3,4,0,1,5],[2,6,3,5,0,1,4],[2,6,4,3,0,1,5],[2,6,4,5,0,1,3],[2,6,5,3,0,1,4],[2,6,5,4,0,1,3]])],
  [((0,1,2,[3,4,5]),[[0,3,2,1,4,5],[0,3,2,1,5,4],[0,4,2,1,3,5],[0,4,2,1,5,3],[0,5,2,1,3,4],[0,5,2,1,4,3]]),
   ((0,1,3,[2,4,5]),[[0,2,3,1,4,5],[0,2,3,1,5,4],[0,4,3,1,2,5],[0,4,3,1,5,2],[0,5,3,1,2,4],[0,5,3,1,4,2]]),
   ((0,1,4,[2,3,5]),[[0,2,4,1,3,5],[0,2,4,1,5,3],[0,3,4,1,2,5],[0,3,4,1,5,2],[0,5,4,1,2,3],[0,5,4,1,3,2]]),
   ((0,1,5,[2,3,4]),[[0,2,5,1,3,4],[0,2,5,1,4,3],[0,3,5,1,2,4],[0,3,5,1,4,2],[0,4,5,1,2,3],[0,4,5,1,3,2]]),
   ((0,2,1,[3,4,5]),[[0,3,1,2,4,5],[0,3,1,2,5,4],[0,4,1,2,3,5],[0,4,1,2,5,3],[0,5,1,2,3,4],[0,5,1,2,4,3]]),
   ((0,2,3,[1,4,5]),[[0,1,3,2,4,5],[0,1,3,2,5,4],[0,4,3,2,1,5],[0,4,3,2,5,1],[0,5,3,2,1,4],[0,5,3,2,4,1]]),
   ((0,2,4,[1,3,5]),[[0,1,4,2,3,5],[0,1,4,2,5,3],[0,3,4,2,1,5],[0,3,4,2,5,1],[0,5,4,2,1,3],[0,5,4,2,3,1]]),
   ((0,2,5,[1,3,4]),[[0,1,5,2,3,4],[0,1,5,2,4,3],[0,3,5,2,1,4],[0,3,5,2,4,1],[0,4,5,2,1,3],[0,4,5,2,3,1]]),
   ((0,3,1,[2,4,5]),[[0,2,1,3,4,5],[0,2,1,3,5,4],[0,4,1,3,2,5],[0,4,1,3,5,2],[0,5,1,3,2,4],[0,5,1,3,4,2]]),
   ((0,3,2,[1,4,5]),[[0,1,2,3,4,5],[0,1,2,3,5,4],[0,4,2,3,1,5],[0,4,2,3,5,1],[0,5,2,3,1,4],[0,5,2,3,4,1]]),
   ((0,3,4,[1,2,5]),[[0,1,4,3,2,5],[0,1,4,3,5,2],[0,2,4,3,1,5],[0,2,4,3,5,1],[0,5,4,3,1,2],[0,5,4,3,2,1]]),
   ((0,3,5,[1,2,4]),[[0,1,5,3,2,4],[0,1,5,3,4,2],[0,2,5,3,1,4],[0,2,5,3,4,1],[0,4,5,3,1,2],[0,4,5,3,2,1]]),
   ((0,4,1,[2,3,5]),[[0,2,1,4,3,5],[0,2,1,4,5,3],[0,3,1,4,2,5],[0,3,1,4,5,2],[0,5,1,4,2,3],[0,5,1,4,3,2]]),
   ((0,4,2,[1,3,5]),[[0,1,2,4,3,5],[0,1,2,4,5,3],[0,3,2,4,1,5],[0,3,2,4,5,1],[0,5,2,4,1,3],[0,5,2,4,3,1]]),
   ((0,4,3,[1,2,5]),[[0,1,3,4,2,5],[0,1,3,4,5,2],[0,2,3,4,1,5],[0,2,3,4,5,1],[0,5,3,4,1,2],[0,5,3,4,2,1]]),
   ((0,4,5,[1,2,3]),[[0,1,5,4,2,3],[0,1,5,4,3,2],[0,2,5,4,1,3],[0,2,5,4,3,1],[0,3,5,4,1,2],[0,3,5,4,2,1]]),
   ((0,5,1,[2,3,4]),[[0,2,1,5,3,4],[0,2,1,5,4,3],[0,3,1,5,2,4],[0,3,1,5,4,2],[0,4,1,5,2,3],[0,4,1,5,3,2]]),
   ((0,5,2,[1,3,4]),[[0,1,2,5,3,4],[0,1,2,5,4,3],[0,3,2,5,1,4],[0,3,2,5,4,1],[0,4,2,5,1,3],[0,4,2,5,3,1]]),
   ((0,5,3,[1,2,4]),[[0,1,3,5,2,4],[0,1,3,5,4,2],[0,2,3,5,1,4],[0,2,3,5,4,1],[0,4,3,5,1,2],[0,4,3,5,2,1]]),
   ((0,5,4,[1,2,3]),[[0,1,4,5,2,3],[0,1,4,5,3,2],[0,2,4,5,1,3],[0,2,4,5,3,1],[0,3,4,5,1,2],[0,3,4,5,2,1]])],
  [((1,0,2,[3,4,5,6]),[[0,2,3,4,1,5,6],[0,2,3,4,1,6,5],[0,2,3,5,1,4,6],[0,2,3,5,1,6,4],[0,2,3,6,1,4,5],[0,2,3,6,1,5,4],[0,2,4,3,1,5,6],[0,2,4,3,1,6,5],[0,2,4,5,1,3,6],[0,2,4,5,1,6,3],[0,2,4,6,1,3,5],[0,2,4,6,1,5,3],[0,2,5,3,1,4,6],[0,2,5,3,1,6,4],[0,2,5,4,1,3,6],[0,2,5,4,1,6,3],[0,2,5,6,1,3,4],[0,2,5,6,1,4,3],[0,2,6,3,1,4,5],[0,2,6,3,1,5,4],[0,2,6,4,1,3,5],[0,2,6,4,1,5,3],[0,2,6,5,1,3,4],[0,2,6,5,1,4,3]]),
   ((2,0,1,[3,4,5,6]),[[0,1,3,4,2,5,6],[0,1,3,4,2,6,5],[0,1,3,5,2,4,6],[0,1,3,5,2,6,4],[0,1,3,6,2,4,5],[0,1,3,6,2,5,4],[0,1,4,3,2,5,6],[0,1,4,3,2,6,5],[0,1,4,5,2,3,6],[0,1,4,5,2,6,3],[0,1,4,6,2,3,5],[0,1,4,6,2,5,3],[0,1,5,3,2,4,6],[0,1,5,3,2,6,4],[0,1,5,4,2,3,6],[0,1,5,4,2,6,3],[0,1,5,6,2,3,4],[0,1,5,6,2,4,3],[0,1,6,3,2,4,5],[0,1,6,3,2,5,4],[0,1,6,4,2,3,5],[0,1,6,4,2,5,3],[0,1,6,5,2,3,4],[0,1,6,5,2,4,3]]),
   ((0,1,2,[3,4,5,6]),[[1,2,3,4,0,5,6],[1,2,3,4,0,6,5],[1,2,3,5,0,4,6],[1,2,3,5,0,6,4],[1,2,3,6,0,4,5],[1,2,3,6,0,5,4],[1,2,4,3,0,5,6],[1,2,4,3,0,6,5],[1,2,4,5,0,3,6],[1,2,4,5,0,6,3],[1,2,4,6,0,3,5],[1,2,4,6,0,5,3],[1,2,5,3,0,4,6],[1,2,5,3,0,6,4],[1,2,5,4,0,3,6],[1,2,5,4,0,6,3],[1,2,5,6,0,3,4],[1,2,5,6,0,4,3],[1,2,6,3,0,4,5],[1,2,6,3,0,5,4],[1,2,6,4,0,3,5],[1,2,6,4,0,5,3],[1,2,6,5,0,3,4],[1,2,6,5,0,4,3]]),
   ((2,1,0,[3,4,5,6]),[[1,0,3,4,2,5,6],[1,0,3,4,2,6,5],[1,0,3,5,2,4,6],[1,0,3,5,2,6,4],[1,0,3,6,2,4,5],[1,0,3,6,2,5,4],[1,0,4,3,2,5,6],[1,0,4,3,2,6,5],[1,0,4,5,2,3,6],[1,0,4,5,2,6,3],[1,0,4,6,2,3,5],[1,0,4,6,2,5,3],[1,0,5,3,2,4,6],[1,0,5,3,2,6,4],[1,0,5,4,2,3,6],[1,0,5,4,2,6,3],[1,0,5,6,2,3,4],[1,0,5,6,2,4,3],[1,0,6,3,2,4,5],[1,0,6,3,2,5,4],[1,0,6,4,2,3,5],[1,0,6,4,2,5,3],[1,0,6,5,2,3,4],[1,0,6,5,2,4,3]]),
   ((0,2,1,[3,4,5,6]),[[2,1,3,4,0,5,6],[2,1,3,4,0,6,5],[2,1,3,5,0,4,6],[2,1,3,5,0,6,4],[2,1,3,6,0,4,5],[2,1,3,6,0,5,4],[2,1,4,3,0,5,6],[2,1,4,3,0,6,5],[2,1,4,5,0,3,6],[2,1,4,5,0,6,3],[2,1,4,6,0,3,5],[2,1,4,6,0,5,3],[2,1,5,3,0,4,6],[2,1,5,3,0,6,4],[2,1,5,4,0,3,6],[2,1,5,4,0,6,3],[2,1,5,6,0,3,4],[2,1,5,6,0,4,3],[2,1,6,3,0,4,5],[2,1,6,3,0,5,4],[2,1,6,4,0,3,5],[2,1,6,4,0,5,3],[2,1,6,5,0,3,4],[2,1,6,5,0,4,3]]),
   ((1,2,0,[3,4,5,6]),[[2,0,3,4,1,5,6],[2,0,3,4,1,6,5],[2,0,3,5,1,4,6],[2,0,3,5,1,6,4],[2,0,3,6,1,4,5],[2,0,3,6,1,5,4],[2,0,4,3,1,5,6],[2,0,4,3,1,6,5],[2,0,4,5,1,3,6],[2,0,4,5,1,6,3],[2,0,4,6,1,3,5],[2,0,4,6,1,5,3],[2,0,5,3,1,4,6],[2,0,5,3,1,6,4],[2,0,5,4,1,3,6],[2,0,5,4,1,6,3],[2,0,5,6,1,3,4],[2,0,5,6,1,4,3],[2,0,6,3,1,4,5],[2,0,6,3,1,5,4],[2,0,6,4,1,3,5],[2,0,6,4,1,5,3],[2,0,6,5,1,3,4],[2,0,6,5,1,4,3]])],
  [((0,1,2,[3,4,5]),[[0,2,3,4,1,5],[0,2,3,5,1,4],[0,2,4,3,1,5],[0,2,4,5,1,3],[0,2,5,3,1,4],[0,2,5,4,1,3]]),
   ((0,1,3,[2,4,5]),[[0,3,2,4,1,5],[0,3,2,5,1,4],[0,3,4,2,1,5],[0,3,4,5,1,2],[0,3,5,2,1,4],[0,3,5,4,1,2]]),
   ((0,1,4,[2,3,5]),[[0,4,2,3,1,5],[0,4,2,5,1,3],[0,4,3,2,1,5],[0,4,3,5,1,2],[0,4,5,2,1,3],[0,4,5,3,1,2]]),
   ((0,1,5,[2,3,4]),[[0,5,2,3,1,4],[0,5,2,4,1,3],[0,5,3,2,1,4],[0,5,3,4,1,2],[0,5,4,2,1,3],[0,5,4,3,1,2]]),
   ((0,2,1,[3,4,5]),[[0,1,3,4,2,5],[0,1,3,5,2,4],[0,1,4,3,2,5],[0,1,4,5,2,3],[0,1,5,3,2,4],[0,1,5,4,2,3]]),
   ((0,2,3,[1,4,5]),[[0,3,1,4,2,5],[0,3,1,5,2,4],[0,3,4,1,2,5],[0,3,4,5,2,1],[0,3,5,1,2,4],[0,3,5,4,2,1]]),
   ((0,2,4,[1,3,5]),[[0,4,1,3,2,5],[0,4,1,5,2,3],[0,4,3,1,2,5],[0,4,3,5,2,1],[0,4,5,1,2,3],[0,4,5,3,2,1]]),
   ((0,2,5,[1,3,4]),[[0,5,1,3,2,4],[0,5,1,4,2,3],[0,5,3,1,2,4],[0,5,3,4,2,1],[0,5,4,1,2,3],[0,5,4,3,2,1]]),
   ((0,3,1,[2,4,5]),[[0,1,2,4,3,5],[0,1,2,5,3,4],[0,1,4,2,3,5],[0,1,4,5,3,2],[0,1,5,2,3,4],[0,1,5,4,3,2]]),
   ((0,3,2,[1,4,5]),[[0,2,1,4,3,5],[0,2,1,5,3,4],[0,2,4,1,3,5],[0,2,4,5,3,1],[0,2,5,1,3,4],[0,2,5,4,3,1]]),
   ((0,3,4,[1,2,5]),[[0,4,1,2,3,5],[0,4,1,5,3,2],[0,4,2,1,3,5],[0,4,2,5,3,1],[0,4,5,1,3,2],[0,4,5,2,3,1]]),
   ((0,3,5,[1,2,4]),[[0,5,1,2,3,4],[0,5,1,4,3,2],[0,5,2,1,3,4],[0,5,2,4,3,1],[0,5,4,1,3,2],[0,5,4,2,3,1]]),
   ((0,4,1,[2,3,5]),[[0,1,2,3,4,5],[0,1,2,5,4,3],[0,1,3,2,4,5],[0,1,3,5,4,2],[0,1,5,2,4,3],[0,1,5,3,4,2]]),
   ((0,4,2,[1,3,5]),[[0,2,1,3,4,5],[0,2,1,5,4,3],[0,2,3,1,4,5],[0,2,3,5,4,1],[0,2,5,1,4,3],[0,2,5,3,4,1]]),
   ((0,4,3,[1,2,5]),[[0,3,1,2,4,5],[0,3,1,5,4,2],[0,3,2,1,4,5],[0,3,2,5,4,1],[0,3,5,1,4,2],[0,3,5,2,4,1]]),
   ((0,4,5,[1,2,3]),[[0,5,1,2,4,3],[0,5,1,3,4,2],[0,5,2,1,4,3],[0,5,2,3,4,1],[0,5,3,1,4,2],[0,5,3,2,4,1]]),
   ((0,5,1,[2,3,4]),[[0,1,2,3,5,4],[0,1,2,4,5,3],[0,1,3,2,5,4],[0,1,3,4,5,2],[0,1,4,2,5,3],[0,1,4,3,5,2]]),
   ((0,5,2,[1,3,4]),[[0,2,1,3,5,4],[0,2,1,4,5,3],[0,2,3,1,5,4],[0,2,3,4,5,1],[0,2,4,1,5,3],[0,2,4,3,5,1]]),
   ((0,5,3,[1,2,4]),[[0,3,1,2,5,4],[0,3,1,4,5,2],[0,3,2,1,5,4],[0,3,2,4,5,1],[0,3,4,1,5,2],[0,3,4,2,5,1]]),
   ((0,5,4,[1,2,3]),[[0,4,1,2,5,3],[0,4,1,3,5,2],[0,4,2,1,5,3],[0,4,2,3,5,1],[0,4,3,1,5,2],[0,4,3,2,5,1]])],
  [((6,5,7,[0,1,2,3,4]),[[0,1,2,6,3,4,5,7],[0,1,2,6,4,3,5,7],[0,1,3,6,2,4,5,7],[0,1,3,6,4,2,5,7],[0,1,4,6,2,3,5,7],[0,1,4,6,3,2,5,7],[0,2,1,6,3,4,5,7],[0,2,1,6,4,3,5,7],[0,2,3,6,1,4,5,7],[0,2,3,6,4,1,5,7],[0,2,4,6,1,3,5,7],[0,2,4,6,3,1,5,7],[0,3,1,6,2,4,5,7],[0,3,1,6,4,2,5,7],[0,3,2,6,1,4,5,7],[0,3,2,6,4,1,5,7],[0,3,4,6,1,2,5,7],[0,3,4,6,2,1,5,7],[0,4,1,6,2,3,5,7],[0,4,1,6,3,2,5,7],[0,4,2,6,1,3,5,7],[0,4,2,6,3,1,5,7],[0,4,3,6,1,2,5,7],[0,4,3,6,2,1,5,7],[1,0,2,6,3,4,5,7],[1,0,2,6,4,3,5,7],[1,0,3,6,2,4,5,7],[1,0,3,6,4,2,5,7],[1,0,4,6,2,3,5,7],[1,0,4,6,3,2,5,7],[1,2,0,6,3,4,5,7],[1,2,0,6,4,3,5,7],[1,2,3,6,0,4,5,7],[1,2,3,6,4,0,5,7],[1,2,4,6,0,3,5,7],[1,2,4,6,3,0,5,7],[1,3,0,6,2,4,5,7],[1,3,0,6,4,2,5,7],[1,3,2,6,0,4,5,7],[1,3,2,6,4,0,5,7],[1,3,4,6,0,2,5,7],[1,3,4,6,2,0,5,7],[1,4,0,6,2,3,5,7],[1,4,0,6,3,2,5,7],[1,4,2,6,0,3,5,7],[1,4,2,6,3,0,5,7],[1,4,3,6,0,2,5,7],[1,4,3,6,2,0,5,7],[2,0,1,6,3,4,5,7],[2,0,1,6,4,3,5,7],[2,0,3,6,1,4,5,7],[2,0,3,6,4,1,5,7],[2,0,4,6,1,3,5,7],[2,0,4,6,3,1,5,7],[2,1,0,6,3,4,5,7],[2,1,0,6,4,3,5,7],[2,1,3,6,0,4,5,7],[2,1,3,6,4,0,5,7],[2,1,4,6,0,3,5,7],[2,1,4,6,3,0,5,7],[2,3,0,6,1,4,5,7],[2,3,0,6,4,1,5,7],[2,3,1,6,0,4,5,7],[2,3,1,6,4,0,5,7],[2,3,4,6,0,1,5,7],[2,3,4,6,1,0,5,7],[2,4,0,6,1,3,5,7],[2,4,0,6,3,1,5,7],[2,4,1,6,0,3,5,7],[2,4,1,6,3,0,5,7],[2,4,3,6,0,1,5,7],[2,4,3,6,1,0,5,7],[3,0,1,6,2,4,5,7],[3,0,1,6,4,2,5,7],[3,0,2,6,1,4,5,7],[3,0,2,6,4,1,5,7],[3,0,4,6,1,2,5,7],[3,0,4,6,2,1,5,7],[3,1,0,6,2,4,5,7],[3,1,0,6,4,2,5,7],[3,1,2,6,0,4,5,7],[3,1,2,6,4,0,5,7],[3,1,4,6,0,2,5,7],[3,1,4,6,2,0,5,7],[3,2,0,6,1,4,5,7],[3,2,0,6,4,1,5,7],[3,2,1,6,0,4,5,7],[3,2,1,6,4,0,5,7],[3,2,4,6,0,1,5,7],[3,2,4,6,1,0,5,7],[3,4,0,6,1,2,5,7],[3,4,0,6,2,1,5,7],[3,4,1,6,0,2,5,7],[3,4,1,6,2,0,5,7],[3,4,2,6,0,1,5,7],[3,4,2,6,1,0,5,7],[4,0,1,6,2,3,5,7],[4,0,1,6,3,2,5,7],[4,0,2,6,1,3,5,7],[4,0,2,6,3,1,5,7],[4,0,3,6,1,2,5,7],[4,0,3,6,2,1,5,7],[4,1,0,6,2,3,5,7],[4,1,0,6,3,2,5,7],[4,1,2,6,0,3,5,7],[4,1,2,6,3,0,5,7],[4,1,3,6,0,2,5,7],[4,1,3,6,2,0,5,7],[4,2,0,6,1,3,5,7],[4,2,0,6,3,1,5,7],[4,2,1,6,0,3,5,7],[4,2,1,6,3,0,5,7],[4,2,3,6,0,1,5,7],[4,2,3,6,1,0,5,7],[4,3,0,6,1,2,5,7],[4,3,0,6,2,1,5,7],[4,3,1,6,0,2,5,7],[4,3,1,6,2,0,5,7],[4,3,2,6,0,1,5,7],[4,3,2,6,1,0,5,7]]),
   ((7,5,6,[0,1,2,3,4]),[[0,1,2,7,3,4,5,6],[0,1,2,7,4,3,5,6],[0,1,3,7,2,4,5,6],[0,1,3,7,4,2,5,6],[0,1,4,7,2,3,5,6],[0,1,4,7,3,2,5,6],[0,2,1,7,3,4,5,6],[0,2,1,7,4,3,5,6],[0,2,3,7,1,4,5,6],[0,2,3,7,4,1,5,6],[0,2,4,7,1,3,5,6],[0,2,4,7,3,1,5,6],[0,3,1,7,2,4,5,6],[0,3,1,7,4,2,5,6],[0,3,2,7,1,4,5,6],[0,3,2,7,4,1,5,6],[0,3,4,7,1,2,5,6],[0,3,4,7,2,1,5,6],[0,4,1,7,2,3,5,6],[0,4,1,7,3,2,5,6],[0,4,2,7,1,3,5,6],[0,4,2,7,3,1,5,6],[0,4,3,7,1,2,5,6],[0,4,3,7,2,1,5,6],[1,0,2,7,3,4,5,6],[1,0,2,7,4,3,5,6],[1,0,3,7,2,4,5,6],[1,0,3,7,4,2,5,6],[1,0,4,7,2,3,5,6],[1,0,4,7,3,2,5,6],[1,2,0,7,3,4,5,6],[1,2,0,7,4,3,5,6],[1,2,3,7,0,4,5,6],[1,2,3,7,4,0,5,6],[1,2,4,7,0,3,5,6],[1,2,4,7,3,0,5,6],[1,3,0,7,2,4,5,6],[1,3,0,7,4,2,5,6],[1,3,2,7,0,4,5,6],[1,3,2,7,4,0,5,6],[1,3,4,7,0,2,5,6],[1,3,4,7,2,0,5,6],[1,4,0,7,2,3,5,6],[1,4,0,7,3,2,5,6],[1,4,2,7,0,3,5,6],[1,4,2,7,3,0,5,6],[1,4,3,7,0,2,5,6],[1,4,3,7,2,0,5,6],[2,0,1,7,3,4,5,6],[2,0,1,7,4,3,5,6],[2,0,3,7,1,4,5,6],[2,0,3,7,4,1,5,6],[2,0,4,7,1,3,5,6],[2,0,4,7,3,1,5,6],[2,1,0,7,3,4,5,6],[2,1,0,7,4,3,5,6],[2,1,3,7,0,4,5,6],[2,1,3,7,4,0,5,6],[2,1,4,7,0,3,5,6],[2,1,4,7,3,0,5,6],[2,3,0,7,1,4,5,6],[2,3,0,7,4,1,5,6],[2,3,1,7,0,4,5,6],[2,3,1,7,4,0,5,6],[2,3,4,7,0,1,5,6],[2,3,4,7,1,0,5,6],[2,4,0,7,1,3,5,6],[2,4,0,7,3,1,5,6],[2,4,1,7,0,3,5,6],[2,4,1,7,3,0,5,6],[2,4,3,7,0,1,5,6],[2,4,3,7,1,0,5,6],[3,0,1,7,2,4,5,6],[3,0,1,7,4,2,5,6],[3,0,2,7,1,4,5,6],[3,0,2,7,4,1,5,6],[3,0,4,7,1,2,5,6],[3,0,4,7,2,1,5,6],[3,1,0,7,2,4,5,6],[3,1,0,7,4,2,5,6],[3,1,2,7,0,4,5,6],[3,1,2,7,4,0,5,6],[3,1,4,7,0,2,5,6],[3,1,4,7,2,0,5,6],[3,2,0,7,1,4,5,6],[3,2,0,7,4,1,5,6],[3,2,1,7,0,4,5,6],[3,2,1,7,4,0,5,6],[3,2,4,7,0,1,5,6],[3,2,4,7,1,0,5,6],[3,4,0,7,1,2,5,6],[3,4,0,7,2,1,5,6],[3,4,1,7,0,2,5,6],[3,4,1,7,2,0,5,6],[3,4,2,7,0,1,5,6],[3,4,2,7,1,0,5,6],[4,0,1,7,2,3,5,6],[4,0,1,7,3,2,5,6],[4,0,2,7,1,3,5,6],[4,0,2,7,3,1,5,6],[4,0,3,7,1,2,5,6],[4,0,3,7,2,1,5,6],[4,1,0,7,2,3,5,6],[4,1,0,7,3,2,5,6],[4,1,2,7,0,3,5,6],[4,1,2,7,3,0,5,6],[4,1,3,7,0,2,5,6],[4,1,3,7,2,0,5,6],[4,2,0,7,1,3,5,6],[4,2,0,7,3,1,5,6],[4,2,1,7,0,3,5,6],[4,2,1,7,3,0,5,6],[4,2,3,7,0,1,5,6],[4,2,3,7,1,0,5,6],[4,3,0,7,1,2,5,6],[4,3,0,7,2,1,5,6],[4,3,1,7,0,2,5,6],[4,3,1,7,2,0,5,6],[4,3,2,7,0,1,5,6],[4,3,2,7,1,0,5,6]]),
   ((5,6,7,[0,1,2,3,4]),[[0,1,2,5,3,4,6,7],[0,1,2,5,4,3,6,7],[0,1,3,5,2,4,6,7],[0,1,3,5,4,2,6,7],[0,1,4,5,2,3,6,7],[0,1,4,5,3,2,6,7],[0,2,1,5,3,4,6,7],[0,2,1,5,4,3,6,7],[0,2,3,5,1,4,6,7],[0,2,3,5,4,1,6,7],[0,2,4,5,1,3,6,7],[0,2,4,5,3,1,6,7],[0,3,1,5,2,4,6,7],[0,3,1,5,4,2,6,7],[0,3,2,5,1,4,6,7],[0,3,2,5,4,1,6,7],[0,3,4,5,1,2,6,7],[0,3,4,5,2,1,6,7],[0,4,1,5,2,3,6,7],[0,4,1,5,3,2,6,7],[0,4,2,5,1,3,6,7],[0,4,2,5,3,1,6,7],[0,4,3,5,1,2,6,7],[0,4,3,5,2,1,6,7],[1,0,2,5,3,4,6,7],[1,0,2,5,4,3,6,7],[1,0,3,5,2,4,6,7],[1,0,3,5,4,2,6,7],[1,0,4,5,2,3,6,7],[1,0,4,5,3,2,6,7],[1,2,0,5,3,4,6,7],[1,2,0,5,4,3,6,7],[1,2,3,5,0,4,6,7],[1,2,3,5,4,0,6,7],[1,2,4,5,0,3,6,7],[1,2,4,5,3,0,6,7],[1,3,0,5,2,4,6,7],[1,3,0,5,4,2,6,7],[1,3,2,5,0,4,6,7],[1,3,2,5,4,0,6,7],[1,3,4,5,0,2,6,7],[1,3,4,5,2,0,6,7],[1,4,0,5,2,3,6,7],[1,4,0,5,3,2,6,7],[1,4,2,5,0,3,6,7],[1,4,2,5,3,0,6,7],[1,4,3,5,0,2,6,7],[1,4,3,5,2,0,6,7],[2,0,1,5,3,4,6,7],[2,0,1,5,4,3,6,7],[2,0,3,5,1,4,6,7],[2,0,3,5,4,1,6,7],[2,0,4,5,1,3,6,7],[2,0,4,5,3,1,6,7],[2,1,0,5,3,4,6,7],[2,1,0,5,4,3,6,7],[2,1,3,5,0,4,6,7],[2,1,3,5,4,0,6,7],[2,1,4,5,0,3,6,7],[2,1,4,5,3,0,6,7],[2,3,0,5,1,4,6,7],[2,3,0,5,4,1,6,7],[2,3,1,5,0,4,6,7],[2,3,1,5,4,0,6,7],[2,3,4,5,0,1,6,7],[2,3,4,5,1,0,6,7],[2,4,0,5,1,3,6,7],[2,4,0,5,3,1,6,7],[2,4,1,5,0,3,6,7],[2,4,1,5,3,0,6,7],[2,4,3,5,0,1,6,7],[2,4,3,5,1,0,6,7],[3,0,1,5,2,4,6,7],[3,0,1,5,4,2,6,7],[3,0,2,5,1,4,6,7],[3,0,2,5,4,1,6,7],[3,0,4,5,1,2,6,7],[3,0,4,5,2,1,6,7],[3,1,0,5,2,4,6,7],[3,1,0,5,4,2,6,7],[3,1,2,5,0,4,6,7],[3,1,2,5,4,0,6,7],[3,1,4,5,0,2,6,7],[3,1,4,5,2,0,6,7],[3,2,0,5,1,4,6,7],[3,2,0,5,4,1,6,7],[3,2,1,5,0,4,6,7],[3,2,1,5,4,0,6,7],[3,2,4,5,0,1,6,7],[3,2,4,5,1,0,6,7],[3,4,0,5,1,2,6,7],[3,4,0,5,2,1,6,7],[3,4,1,5,0,2,6,7],[3,4,1,5,2,0,6,7],[3,4,2,5,0,1,6,7],[3,4,2,5,1,0,6,7],[4,0,1,5,2,3,6,7],[4,0,1,5,3,2,6,7],[4,0,2,5,1,3,6,7],[4,0,2,5,3,1,6,7],[4,0,3,5,1,2,6,7],[4,0,3,5,2,1,6,7],[4,1,0,5,2,3,6,7],[4,1,0,5,3,2,6,7],[4,1,2,5,0,3,6,7],[4,1,2,5,3,0,6,7],[4,1,3,5,0,2,6,7],[4,1,3,5,2,0,6,7],[4,2,0,5,1,3,6,7],[4,2,0,5,3,1,6,7],[4,2,1,5,0,3,6,7],[4,2,1,5,3,0,6,7],[4,2,3,5,0,1,6,7],[4,2,3,5,1,0,6,7],[4,3,0,5,1,2,6,7],[4,3,0,5,2,1,6,7],[4,3,1,5,0,2,6,7],[4,3,1,5,2,0,6,7],[4,3,2,5,0,1,6,7],[4,3,2,5,1,0,6,7]]),
   ((7,6,5,[0,1,2,3,4]),[[0,1,2,7,3,4,6,5],[0,1,2,7,4,3,6,5],[0,1,3,7,2,4,6,5],[0,1,3,7,4,2,6,5],[0,1,4,7,2,3,6,5],[0,1,4,7,3,2,6,5],[0,2,1,7,3,4,6,5],[0,2,1,7,4,3,6,5],[0,2,3,7,1,4,6,5],[0,2,3,7,4,1,6,5],[0,2,4,7,1,3,6,5],[0,2,4,7,3,1,6,5],[0,3,1,7,2,4,6,5],[0,3,1,7,4,2,6,5],[0,3,2,7,1,4,6,5],[0,3,2,7,4,1,6,5],[0,3,4,7,1,2,6,5],[0,3,4,7,2,1,6,5],[0,4,1,7,2,3,6,5],[0,4,1,7,3,2,6,5],[0,4,2,7,1,3,6,5],[0,4,2,7,3,1,6,5],[0,4,3,7,1,2,6,5],[0,4,3,7,2,1,6,5],[1,0,2,7,3,4,6,5],[1,0,2,7,4,3,6,5],[1,0,3,7,2,4,6,5],[1,0,3,7,4,2,6,5],[1,0,4,7,2,3,6,5],[1,0,4,7,3,2,6,5],[1,2,0,7,3,4,6,5],[1,2,0,7,4,3,6,5],[1,2,3,7,0,4,6,5],[1,2,3,7,4,0,6,5],[1,2,4,7,0,3,6,5],[1,2,4,7,3,0,6,5],[1,3,0,7,2,4,6,5],[1,3,0,7,4,2,6,5],[1,3,2,7,0,4,6,5],[1,3,2,7,4,0,6,5],[1,3,4,7,0,2,6,5],[1,3,4,7,2,0,6,5],[1,4,0,7,2,3,6,5],[1,4,0,7,3,2,6,5],[1,4,2,7,0,3,6,5],[1,4,2,7,3,0,6,5],[1,4,3,7,0,2,6,5],[1,4,3,7,2,0,6,5],[2,0,1,7,3,4,6,5],[2,0,1,7,4,3,6,5],[2,0,3,7,1,4,6,5],[2,0,3,7,4,1,6,5],[2,0,4,7,1,3,6,5],[2,0,4,7,3,1,6,5],[2,1,0,7,3,4,6,5],[2,1,0,7,4,3,6,5],[2,1,3,7,0,4,6,5],[2,1,3,7,4,0,6,5],[2,1,4,7,0,3,6,5],[2,1,4,7,3,0,6,5],[2,3,0,7,1,4,6,5],[2,3,0,7,4,1,6,5],[2,3,1,7,0,4,6,5],[2,3,1,7,4,0,6,5],[2,3,4,7,0,1,6,5],[2,3,4,7,1,0,6,5],[2,4,0,7,1,3,6,5],[2,4,0,7,3,1,6,5],[2,4,1,7,0,3,6,5],[2,4,1,7,3,0,6,5],[2,4,3,7,0,1,6,5],[2,4,3,7,1,0,6,5],[3,0,1,7,2,4,6,5],[3,0,1,7,4,2,6,5],[3,0,2,7,1,4,6,5],[3,0,2,7,4,1,6,5],[3,0,4,7,1,2,6,5],[3,0,4,7,2,1,6,5],[3,1,0,7,2,4,6,5],[3,1,0,7,4,2,6,5],[3,1,2,7,0,4,6,5],[3,1,2,7,4,0,6,5],[3,1,4,7,0,2,6,5],[3,1,4,7,2,0,6,5],[3,2,0,7,1,4,6,5],[3,2,0,7,4,1,6,5],[3,2,1,7,0,4,6,5],[3,2,1,7,4,0,6,5],[3,2,4,7,0,1,6,5],[3,2,4,7,1,0,6,5],[3,4,0,7,1,2,6,5],[3,4,0,7,2,1,6,5],[3,4,1,7,0,2,6,5],[3,4,1,7,2,0,6,5],[3,4,2,7,0,1,6,5],[3,4,2,7,1,0,6,5],[4,0,1,7,2,3,6,5],[4,0,1,7,3,2,6,5],[4,0,2,7,1,3,6,5],[4,0,2,7,3,1,6,5],[4,0,3,7,1,2,6,5],[4,0,3,7,2,1,6,5],[4,1,0,7,2,3,6,5],[4,1,0,7,3,2,6,5],[4,1,2,7,0,3,6,5],[4,1,2,7,3,0,6,5],[4,1,3,7,0,2,6,5],[4,1,3,7,2,0,6,5],[4,2,0,7,1,3,6,5],[4,2,0,7,3,1,6,5],[4,2,1,7,0,3,6,5],[4,2,1,7,3,0,6,5],[4,2,3,7,0,1,6,5],[4,2,3,7,1,0,6,5],[4,3,0,7,1,2,6,5],[4,3,0,7,2,1,6,5],[4,3,1,7,0,2,6,5],[4,3,1,7,2,0,6,5],[4,3,2,7,0,1,6,5],[4,3,2,7,1,0,6,5]]),
   ((5,7,6,[0,1,2,3,4]),[[0,1,2,5,3,4,7,6],[0,1,2,5,4,3,7,6],[0,1,3,5,2,4,7,6],[0,1,3,5,4,2,7,6],[0,1,4,5,2,3,7,6],[0,1,4,5,3,2,7,6],[0,2,1,5,3,4,7,6],[0,2,1,5,4,3,7,6],[0,2,3,5,1,4,7,6],[0,2,3,5,4,1,7,6],[0,2,4,5,1,3,7,6],[0,2,4,5,3,1,7,6],[0,3,1,5,2,4,7,6],[0,3,1,5,4,2,7,6],[0,3,2,5,1,4,7,6],[0,3,2,5,4,1,7,6],[0,3,4,5,1,2,7,6],[0,3,4,5,2,1,7,6],[0,4,1,5,2,3,7,6],[0,4,1,5,3,2,7,6],[0,4,2,5,1,3,7,6],[0,4,2,5,3,1,7,6],[0,4,3,5,1,2,7,6],[0,4,3,5,2,1,7,6],[1,0,2,5,3,4,7,6],[1,0,2,5,4,3,7,6],[1,0,3,5,2,4,7,6],[1,0,3,5,4,2,7,6],[1,0,4,5,2,3,7,6],[1,0,4,5,3,2,7,6],[1,2,0,5,3,4,7,6],[1,2,0,5,4,3,7,6],[1,2,3,5,0,4,7,6],[1,2,3,5,4,0,7,6],[1,2,4,5,0,3,7,6],[1,2,4,5,3,0,7,6],[1,3,0,5,2,4,7,6],[1,3,0,5,4,2,7,6],[1,3,2,5,0,4,7,6],[1,3,2,5,4,0,7,6],[1,3,4,5,0,2,7,6],[1,3,4,5,2,0,7,6],[1,4,0,5,2,3,7,6],[1,4,0,5,3,2,7,6],[1,4,2,5,0,3,7,6],[1,4,2,5,3,0,7,6],[1,4,3,5,0,2,7,6],[1,4,3,5,2,0,7,6],[2,0,1,5,3,4,7,6],[2,0,1,5,4,3,7,6],[2,0,3,5,1,4,7,6],[2,0,3,5,4,1,7,6],[2,0,4,5,1,3,7,6],[2,0,4,5,3,1,7,6],[2,1,0,5,3,4,7,6],[2,1,0,5,4,3,7,6],[2,1,3,5,0,4,7,6],[2,1,3,5,4,0,7,6],[2,1,4,5,0,3,7,6],[2,1,4,5,3,0,7,6],[2,3,0,5,1,4,7,6],[2,3,0,5,4,1,7,6],[2,3,1,5,0,4,7,6],[2,3,1,5,4,0,7,6],[2,3,4,5,0,1,7,6],[2,3,4,5,1,0,7,6],[2,4,0,5,1,3,7,6],[2,4,0,5,3,1,7,6],[2,4,1,5,0,3,7,6],[2,4,1,5,3,0,7,6],[2,4,3,5,0,1,7,6],[2,4,3,5,1,0,7,6],[3,0,1,5,2,4,7,6],[3,0,1,5,4,2,7,6],[3,0,2,5,1,4,7,6],[3,0,2,5,4,1,7,6],[3,0,4,5,1,2,7,6],[3,0,4,5,2,1,7,6],[3,1,0,5,2,4,7,6],[3,1,0,5,4,2,7,6],[3,1,2,5,0,4,7,6],[3,1,2,5,4,0,7,6],[3,1,4,5,0,2,7,6],[3,1,4,5,2,0,7,6],[3,2,0,5,1,4,7,6],[3,2,0,5,4,1,7,6],[3,2,1,5,0,4,7,6],[3,2,1,5,4,0,7,6],[3,2,4,5,0,1,7,6],[3,2,4,5,1,0,7,6],[3,4,0,5,1,2,7,6],[3,4,0,5,2,1,7,6],[3,4,1,5,0,2,7,6],[3,4,1,5,2,0,7,6],[3,4,2,5,0,1,7,6],[3,4,2,5,1,0,7,6],[4,0,1,5,2,3,7,6],[4,0,1,5,3,2,7,6],[4,0,2,5,1,3,7,6],[4,0,2,5,3,1,7,6],[4,0,3,5,1,2,7,6],[4,0,3,5,2,1,7,6],[4,1,0,5,2,3,7,6],[4,1,0,5,3,2,7,6],[4,1,2,5,0,3,7,6],[4,1,2,5,3,0,7,6],[4,1,3,5,0,2,7,6],[4,1,3,5,2,0,7,6],[4,2,0,5,1,3,7,6],[4,2,0,5,3,1,7,6],[4,2,1,5,0,3,7,6],[4,2,1,5,3,0,7,6],[4,2,3,5,0,1,7,6],[4,2,3,5,1,0,7,6],[4,3,0,5,1,2,7,6],[4,3,0,5,2,1,7,6],[4,3,1,5,0,2,7,6],[4,3,1,5,2,0,7,6],[4,3,2,5,0,1,7,6],[4,3,2,5,1,0,7,6]]),
   ((6,7,5,[0,1,2,3,4]),[[0,1,2,6,3,4,7,5],[0,1,2,6,4,3,7,5],[0,1,3,6,2,4,7,5],[0,1,3,6,4,2,7,5],[0,1,4,6,2,3,7,5],[0,1,4,6,3,2,7,5],[0,2,1,6,3,4,7,5],[0,2,1,6,4,3,7,5],[0,2,3,6,1,4,7,5],[0,2,3,6,4,1,7,5],[0,2,4,6,1,3,7,5],[0,2,4,6,3,1,7,5],[0,3,1,6,2,4,7,5],[0,3,1,6,4,2,7,5],[0,3,2,6,1,4,7,5],[0,3,2,6,4,1,7,5],[0,3,4,6,1,2,7,5],[0,3,4,6,2,1,7,5],[0,4,1,6,2,3,7,5],[0,4,1,6,3,2,7,5],[0,4,2,6,1,3,7,5],[0,4,2,6,3,1,7,5],[0,4,3,6,1,2,7,5],[0,4,3,6,2,1,7,5],[1,0,2,6,3,4,7,5],[1,0,2,6,4,3,7,5],[1,0,3,6,2,4,7,5],[1,0,3,6,4,2,7,5],[1,0,4,6,2,3,7,5],[1,0,4,6,3,2,7,5],[1,2,0,6,3,4,7,5],[1,2,0,6,4,3,7,5],[1,2,3,6,0,4,7,5],[1,2,3,6,4,0,7,5],[1,2,4,6,0,3,7,5],[1,2,4,6,3,0,7,5],[1,3,0,6,2,4,7,5],[1,3,0,6,4,2,7,5],[1,3,2,6,0,4,7,5],[1,3,2,6,4,0,7,5],[1,3,4,6,0,2,7,5],[1,3,4,6,2,0,7,5],[1,4,0,6,2,3,7,5],[1,4,0,6,3,2,7,5],[1,4,2,6,0,3,7,5],[1,4,2,6,3,0,7,5],[1,4,3,6,0,2,7,5],[1,4,3,6,2,0,7,5],[2,0,1,6,3,4,7,5],[2,0,1,6,4,3,7,5],[2,0,3,6,1,4,7,5],[2,0,3,6,4,1,7,5],[2,0,4,6,1,3,7,5],[2,0,4,6,3,1,7,5],[2,1,0,6,3,4,7,5],[2,1,0,6,4,3,7,5],[2,1,3,6,0,4,7,5],[2,1,3,6,4,0,7,5],[2,1,4,6,0,3,7,5],[2,1,4,6,3,0,7,5],[2,3,0,6,1,4,7,5],[2,3,0,6,4,1,7,5],[2,3,1,6,0,4,7,5],[2,3,1,6,4,0,7,5],[2,3,4,6,0,1,7,5],[2,3,4,6,1,0,7,5],[2,4,0,6,1,3,7,5],[2,4,0,6,3,1,7,5],[2,4,1,6,0,3,7,5],[2,4,1,6,3,0,7,5],[2,4,3,6,0,1,7,5],[2,4,3,6,1,0,7,5],[3,0,1,6,2,4,7,5],[3,0,1,6,4,2,7,5],[3,0,2,6,1,4,7,5],[3,0,2,6,4,1,7,5],[3,0,4,6,1,2,7,5],[3,0,4,6,2,1,7,5],[3,1,0,6,2,4,7,5],[3,1,0,6,4,2,7,5],[3,1,2,6,0,4,7,5],[3,1,2,6,4,0,7,5],[3,1,4,6,0,2,7,5],[3,1,4,6,2,0,7,5],[3,2,0,6,1,4,7,5],[3,2,0,6,4,1,7,5],[3,2,1,6,0,4,7,5],[3,2,1,6,4,0,7,5],[3,2,4,6,0,1,7,5],[3,2,4,6,1,0,7,5],[3,4,0,6,1,2,7,5],[3,4,0,6,2,1,7,5],[3,4,1,6,0,2,7,5],[3,4,1,6,2,0,7,5],[3,4,2,6,0,1,7,5],[3,4,2,6,1,0,7,5],[4,0,1,6,2,3,7,5],[4,0,1,6,3,2,7,5],[4,0,2,6,1,3,7,5],[4,0,2,6,3,1,7,5],[4,0,3,6,1,2,7,5],[4,0,3,6,2,1,7,5],[4,1,0,6,2,3,7,5],[4,1,0,6,3,2,7,5],[4,1,2,6,0,3,7,5],[4,1,2,6,3,0,7,5],[4,1,3,6,0,2,7,5],[4,1,3,6,2,0,7,5],[4,2,0,6,1,3,7,5],[4,2,0,6,3,1,7,5],[4,2,1,6,0,3,7,5],[4,2,1,6,3,0,7,5],[4,2,3,6,0,1,7,5],[4,2,3,6,1,0,7,5],[4,3,0,6,1,2,7,5],[4,3,0,6,2,1,7,5],[4,3,1,6,0,2,7,5],[4,3,1,6,2,0,7,5],[4,3,2,6,0,1,7,5],[4,3,2,6,1,0,7,5]])],
  [((0,1,2,[3,4,5]),[[0,3,1,4,5,2],[0,3,1,5,4,2],[0,4,1,3,5,2],[0,4,1,5,3,2],[0,5,1,3,4,2],[0,5,1,4,3,2]]),
   ((0,1,3,[2,4,5]),[[0,2,1,4,5,3],[0,2,1,5,4,3],[0,4,1,2,5,3],[0,4,1,5,2,3],[0,5,1,2,4,3],[0,5,1,4,2,3]]),
   ((0,1,4,[2,3,5]),[[0,2,1,3,5,4],[0,2,1,5,3,4],[0,3,1,2,5,4],[0,3,1,5,2,4],[0,5,1,2,3,4],[0,5,1,3,2,4]]),
   ((0,1,5,[2,3,4]),[[0,2,1,3,4,5],[0,2,1,4,3,5],[0,3,1,2,4,5],[0,3,1,4,2,5],[0,4,1,2,3,5],[0,4,1,3,2,5]]),
   ((0,2,1,[3,4,5]),[[0,3,2,4,5,1],[0,3,2,5,4,1],[0,4,2,3,5,1],[0,4,2,5,3,1],[0,5,2,3,4,1],[0,5,2,4,3,1]]),
   ((0,2,3,[1,4,5]),[[0,1,2,4,5,3],[0,1,2,5,4,3],[0,4,2,1,5,3],[0,4,2,5,1,3],[0,5,2,1,4,3],[0,5,2,4,1,3]]),
   ((0,2,4,[1,3,5]),[[0,1,2,3,5,4],[0,1,2,5,3,4],[0,3,2,1,5,4],[0,3,2,5,1,4],[0,5,2,1,3,4],[0,5,2,3,1,4]]),
   ((0,2,5,[1,3,4]),[[0,1,2,3,4,5],[0,1,2,4,3,5],[0,3,2,1,4,5],[0,3,2,4,1,5],[0,4,2,1,3,5],[0,4,2,3,1,5]]),
   ((0,3,1,[2,4,5]),[[0,2,3,4,5,1],[0,2,3,5,4,1],[0,4,3,2,5,1],[0,4,3,5,2,1],[0,5,3,2,4,1],[0,5,3,4,2,1]]),
   ((0,3,2,[1,4,5]),[[0,1,3,4,5,2],[0,1,3,5,4,2],[0,4,3,1,5,2],[0,4,3,5,1,2],[0,5,3,1,4,2],[0,5,3,4,1,2]]),
   ((0,3,4,[1,2,5]),[[0,1,3,2,5,4],[0,1,3,5,2,4],[0,2,3,1,5,4],[0,2,3,5,1,4],[0,5,3,1,2,4],[0,5,3,2,1,4]]),
   ((0,3,5,[1,2,4]),[[0,1,3,2,4,5],[0,1,3,4,2,5],[0,2,3,1,4,5],[0,2,3,4,1,5],[0,4,3,1,2,5],[0,4,3,2,1,5]]),
   ((0,4,1,[2,3,5]),[[0,2,4,3,5,1],[0,2,4,5,3,1],[0,3,4,2,5,1],[0,3,4,5,2,1],[0,5,4,2,3,1],[0,5,4,3,2,1]]),
   ((0,4,2,[1,3,5]),[[0,1,4,3,5,2],[0,1,4,5,3,2],[0,3,4,1,5,2],[0,3,4,5,1,2],[0,5,4,1,3,2],[0,5,4,3,1,2]]),
   ((0,4,3,[1,2,5]),[[0,1,4,2,5,3],[0,1,4,5,2,3],[0,2,4,1,5,3],[0,2,4,5,1,3],[0,5,4,1,2,3],[0,5,4,2,1,3]]),
   ((0,4,5,[1,2,3]),[[0,1,4,2,3,5],[0,1,4,3,2,5],[0,2,4,1,3,5],[0,2,4,3,1,5],[0,3,4,1,2,5],[0,3,4,2,1,5]]),
   ((0,5,1,[2,3,4]),[[0,2,5,3,4,1],[0,2,5,4,3,1],[0,3,5,2,4,1],[0,3,5,4,2,1],[0,4,5,2,3,1],[0,4,5,3,2,1]]),
   ((0,5,2,[1,3,4]),[[0,1,5,3,4,2],[0,1,5,4,3,2],[0,3,5,1,4,2],[0,3,5,4,1,2],[0,4,5,1,3,2],[0,4,5,3,1,2]]),
   ((0,5,3,[1,2,4]),[[0,1,5,2,4,3],[0,1,5,4,2,3],[0,2,5,1,4,3],[0,2,5,4,1,3],[0,4,5,1,2,3],[0,4,5,2,1,3]]),
   ((0,5,4,[1,2,3]),[[0,1,5,2,3,4],[0,1,5,3,2,4],[0,2,5,1,3,4],[0,2,5,3,1,4],[0,3,5,1,2,4],[0,3,5,2,1,4]])],
  [((0,1,2,[3,4,5]),[[0,3,1,2,4,5],[0,3,1,2,5,4],[0,4,1,2,3,5],[0,4,1,2,5,3],[0,5,1,2,3,4],[0,5,1,2,4,3]]),
   ((0,1,3,[2,4,5]),[[0,2,1,3,4,5],[0,2,1,3,5,4],[0,4,1,3,2,5],[0,4,1,3,5,2],[0,5,1,3,2,4],[0,5,1,3,4,2]]),
   ((0,1,4,[2,3,5]),[[0,2,1,4,3,5],[0,2,1,4,5,3],[0,3,1,4,2,5],[0,3,1,4,5,2],[0,5,1,4,2,3],[0,5,1,4,3,2]]),
   ((0,1,5,[2,3,4]),[[0,2,1,5,3,4],[0,2,1,5,4,3],[0,3,1,5,2,4],[0,3,1,5,4,2],[0,4,1,5,2,3],[0,4,1,5,3,2]]),
   ((0,2,1,[3,4,5]),[[0,3,2,1,4,5],[0,3,2,1,5,4],[0,4,2,1,3,5],[0,4,2,1,5,3],[0,5,2,1,3,4],[0,5,2,1,4,3]]),
   ((0,2,3,[1,4,5]),[[0,1,2,3,4,5],[0,1,2,3,5,4],[0,4,2,3,1,5],[0,4,2,3,5,1],[0,5,2,3,1,4],[0,5,2,3,4,1]]),
   ((0,2,4,[1,3,5]),[[0,1,2,4,3,5],[0,1,2,4,5,3],[0,3,2,4,1,5],[0,3,2,4,5,1],[0,5,2,4,1,3],[0,5,2,4,3,1]]),
   ((0,2,5,[1,3,4]),[[0,1,2,5,3,4],[0,1,2,5,4,3],[0,3,2,5,1,4],[0,3,2,5,4,1],[0,4,2,5,1,3],[0,4,2,5,3,1]]),
   ((0,3,1,[2,4,5]),[[0,2,3,1,4,5],[0,2,3,1,5,4],[0,4,3,1,2,5],[0,4,3,1,5,2],[0,5,3,1,2,4],[0,5,3,1,4,2]]),
   ((0,3,2,[1,4,5]),[[0,1,3,2,4,5],[0,1,3,2,5,4],[0,4,3,2,1,5],[0,4,3,2,5,1],[0,5,3,2,1,4],[0,5,3,2,4,1]]),
   ((0,3,4,[1,2,5]),[[0,1,3,4,2,5],[0,1,3,4,5,2],[0,2,3,4,1,5],[0,2,3,4,5,1],[0,5,3,4,1,2],[0,5,3,4,2,1]]),
   ((0,3,5,[1,2,4]),[[0,1,3,5,2,4],[0,1,3,5,4,2],[0,2,3,5,1,4],[0,2,3,5,4,1],[0,4,3,5,1,2],[0,4,3,5,2,1]]),
   ((0,4,1,[2,3,5]),[[0,2,4,1,3,5],[0,2,4,1,5,3],[0,3,4,1,2,5],[0,3,4,1,5,2],[0,5,4,1,2,3],[0,5,4,1,3,2]]),
   ((0,4,2,[1,3,5]),[[0,1,4,2,3,5],[0,1,4,2,5,3],[0,3,4,2,1,5],[0,3,4,2,5,1],[0,5,4,2,1,3],[0,5,4,2,3,1]]),
   ((0,4,3,[1,2,5]),[[0,1,4,3,2,5],[0,1,4,3,5,2],[0,2,4,3,1,5],[0,2,4,3,5,1],[0,5,4,3,1,2],[0,5,4,3,2,1]]),
   ((0,4,5,[1,2,3]),[[0,1,4,5,2,3],[0,1,4,5,3,2],[0,2,4,5,1,3],[0,2,4,5,3,1],[0,3,4,5,1,2],[0,3,4,5,2,1]]),
   ((0,5,1,[2,3,4]),[[0,2,5,1,3,4],[0,2,5,1,4,3],[0,3,5,1,2,4],[0,3,5,1,4,2],[0,4,5,1,2,3],[0,4,5,1,3,2]]),
   ((0,5,2,[1,3,4]),[[0,1,5,2,3,4],[0,1,5,2,4,3],[0,3,5,2,1,4],[0,3,5,2,4,1],[0,4,5,2,1,3],[0,4,5,2,3,1]]),
   ((0,5,3,[1,2,4]),[[0,1,5,3,2,4],[0,1,5,3,4,2],[0,2,5,3,1,4],[0,2,5,3,4,1],[0,4,5,3,1,2],[0,4,5,3,2,1]]),
   ((0,5,4,[1,2,3]),[[0,1,5,4,2,3],[0,1,5,4,3,2],[0,2,5,4,1,3],[0,2,5,4,3,1],[0,3,5,4,1,2],[0,3,5,4,2,1]])],
  [((1,0,2,[3,4,5,6]),[[2,3,4,5,0,1,6],[2,3,4,6,0,1,5],[2,3,5,4,0,1,6],[2,3,5,6,0,1,4],[2,3,6,4,0,1,5],[2,3,6,5,0,1,4],[2,4,3,5,0,1,6],[2,4,3,6,0,1,5],[2,4,5,3,0,1,6],[2,4,5,6,0,1,3],[2,4,6,3,0,1,5],[2,4,6,5,0,1,3],[2,5,3,4,0,1,6],[2,5,3,6,0,1,4],[2,5,4,3,0,1,6],[2,5,4,6,0,1,3],[2,5,6,3,0,1,4],[2,5,6,4,0,1,3],[2,6,3,4,0,1,5],[2,6,3,5,0,1,4],[2,6,4,3,0,1,5],[2,6,4,5,0,1,3],[2,6,5,3,0,1,4],[2,6,5,4,0,1,3]]),
   ((2,0,1,[3,4,5,6]),[[1,3,4,5,0,2,6],[1,3,4,6,0,2,5],[1,3,5,4,0,2,6],[1,3,5,6,0,2,4],[1,3,6,4,0,2,5],[1,3,6,5,0,2,4],[1,4,3,5,0,2,6],[1,4,3,6,0,2,5],[1,4,5,3,0,2,6],[1,4,5,6,0,2,3],[1,4,6,3,0,2,5],[1,4,6,5,0,2,3],[1,5,3,4,0,2,6],[1,5,3,6,0,2,4],[1,5,4,3,0,2,6],[1,5,4,6,0,2,3],[1,5,6,3,0,2,4],[1,5,6,4,0,2,3],[1,6,3,4,0,2,5],[1,6,3,5,0,2,4],[1,6,4,3,0,2,5],[1,6,4,5,0,2,3],[1,6,5,3,0,2,4],[1,6,5,4,0,2,3]]),
   ((0,1,2,[3,4,5,6]),[[2,3,4,5,1,0,6],[2,3,4,6,1,0,5],[2,3,5,4,1,0,6],[2,3,5,6,1,0,4],[2,3,6,4,1,0,5],[2,3,6,5,1,0,4],[2,4,3,5,1,0,6],[2,4,3,6,1,0,5],[2,4,5,3,1,0,6],[2,4,5,6,1,0,3],[2,4,6,3,1,0,5],[2,4,6,5,1,0,3],[2,5,3,4,1,0,6],[2,5,3,6,1,0,4],[2,5,4,3,1,0,6],[2,5,4,6,1,0,3],[2,5,6,3,1,0,4],[2,5,6,4,1,0,3],[2,6,3,4,1,0,5],[2,6,3,5,1,0,4],[2,6,4,3,1,0,5],[2,6,4,5,1,0,3],[2,6,5,3,1,0,4],[2,6,5,4,1,0,3]]),
   ((2,1,0,[3,4,5,6]),[[0,3,4,5,1,2,6],[0,3,4,6,1,2,5],[0,3,5,4,1,2,6],[0,3,5,6,1,2,4],[0,3,6,4,1,2,5],[0,3,6,5,1,2,4],[0,4,3,5,1,2,6],[0,4,3,6,1,2,5],[0,4,5,3,1,2,6],[0,4,5,6,1,2,3],[0,4,6,3,1,2,5],[0,4,6,5,1,2,3],[0,5,3,4,1,2,6],[0,5,3,6,1,2,4],[0,5,4,3,1,2,6],[0,5,4,6,1,2,3],[0,5,6,3,1,2,4],[0,5,6,4,1,2,3],[0,6,3,4,1,2,5],[0,6,3,5,1,2,4],[0,6,4,3,1,2,5],[0,6,4,5,1,2,3],[0,6,5,3,1,2,4],[0,6,5,4,1,2,3]]),
   ((0,2,1,[3,4,5,6]),[[1,3,4,5,2,0,6],[1,3,4,6,2,0,5],[1,3,5,4,2,0,6],[1,3,5,6,2,0,4],[1,3,6,4,2,0,5],[1,3,6,5,2,0,4],[1,4,3,5,2,0,6],[1,4,3,6,2,0,5],[1,4,5,3,2,0,6],[1,4,5,6,2,0,3],[1,4,6,3,2,0,5],[1,4,6,5,2,0,3],[1,5,3,4,2,0,6],[1,5,3,6,2,0,4],[1,5,4,3,2,0,6],[1,5,4,6,2,0,3],[1,5,6,3,2,0,4],[1,5,6,4,2,0,3],[1,6,3,4,2,0,5],[1,6,3,5,2,0,4],[1,6,4,3,2,0,5],[1,6,4,5,2,0,3],[1,6,5,3,2,0,4],[1,6,5,4,2,0,3]]),
   ((1,2,0,[3,4,5,6]),[[0,3,4,5,2,1,6],[0,3,4,6,2,1,5],[0,3,5,4,2,1,6],[0,3,5,6,2,1,4],[0,3,6,4,2,1,5],[0,3,6,5,2,1,4],[0,4,3,5,2,1,6],[0,4,3,6,2,1,5],[0,4,5,3,2,1,6],[0,4,5,6,2,1,3],[0,4,6,3,2,1,5],[0,4,6,5,2,1,3],[0,5,3,4,2,1,6],[0,5,3,6,2,1,4],[0,5,4,3,2,1,6],[0,5,4,6,2,1,3],[0,5,6,3,2,1,4],[0,5,6,4,2,1,3],[0,6,3,4,2,1,5],[0,6,3,5,2,1,4],[0,6,4,3,2,1,5],[0,6,4,5,2,1,3],[0,6,5,3,2,1,4],[0,6,5,4,2,1,3]])],
  [((0,1,2,[3,4,5]),[[0,1,2,3,4,5],[0,1,2,3,5,4],[0,1,2,4,3,5],[0,1,2,4,5,3],[0,1,2,5,3,4],[0,1,2,5,4,3]]),
   ((0,1,3,[2,4,5]),[[0,1,3,2,4,5],[0,1,3,2,5,4],[0,1,3,4,2,5],[0,1,3,4,5,2],[0,1,3,5,2,4],[0,1,3,5,4,2]]),
   ((0,1,4,[2,3,5]),[[0,1,4,2,3,5],[0,1,4,2,5,3],[0,1,4,3,2,5],[0,1,4,3,5,2],[0,1,4,5,2,3],[0,1,4,5,3,2]]),
   ((0,1,5,[2,3,4]),[[0,1,5,2,3,4],[0,1,5,2,4,3],[0,1,5,3,2,4],[0,1,5,3,4,2],[0,1,5,4,2,3],[0,1,5,4,3,2]]),
   ((0,2,1,[3,4,5]),[[0,2,1,3,4,5],[0,2,1,3,5,4],[0,2,1,4,3,5],[0,2,1,4,5,3],[0,2,1,5,3,4],[0,2,1,5,4,3]]),
   ((0,2,3,[1,4,5]),[[0,2,3,1,4,5],[0,2,3,1,5,4],[0,2,3,4,1,5],[0,2,3,4,5,1],[0,2,3,5,1,4],[0,2,3,5,4,1]]),
   ((0,2,4,[1,3,5]),[[0,2,4,1,3,5],[0,2,4,1,5,3],[0,2,4,3,1,5],[0,2,4,3,5,1],[0,2,4,5,1,3],[0,2,4,5,3,1]]),
   ((0,2,5,[1,3,4]),[[0,2,5,1,3,4],[0,2,5,1,4,3],[0,2,5,3,1,4],[0,2,5,3,4,1],[0,2,5,4,1,3],[0,2,5,4,3,1]]),
   ((0,3,1,[2,4,5]),[[0,3,1,2,4,5],[0,3,1,2,5,4],[0,3,1,4,2,5],[0,3,1,4,5,2],[0,3,1,5,2,4],[0,3,1,5,4,2]]),
   ((0,3,2,[1,4,5]),[[0,3,2,1,4,5],[0,3,2,1,5,4],[0,3,2,4,1,5],[0,3,2,4,5,1],[0,3,2,5,1,4],[0,3,2,5,4,1]]),
   ((0,3,4,[1,2,5]),[[0,3,4,1,2,5],[0,3,4,1,5,2],[0,3,4,2,1,5],[0,3,4,2,5,1],[0,3,4,5,1,2],[0,3,4,5,2,1]]),
   ((0,3,5,[1,2,4]),[[0,3,5,1,2,4],[0,3,5,1,4,2],[0,3,5,2,1,4],[0,3,5,2,4,1],[0,3,5,4,1,2],[0,3,5,4,2,1]]),
   ((0,4,1,[2,3,5]),[[0,4,1,2,3,5],[0,4,1,2,5,3],[0,4,1,3,2,5],[0,4,1,3,5,2],[0,4,1,5,2,3],[0,4,1,5,3,2]]),
   ((0,4,2,[1,3,5]),[[0,4,2,1,3,5],[0,4,2,1,5,3],[0,4,2,3,1,5],[0,4,2,3,5,1],[0,4,2,5,1,3],[0,4,2,5,3,1]]),
   ((0,4,3,[1,2,5]),[[0,4,3,1,2,5],[0,4,3,1,5,2],[0,4,3,2,1,5],[0,4,3,2,5,1],[0,4,3,5,1,2],[0,4,3,5,2,1]]),
   ((0,4,5,[1,2,3]),[[0,4,5,1,2,3],[0,4,5,1,3,2],[0,4,5,2,1,3],[0,4,5,2,3,1],[0,4,5,3,1,2],[0,4,5,3,2,1]]),
   ((0,5,1,[2,3,4]),[[0,5,1,2,3,4],[0,5,1,2,4,3],[0,5,1,3,2,4],[0,5,1,3,4,2],[0,5,1,4,2,3],[0,5,1,4,3,2]]),
   ((0,5,2,[1,3,4]),[[0,5,2,1,3,4],[0,5,2,1,4,3],[0,5,2,3,1,4],[0,5,2,3,4,1],[0,5,2,4,1,3],[0,5,2,4,3,1]]),
   ((0,5,3,[1,2,4]),[[0,5,3,1,2,4],[0,5,3,1,4,2],[0,5,3,2,1,4],[0,5,3,2,4,1],[0,5,3,4,1,2],[0,5,3,4,2,1]]),
   ((0,5,4,[1,2,3]),[[0,5,4,1,2,3],[0,5,4,1,3,2],[0,5,4,2,1,3],[0,5,4,2,3,1],[0,5,4,3,1,2],[0,5,4,3,2,1]])],
  [((1,0,2,[3,4,5,6]),[[0,1,3,4,2,5,6],[0,1,3,4,2,6,5],[0,1,3,5,2,4,6],[0,1,3,5,2,6,4],[0,1,3,6,2,4,5],[0,1,3,6,2,5,4],[0,1,4,3,2,5,6],[0,1,4,3,2,6,5],[0,1,4,5,2,3,6],[0,1,4,5,2,6,3],[0,1,4,6,2,3,5],[0,1,4,6,2,5,3],[0,1,5,3,2,4,6],[0,1,5,3,2,6,4],[0,1,5,4,2,3,6],[0,1,5,4,2,6,3],[0,1,5,6,2,3,4],[0,1,5,6,2,4,3],[0,1,6,3,2,4,5],[0,1,6,3,2,5,4],[0,1,6,4,2,3,5],[0,1,6,4,2,5,3],[0,1,6,5,2,3,4],[0,1,6,5,2,4,3]]),
   ((2,0,1,[3,4,5,6]),[[0,2,3,4,1,5,6],[0,2,3,4,1,6,5],[0,2,3,5,1,4,6],[0,2,3,5,1,6,4],[0,2,3,6,1,4,5],[0,2,3,6,1,5,4],[0,2,4,3,1,5,6],[0,2,4,3,1,6,5],[0,2,4,5,1,3,6],[0,2,4,5,1,6,3],[0,2,4,6,1,3,5],[0,2,4,6,1,5,3],[0,2,5,3,1,4,6],[0,2,5,3,1,6,4],[0,2,5,4,1,3,6],[0,2,5,4,1,6,3],[0,2,5,6,1,3,4],[0,2,5,6,1,4,3],[0,2,6,3,1,4,5],[0,2,6,3,1,5,4],[0,2,6,4,1,3,5],[0,2,6,4,1,5,3],[0,2,6,5,1,3,4],[0,2,6,5,1,4,3]]),
   ((0,1,2,[3,4,5,6]),[[1,0,3,4,2,5,6],[1,0,3,4,2,6,5],[1,0,3,5,2,4,6],[1,0,3,5,2,6,4],[1,0,3,6,2,4,5],[1,0,3,6,2,5,4],[1,0,4,3,2,5,6],[1,0,4,3,2,6,5],[1,0,4,5,2,3,6],[1,0,4,5,2,6,3],[1,0,4,6,2,3,5],[1,0,4,6,2,5,3],[1,0,5,3,2,4,6],[1,0,5,3,2,6,4],[1,0,5,4,2,3,6],[1,0,5,4,2,6,3],[1,0,5,6,2,3,4],[1,0,5,6,2,4,3],[1,0,6,3,2,4,5],[1,0,6,3,2,5,4],[1,0,6,4,2,3,5],[1,0,6,4,2,5,3],[1,0,6,5,2,3,4],[1,0,6,5,2,4,3]]),
   ((2,1,0,[3,4,5,6]),[[1,2,3,4,0,5,6],[1,2,3,4,0,6,5],[1,2,3,5,0,4,6],[1,2,3,5,0,6,4],[1,2,3,6,0,4,5],[1,2,3,6,0,5,4],[1,2,4,3,0,5,6],[1,2,4,3,0,6,5],[1,2,4,5,0,3,6],[1,2,4,5,0,6,3],[1,2,4,6,0,3,5],[1,2,4,6,0,5,3],[1,2,5,3,0,4,6],[1,2,5,3,0,6,4],[1,2,5,4,0,3,6],[1,2,5,4,0,6,3],[1,2,5,6,0,3,4],[1,2,5,6,0,4,3],[1,2,6,3,0,4,5],[1,2,6,3,0,5,4],[1,2,6,4,0,3,5],[1,2,6,4,0,5,3],[1,2,6,5,0,3,4],[1,2,6,5,0,4,3]]),
   ((0,2,1,[3,4,5,6]),[[2,0,3,4,1,5,6],[2,0,3,4,1,6,5],[2,0,3,5,1,4,6],[2,0,3,5,1,6,4],[2,0,3,6,1,4,5],[2,0,3,6,1,5,4],[2,0,4,3,1,5,6],[2,0,4,3,1,6,5],[2,0,4,5,1,3,6],[2,0,4,5,1,6,3],[2,0,4,6,1,3,5],[2,0,4,6,1,5,3],[2,0,5,3,1,4,6],[2,0,5,3,1,6,4],[2,0,5,4,1,3,6],[2,0,5,4,1,6,3],[2,0,5,6,1,3,4],[2,0,5,6,1,4,3],[2,0,6,3,1,4,5],[2,0,6,3,1,5,4],[2,0,6,4,1,3,5],[2,0,6,4,1,5,3],[2,0,6,5,1,3,4],[2,0,6,5,1,4,3]]),
   ((1,2,0,[3,4,5,6]),[[2,1,3,4,0,5,6],[2,1,3,4,0,6,5],[2,1,3,5,0,4,6],[2,1,3,5,0,6,4],[2,1,3,6,0,4,5],[2,1,3,6,0,5,4],[2,1,4,3,0,5,6],[2,1,4,3,0,6,5],[2,1,4,5,0,3,6],[2,1,4,5,0,6,3],[2,1,4,6,0,3,5],[2,1,4,6,0,5,3],[2,1,5,3,0,4,6],[2,1,5,3,0,6,4],[2,1,5,4,0,3,6],[2,1,5,4,0,6,3],[2,1,5,6,0,3,4],[2,1,5,6,0,4,3],[2,1,6,3,0,4,5],[2,1,6,3,0,5,4],[2,1,6,4,0,3,5],[2,1,6,4,0,5,3],[2,1,6,5,0,3,4],[2,1,6,5,0,4,3]])]]

end Circles.Space.Retained.FD.Sym
end

-- globalPartition.lean
section
/- SPDX-License-Identifier: MIT
Only ten size patterns of left directions are needed. The partition into
frames is independent of every coordinate value.
-/

namespace Circles.Space.Retained.FD.Sym
open Lean.Grind


set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def groups (k : Nat) := tables[k]?.getD []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def sizes (A : Mark) := A.1.sizes A.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def pattern (k : Nat) : List Nat :=
  match (sizes (markOf k)).length with
  | 6 => [1,2,2,2,2,2]
  | 7 => [1,1,1,2,2,2,2]
  | 8 => [1,1,1,1,1,2,2,2]
  | _ => []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def inputFrame (k : Nat) := ((rows[k]?).map frame).getD (0,0,0,[])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def recognizes (k : Nat) (s : List Nat) (g : Group) :=
  classified (inputFrame k) s == g.1 && g.2.contains s

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def tableOK (k : Nat) :=
  (orders (sizes (markOf k)) (pattern k)).all fun s => (groups k).any (recognizes k s)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
def shapesOK (k : Nat) := (marks false).all fun B =>
  sizes B == pattern k || (orders (sizes (markOf k)) (sizes B)).isEmpty

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem shape_table : (List.range rows.length).all shapesOK = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem t0 : tableOK 0 = true := by decide +kernel
  private theorem t1 : tableOK 1 = true := by decide +kernel
  private theorem t2 : tableOK 2 = true := by decide +kernel
  private theorem t3 : tableOK 3 = true := by decide +kernel
end
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private def l4 := orders (sizes (markOf 4)) (pattern 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private def p4 (s : List Nat) := (groups 4).any (recognizes 4 s)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem q0 : ((l4.drop 0).take 60).all p4 = true := by decide +kernel
  private theorem q1 : ((l4.drop 60).take 60).all p4 = true := by decide +kernel
  private theorem q2 : ((l4.drop 120).take 60).all p4 = true := by decide +kernel
  private theorem q3 : ((l4.drop 180).take 60).all p4 = true := by decide +kernel
  private theorem q4 : ((l4.drop 240).take 60).all p4 = true := by decide +kernel
  private theorem q5 : ((l4.drop 300).take 60).all p4 = true := by decide +kernel
  private theorem q6 : ((l4.drop 360).take 60).all p4 = true := by decide +kernel
  private theorem q7 : ((l4.drop 420).take 60).all p4 = true := by decide +kernel
end
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem q8 : ((l4.drop 480).take 60).all p4 = true := by decide +kernel
  private theorem q9 : ((l4.drop 540).take 60).all p4 = true := by decide +kernel
  private theorem q10 : ((l4.drop 600).take 60).all p4 = true := by decide +kernel
  private theorem q11 : ((l4.drop 660).take 60).all p4 = true := by decide +kernel
end

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem chain (n : Nat) (h : ((l4.drop n).take 60).all p4 = true)
    (hr : (l4.drop (n+60)).all p4 = true) : (l4.drop n).all p4 = true := by
  have z := List.take_append_drop 60 (l4.drop n)
  have q := congrArg (fun x => x.all p4) z
  simp only [List.all_append,List.drop_drop,h,hr,Bool.and_self] at q
  exact q.symm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem t4 : tableOK 4 = true := by
  exact chain 0 q0 (chain 60 q1 (chain 120 q2 (chain 180 q3 (chain 240 q4 (chain 300 q5 (chain 360 q6 (chain 420 q7 (chain 480 q8 (chain 540 q9 (chain 600 q10 (chain 660 q11 (by decide +kernel))))))))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem t5 : tableOK 5 = true := by decide +kernel
  private theorem t6 : tableOK 6 = true := by decide +kernel
  private theorem t7 : tableOK 7 = true := by decide +kernel
  private theorem t8 : tableOK 8 = true := by decide +kernel
  private theorem t9 : tableOK 9 = true := by decide +kernel
end

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem tables_checked : (List.range rows.length).all tableOK = true := by
  change [0,1,2,3,4,5,6,7,8,9].all tableOK = true
  simp [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem grouped_order {k : Nat} {B : Mark} {s : List Nat}
    (hk : k < rows.length) (hb : B ∈ marks false)
    (hs : s ∈ orders (sizes (markOf k)) (sizes B)) :
    sizes B = pattern k ∧ ∃ g ∈ groups k, classified (inputFrame k) s = g.1 ∧ s ∈ g.2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp shape_table _ (List.mem_range.mpr hk)) _ hb
  have he : sizes B = pattern k := by
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact beq_iff_eq.mp h
    · rw [List.isEmpty_iff.mp h] at hs
      contradiction
  rw [he] at hs
  obtain ⟨g,hg,ok⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp tables_checked _ (List.mem_range.mpr hk)) _ hs)
  simp only [recognizes,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  exact ⟨he,g,hg,ok⟩

end Circles.Space.Retained.FD.Sym
end

-- globalCells.lean
section
/- SPDX-License-Identifier: MIT
A cell is one discrete right chart paired with one marked free chart.
Every order is covered by one checked exclusion, or by one surviving
order for which the original direction test has already succeeded.
-/

namespace Circles.Space.Retained.FD.Sym
open Lean.Grind

abbrev Cell := (Mark × Nat) × List Slice × List Bundle

def excludes (B : Mark) (k : Nat) (f : Frame) (e : Slice) :=
  sameMark e.1 B && e.2.1 == k && e.2.2.contains f

def includes (B : Mark) (k : Nat) (s : List Nat) (e : Bundle) :=
  sameMark e.1 B && e.2.1 == k && e.2.2.contains s

def scan (u : Cell) := (groups u.1.2).all fun g =>
  u.2.1.any (excludes u.1.1 u.1.2 g.1) ||
    g.2.all (fun s => u.2.2.any (includes u.1.1 u.1.2 s))

def ValidCell (u : Cell) : Prop :=
  ValidSlices u.2.1 ∧ ValidBundles u.2.2 ∧ scan u = true

def schedule : List (Mark × Nat) :=
  (marks false).flatMap fun B =>
    ((List.range rows.length).filter fun k => sizes B == pattern k).map (fun k => (B,k))

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {P : Idx → Vec K} {i j : Idx}
    {T : Twins P i j} {H : T.Pairing}

theorem not_excluded (hc : Reduction.Compatible H) (hd : T.right.m.free = false)
    {k : Nat} (hk : k < rows.length) (he : markOf k = left T)
    {l : List Slice} (hl : ValidSlices l) :
    l.any (excludes (right T) k (classified (inputFrame k) H.sigma)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨⟨B,b,f⟩,hm,hq⟩ := List.any_eq_true.mp h
  simp only [excludes,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hq
  obtain ⟨⟨hB,hb⟩,hw⟩ := hq
  have eq := same_iff hB
  subst B b
  have q := List.all_eq_true.mp (hl _ hm) _ hw
  simp only [markOf,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some] at he
  simp only [inputFrame,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some] at q
  have bad := frame_reject hc hd (List.getElem_mem hk) he
  exact Bool.noConfusion (bad.symm.trans q)

theorem included {B : Mark} {k : Nat} {s : List Nat}
    {l : List Bundle} (hl : ValidBundles l) (h : l.any (includes B k s) = true) :
    accepted B k s = true := by
  obtain ⟨⟨C,b,f⟩,hm,hq⟩ := List.any_eq_true.mp h
  simp only [includes,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hq
  obtain ⟨⟨hC,hb⟩,hw⟩ := hq
  have eq := same_iff hC
  subst C b
  exact List.all_eq_true.mp (hl _ hm) _ hw

theorem run_cell (hc : Reduction.Compatible H) (hf : T.left.m.free = true)
    (hd : T.right.m.free = false) {k : Nat}
    (hk : k < rows.length) (he : markOf k = left T)
    {g : Group} (hg : g ∈ groups k) (hfr : classified (inputFrame k) H.sigma = g.1)
    (hσ : H.sigma ∈ g.2) {u : Cell} (hu : ValidCell u) (key : u.1 = (right T,k)) :
    ∃ e ∈ fd, e.Valid H := by
  obtain ⟨⟨B,b⟩,l,r⟩ := u
  obtain ⟨hB,hb⟩ := Prod.mk.inj key
  subst B b
  obtain ⟨hl,hr,ok⟩ := hu
  have h := List.all_eq_true.mp ok _ hg
  have bad := not_excluded hc hd hk he hl
  rw [hfr] at bad
  have q := (Bool.or_eq_true_iff.mp h).resolve_left (by exact fun e => Bool.noConfusion (bad.symm.trans e))
  exact accepted_sound hc hf hd hk he (included hr (List.all_eq_true.mp q _ hσ))

def restricted (A B : List Nat) : List (Mark × Nat) :=
  schedule.filter (fun d => A.contains (markOf d.2).1.rank && B.contains d.1.1.rank)

theorem assembled (A B : List Nat)
    (hfA : ∀ m : Model, m.rank ∈ A → m.free = true)
    (hdB : ∀ m : Model, m.rank ∈ B → m.free = false) (u : List Cell)
    (all : ∀ z ∈ u, ValidCell z) (keys : u.map Prod.fst = restricted A B) :
    SliceBranch fd K A B := by
  intro P i j T H hc _ hl hrank
  have hf := hfA _ hl
  have hd := hdB _ hrank
  have hleft : left T ∈ rows.map Prod.fst := by
    rw [first_marks]
    exact mark_mem hf T.left.mem
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hleft
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp hr
  have hA : markOf k = left T := by
    simp only [markOf,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some,eq,he]
  have hb : right T ∈ marks false := mark_mem hd T.right.mem
  have hσ : H.sigma ∈ orders (sizes (markOf k)) (sizes (right T)) := by
    rw [hA]
    exact H.order_mem
  obtain ⟨hs,g,hg,hfr,hp⟩ := grouped_order hk hb hσ
  have key : (right T,k) ∈ u.map Prod.fst := by
    rw [keys,restricted]
    apply List.mem_filter.mpr
    have hok : A.contains (markOf k).1.rank = true := by
      rw [hA]
      exact List.contains_iff_mem.mpr hl
    refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨hok,List.contains_iff_mem.mpr hrank⟩⟩
    apply List.mem_flatMap.mpr
    refine ⟨right T,hb,List.mem_map.mpr ⟨k,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hk,beq_iff_eq.mpr hs⟩
  obtain ⟨z,hz,heq⟩ := List.mem_map.mp key
  exact run_cell hc hf hd hk hA hg hfr hp (all _ hz) heq
end Circles.Space.Retained.FD.Sym
end

namespace Circles.Space.Retained.FD.Sym

def s30_0_0 : Slice := ((.c18_2528,0),0,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s30_2_0 : Slice := ((.c18_2528,0),2,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s30_7_0 : Slice := ((.c18_2528,0),7,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s31_1_0 : Slice := ((.c18_2528,3),1,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s31_1_12 : Slice := ((.c18_2528,3),1,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s31_5_0 : Slice := ((.c18_2528,3),5,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s30_0_0 : sliceOK s30_0_0 = true := by decide +kernel
  theorem ok_s30_2_0 : sliceOK s30_2_0 = true := by decide +kernel
  theorem ok_s30_7_0 : sliceOK s30_7_0 = true := by decide +kernel
  theorem ok_s31_1_0 : sliceOK s31_1_0 = true := by decide +kernel
  theorem ok_s31_1_12 : sliceOK s31_1_12 = true := by decide +kernel
  theorem ok_s31_5_0 : sliceOK s31_5_0 = true := by decide +kernel
end

def s31_5_12 : Slice := ((.c18_2528,3),5,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s31_6_0 : Slice := ((.c18_2528,3),6,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s31_6_12 : Slice := ((.c18_2528,3),6,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s32_1_0 : Slice := ((.c18_2528,6),1,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s32_1_12 : Slice := ((.c18_2528,6),1,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s32_5_0 : Slice := ((.c18_2528,6),5,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s31_5_12 : sliceOK s31_5_12 = true := by decide +kernel
  theorem ok_s31_6_0 : sliceOK s31_6_0 = true := by decide +kernel
  theorem ok_s31_6_12 : sliceOK s31_6_12 = true := by decide +kernel
  theorem ok_s32_1_0 : sliceOK s32_1_0 = true := by decide +kernel
  theorem ok_s32_1_12 : sliceOK s32_1_12 = true := by decide +kernel
  theorem ok_s32_5_0 : sliceOK s32_5_0 = true := by decide +kernel
end

def s32_5_12 : Slice := ((.c18_2528,6),5,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s32_6_0 : Slice := ((.c18_2528,6),6,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s32_6_12 : Slice := ((.c18_2528,6),6,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s33_0_0 : Slice := ((.c18_2528,9),0,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s33_2_0 : Slice := ((.c18_2528,9),2,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s33_7_0 : Slice := ((.c18_2528,9),7,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s32_5_12 : sliceOK s32_5_12 = true := by decide +kernel
  theorem ok_s32_6_0 : sliceOK s32_6_0 = true := by decide +kernel
  theorem ok_s32_6_12 : sliceOK s32_6_12 = true := by decide +kernel
  theorem ok_s33_0_0 : sliceOK s33_0_0 = true := by decide +kernel
  theorem ok_s33_2_0 : sliceOK s33_2_0 = true := by decide +kernel
  theorem ok_s33_7_0 : sliceOK s33_7_0 = true := by decide +kernel
end

def s78_0_0 : Slice := ((.c18_6056,0),0,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s78_2_0 : Slice := ((.c18_6056,0),2,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s78_7_0 : Slice := ((.c18_6056,0),7,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s79_0_0 : Slice := ((.c18_6056,1),0,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s79_2_0 : Slice := ((.c18_6056,1),2,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s79_7_0 : Slice := ((.c18_6056,1),7,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s78_0_0 : sliceOK s78_0_0 = true := by decide +kernel
  theorem ok_s78_2_0 : sliceOK s78_2_0 = true := by decide +kernel
  theorem ok_s78_7_0 : sliceOK s78_7_0 = true := by decide +kernel
  theorem ok_s79_0_0 : sliceOK s79_0_0 = true := by decide +kernel
  theorem ok_s79_2_0 : sliceOK s79_2_0 = true := by decide +kernel
  theorem ok_s79_7_0 : sliceOK s79_7_0 = true := by decide +kernel
end

def s80_1_0 : Slice := ((.c18_6056,2),1,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s80_1_12 : Slice := ((.c18_6056,2),1,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s80_5_0 : Slice := ((.c18_6056,2),5,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4]),(0,4,1,[2,3,5]),(0,4,2,[1,3,5])])

def s80_5_12 : Slice := ((.c18_6056,2),5,[(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s80_6_0 : Slice := ((.c18_6056,2),6,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s80_6_12 : Slice := ((.c18_6056,2),6,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s80_1_0 : sliceOK s80_1_0 = true := by decide +kernel
  theorem ok_s80_1_12 : sliceOK s80_1_12 = true := by decide +kernel
  theorem ok_s80_5_0 : sliceOK s80_5_0 = true := by decide +kernel
  theorem ok_s80_5_12 : sliceOK s80_5_12 = true := by decide +kernel
  theorem ok_s80_6_0 : sliceOK s80_6_0 = true := by decide +kernel
  theorem ok_s80_6_12 : sliceOK s80_6_12 = true := by decide +kernel
end

def s81_1_0 : Slice := ((.c18_6056,3),1,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s81_1_12 : Slice := ((.c18_6056,3),1,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s81_5_0 : Slice := ((.c18_6056,3),5,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s81_5_12 : Slice := ((.c18_6056,3),5,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s81_6_0 : Slice := ((.c18_6056,3),6,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s81_6_12 : Slice := ((.c18_6056,3),6,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s81_1_0 : sliceOK s81_1_0 = true := by decide +kernel
  theorem ok_s81_1_12 : sliceOK s81_1_12 = true := by decide +kernel
  theorem ok_s81_5_0 : sliceOK s81_5_0 = true := by decide +kernel
  theorem ok_s81_5_12 : sliceOK s81_5_12 = true := by decide +kernel
  theorem ok_s81_6_0 : sliceOK s81_6_0 = true := by decide +kernel
  theorem ok_s81_6_12 : sliceOK s81_6_12 = true := by decide +kernel
end

def s82_1_0 : Slice := ((.c18_6056,4),1,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s82_1_12 : Slice := ((.c18_6056,4),1,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s82_5_0 : Slice := ((.c18_6056,4),5,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s82_5_12 : Slice := ((.c18_6056,4),5,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s82_6_0 : Slice := ((.c18_6056,4),6,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s82_6_12 : Slice := ((.c18_6056,4),6,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s82_1_0 : sliceOK s82_1_0 = true := by decide +kernel
  theorem ok_s82_1_12 : sliceOK s82_1_12 = true := by decide +kernel
  theorem ok_s82_5_0 : sliceOK s82_5_0 = true := by decide +kernel
  theorem ok_s82_5_12 : sliceOK s82_5_12 = true := by decide +kernel
  theorem ok_s82_6_0 : sliceOK s82_6_0 = true := by decide +kernel
  theorem ok_s82_6_12 : sliceOK s82_6_12 = true := by decide +kernel
end

def s83_1_0 : Slice := ((.c18_6056,5),1,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s83_1_12 : Slice := ((.c18_6056,5),1,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s83_5_0 : Slice := ((.c18_6056,5),5,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4]),(0,4,1,[2,3,5])])

def s83_5_12 : Slice := ((.c18_6056,5),5,[(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s83_6_0 : Slice := ((.c18_6056,5),6,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s83_6_12 : Slice := ((.c18_6056,5),6,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s83_1_0 : sliceOK s83_1_0 = true := by decide +kernel
  theorem ok_s83_1_12 : sliceOK s83_1_12 = true := by decide +kernel
  theorem ok_s83_5_0 : sliceOK s83_5_0 = true := by decide +kernel
  theorem ok_s83_5_12 : sliceOK s83_5_12 = true := by decide +kernel
  theorem ok_s83_6_0 : sliceOK s83_6_0 = true := by decide +kernel
  theorem ok_s83_6_12 : sliceOK s83_6_12 = true := by decide +kernel
end

def s84_1_0 : Slice := ((.c18_6056,6),1,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s84_1_12 : Slice := ((.c18_6056,6),1,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s84_5_0 : Slice := ((.c18_6056,6),5,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s84_5_12 : Slice := ((.c18_6056,6),5,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s84_6_0 : Slice := ((.c18_6056,6),6,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s84_6_12 : Slice := ((.c18_6056,6),6,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s84_1_0 : sliceOK s84_1_0 = true := by decide +kernel
  theorem ok_s84_1_12 : sliceOK s84_1_12 = true := by decide +kernel
  theorem ok_s84_5_0 : sliceOK s84_5_0 = true := by decide +kernel
  theorem ok_s84_5_12 : sliceOK s84_5_12 = true := by decide +kernel
  theorem ok_s84_6_0 : sliceOK s84_6_0 = true := by decide +kernel
  theorem ok_s84_6_12 : sliceOK s84_6_12 = true := by decide +kernel
end

def s85_1_0 : Slice := ((.c18_6056,7),1,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s85_1_12 : Slice := ((.c18_6056,7),1,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s85_5_0 : Slice := ((.c18_6056,7),5,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s85_5_12 : Slice := ((.c18_6056,7),5,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s85_6_0 : Slice := ((.c18_6056,7),6,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s85_6_12 : Slice := ((.c18_6056,7),6,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s85_1_0 : sliceOK s85_1_0 = true := by decide +kernel
  theorem ok_s85_1_12 : sliceOK s85_1_12 = true := by decide +kernel
  theorem ok_s85_5_0 : sliceOK s85_5_0 = true := by decide +kernel
  theorem ok_s85_5_12 : sliceOK s85_5_12 = true := by decide +kernel
  theorem ok_s85_6_0 : sliceOK s85_6_0 = true := by decide +kernel
  theorem ok_s85_6_12 : sliceOK s85_6_12 = true := by decide +kernel
end

def s86_1_0 : Slice := ((.c18_6056,8),1,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s86_1_12 : Slice := ((.c18_6056,8),1,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s86_5_0 : Slice := ((.c18_6056,8),5,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s86_5_12 : Slice := ((.c18_6056,8),5,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

def s86_6_0 : Slice := ((.c18_6056,8),6,[(0,1,2,[3,4,5]),(0,1,3,[2,4,5]),(0,1,4,[2,3,5]),(0,1,5,[2,3,4]),(0,2,1,[3,4,5]),(0,2,3,[1,4,5]),(0,2,4,[1,3,5]),(0,2,5,[1,3,4]),(0,3,1,[2,4,5]),(0,3,2,[1,4,5]),(0,3,4,[1,2,5]),(0,3,5,[1,2,4])])

def s86_6_12 : Slice := ((.c18_6056,8),6,[(0,4,1,[2,3,5]),(0,4,2,[1,3,5]),(0,4,3,[1,2,5]),(0,4,5,[1,2,3]),(0,5,1,[2,3,4]),(0,5,2,[1,3,4]),(0,5,3,[1,2,4]),(0,5,4,[1,2,3])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s86_1_0 : sliceOK s86_1_0 = true := by decide +kernel
  theorem ok_s86_1_12 : sliceOK s86_1_12 = true := by decide +kernel
  theorem ok_s86_5_0 : sliceOK s86_5_0 = true := by decide +kernel
  theorem ok_s86_5_12 : sliceOK s86_5_12 = true := by decide +kernel
  theorem ok_s86_6_0 : sliceOK s86_6_0 = true := by decide +kernel
  theorem ok_s86_6_12 : sliceOK s86_6_12 = true := by decide +kernel
end

def s87_0_0 : Slice := ((.c18_6056,9),0,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s87_2_0 : Slice := ((.c18_6056,9),2,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s87_7_0 : Slice := ((.c18_6056,9),7,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s88_0_0 : Slice := ((.c18_6056,10),0,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s88_2_0 : Slice := ((.c18_6056,10),2,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

def s88_7_0 : Slice := ((.c18_6056,10),7,[(1,0,2,[3,4,5,6]),(2,0,1,[3,4,5,6]),(0,1,2,[3,4,5,6]),(2,1,0,[3,4,5,6]),(0,2,1,[3,4,5,6]),(1,2,0,[3,4,5,6])])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_s87_0_0 : sliceOK s87_0_0 = true := by decide +kernel
  theorem ok_s87_2_0 : sliceOK s87_2_0 = true := by decide +kernel
  theorem ok_s87_7_0 : sliceOK s87_7_0 = true := by decide +kernel
  theorem ok_s88_0_0 : sliceOK s88_0_0 = true := by decide +kernel
  theorem ok_s88_2_0 : sliceOK s88_2_0 = true := by decide +kernel
  theorem ok_s88_7_0 : sliceOK s88_7_0 = true := by decide +kernel
end

def l80_5_0 : Bundle := ((.c18_6056,2),5,[[0,1,2,3,4,5],[0,1,2,4,3,5],[0,3,2,1,4,5],[0,3,2,4,1,5],[0,4,2,1,3,5],[0,4,2,3,1,5]])

def l80_5_6 : Bundle := ((.c18_6056,2),5,[[0,2,3,4,5,1],[0,2,3,5,4,1],[0,4,3,2,5,1],[0,4,3,5,2,1],[0,5,3,2,4,1],[0,5,3,4,2,1]])

def l83_5_0 : Bundle := ((.c18_6056,5),5,[[0,2,3,4,5,1],[0,2,3,5,4,1],[0,4,3,2,5,1],[0,4,3,5,2,1],[0,5,3,2,4,1],[0,5,3,4,2,1]])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_l80_5_0 : bundleOK l80_5_0 = true := by decide +kernel
  theorem ok_l80_5_6 : bundleOK l80_5_6 = true := by decide +kernel
  theorem ok_l83_5_0 : bundleOK l83_5_0 = true := by decide +kernel
end

def c30_0 : Cell := (((.c18_2528,0),0),[s30_0_0],[])

def c30_2 : Cell := (((.c18_2528,0),2),[s30_2_0],[])

def c30_7 : Cell := (((.c18_2528,0),7),[s30_7_0],[])

def c31_1 : Cell := (((.c18_2528,3),1),[s31_1_0,s31_1_12],[])

def c31_5 : Cell := (((.c18_2528,3),5),[s31_5_0,s31_5_12],[])

def c31_6 : Cell := (((.c18_2528,3),6),[s31_6_0,s31_6_12],[])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_c30_0 : ValidCell c30_0 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s30_0_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s30_0_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c30_2 : ValidCell c30_2 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s30_2_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s30_2_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c30_7 : ValidCell c30_7 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s30_7_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s30_7_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c31_1 : ValidCell c31_1 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s31_1_0,s31_1_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s31_1_0,List.forall_mem_cons.mpr ⟨ok_s31_1_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c31_5 : ValidCell c31_5 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s31_5_0,s31_5_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s31_5_0,List.forall_mem_cons.mpr ⟨ok_s31_5_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c31_6 : ValidCell c31_6 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s31_6_0,s31_6_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s31_6_0,List.forall_mem_cons.mpr ⟨ok_s31_6_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
end

def c32_1 : Cell := (((.c18_2528,6),1),[s32_1_0,s32_1_12],[])

def c32_5 : Cell := (((.c18_2528,6),5),[s32_5_0,s32_5_12],[])

def c32_6 : Cell := (((.c18_2528,6),6),[s32_6_0,s32_6_12],[])

def c33_0 : Cell := (((.c18_2528,9),0),[s33_0_0],[])

def c33_2 : Cell := (((.c18_2528,9),2),[s33_2_0],[])

def c33_7 : Cell := (((.c18_2528,9),7),[s33_7_0],[])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_c32_1 : ValidCell c32_1 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s32_1_0,s32_1_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s32_1_0,List.forall_mem_cons.mpr ⟨ok_s32_1_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c32_5 : ValidCell c32_5 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s32_5_0,s32_5_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s32_5_0,List.forall_mem_cons.mpr ⟨ok_s32_5_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c32_6 : ValidCell c32_6 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s32_6_0,s32_6_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s32_6_0,List.forall_mem_cons.mpr ⟨ok_s32_6_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c33_0 : ValidCell c33_0 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s33_0_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s33_0_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c33_2 : ValidCell c33_2 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s33_2_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s33_2_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c33_7 : ValidCell c33_7 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s33_7_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s33_7_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
end

def c78_0 : Cell := (((.c18_6056,0),0),[s78_0_0],[])

def c78_2 : Cell := (((.c18_6056,0),2),[s78_2_0],[])

def c78_7 : Cell := (((.c18_6056,0),7),[s78_7_0],[])

def c79_0 : Cell := (((.c18_6056,1),0),[s79_0_0],[])

def c79_2 : Cell := (((.c18_6056,1),2),[s79_2_0],[])

def c79_7 : Cell := (((.c18_6056,1),7),[s79_7_0],[])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_c78_0 : ValidCell c78_0 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s78_0_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s78_0_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c78_2 : ValidCell c78_2 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s78_2_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s78_2_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c78_7 : ValidCell c78_7 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s78_7_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s78_7_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c79_0 : ValidCell c79_0 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s79_0_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s79_0_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c79_2 : ValidCell c79_2 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s79_2_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s79_2_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c79_7 : ValidCell c79_7 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s79_7_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s79_7_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
end

def c80_1 : Cell := (((.c18_6056,2),1),[s80_1_0,s80_1_12],[])

def c80_5 : Cell := (((.c18_6056,2),5),[s80_5_0,s80_5_12],[l80_5_0,l80_5_6])

def c80_6 : Cell := (((.c18_6056,2),6),[s80_6_0,s80_6_12],[])

def c81_1 : Cell := (((.c18_6056,3),1),[s81_1_0,s81_1_12],[])

def c81_5 : Cell := (((.c18_6056,3),5),[s81_5_0,s81_5_12],[])

def c81_6 : Cell := (((.c18_6056,3),6),[s81_6_0,s81_6_12],[])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_c80_1 : ValidCell c80_1 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s80_1_0,s80_1_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s80_1_0,List.forall_mem_cons.mpr ⟨ok_s80_1_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c80_5 : ValidCell c80_5 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s80_5_0,s80_5_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s80_5_0,List.forall_mem_cons.mpr ⟨ok_s80_5_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [l80_5_0,l80_5_6], bundleOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_l80_5_0,List.forall_mem_cons.mpr ⟨ok_l80_5_6,by intro z hz; contradiction⟩⟩
    · decide +kernel
  theorem ok_c80_6 : ValidCell c80_6 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s80_6_0,s80_6_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s80_6_0,List.forall_mem_cons.mpr ⟨ok_s80_6_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c81_1 : ValidCell c81_1 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s81_1_0,s81_1_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s81_1_0,List.forall_mem_cons.mpr ⟨ok_s81_1_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c81_5 : ValidCell c81_5 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s81_5_0,s81_5_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s81_5_0,List.forall_mem_cons.mpr ⟨ok_s81_5_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c81_6 : ValidCell c81_6 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s81_6_0,s81_6_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s81_6_0,List.forall_mem_cons.mpr ⟨ok_s81_6_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
end

def part0 : List Cell := [c30_0,c30_2,c30_7,c31_1,c31_5,c31_6,c32_1,c32_5,c32_6,c33_0,c33_2,c33_7,c78_0,c78_2,c78_7,c79_0,c79_2,c79_7,c80_1,c80_5,c80_6,c81_1,c81_5,c81_6]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
theorem ok_part0 : ∀ z ∈ part0, ValidCell z :=
  List.forall_mem_cons.mpr ⟨ok_c30_0,List.forall_mem_cons.mpr ⟨ok_c30_2,List.forall_mem_cons.mpr ⟨ok_c30_7,List.forall_mem_cons.mpr ⟨ok_c31_1,List.forall_mem_cons.mpr ⟨ok_c31_5,List.forall_mem_cons.mpr ⟨ok_c31_6,List.forall_mem_cons.mpr ⟨ok_c32_1,List.forall_mem_cons.mpr ⟨ok_c32_5,List.forall_mem_cons.mpr ⟨ok_c32_6,List.forall_mem_cons.mpr ⟨ok_c33_0,List.forall_mem_cons.mpr ⟨ok_c33_2,List.forall_mem_cons.mpr ⟨ok_c33_7,List.forall_mem_cons.mpr ⟨ok_c78_0,List.forall_mem_cons.mpr ⟨ok_c78_2,List.forall_mem_cons.mpr ⟨ok_c78_7,List.forall_mem_cons.mpr ⟨ok_c79_0,List.forall_mem_cons.mpr ⟨ok_c79_2,List.forall_mem_cons.mpr ⟨ok_c79_7,List.forall_mem_cons.mpr ⟨ok_c80_1,List.forall_mem_cons.mpr ⟨ok_c80_5,List.forall_mem_cons.mpr ⟨ok_c80_6,List.forall_mem_cons.mpr ⟨ok_c81_1,List.forall_mem_cons.mpr ⟨ok_c81_5,List.forall_mem_cons.mpr ⟨ok_c81_6,by intro z hz; contradiction⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def c82_1 : Cell := (((.c18_6056,4),1),[s82_1_0,s82_1_12],[])

def c82_5 : Cell := (((.c18_6056,4),5),[s82_5_0,s82_5_12],[])

def c82_6 : Cell := (((.c18_6056,4),6),[s82_6_0,s82_6_12],[])

def c83_1 : Cell := (((.c18_6056,5),1),[s83_1_0,s83_1_12],[])

def c83_5 : Cell := (((.c18_6056,5),5),[s83_5_0,s83_5_12],[l83_5_0])

def c83_6 : Cell := (((.c18_6056,5),6),[s83_6_0,s83_6_12],[])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_c82_1 : ValidCell c82_1 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s82_1_0,s82_1_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s82_1_0,List.forall_mem_cons.mpr ⟨ok_s82_1_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c82_5 : ValidCell c82_5 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s82_5_0,s82_5_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s82_5_0,List.forall_mem_cons.mpr ⟨ok_s82_5_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c82_6 : ValidCell c82_6 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s82_6_0,s82_6_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s82_6_0,List.forall_mem_cons.mpr ⟨ok_s82_6_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c83_1 : ValidCell c83_1 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s83_1_0,s83_1_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s83_1_0,List.forall_mem_cons.mpr ⟨ok_s83_1_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c83_5 : ValidCell c83_5 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s83_5_0,s83_5_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s83_5_0,List.forall_mem_cons.mpr ⟨ok_s83_5_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [l83_5_0], bundleOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_l83_5_0,by intro z hz; contradiction⟩
    · decide +kernel
  theorem ok_c83_6 : ValidCell c83_6 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s83_6_0,s83_6_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s83_6_0,List.forall_mem_cons.mpr ⟨ok_s83_6_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
end

def c84_1 : Cell := (((.c18_6056,6),1),[s84_1_0,s84_1_12],[])

def c84_5 : Cell := (((.c18_6056,6),5),[s84_5_0,s84_5_12],[])

def c84_6 : Cell := (((.c18_6056,6),6),[s84_6_0,s84_6_12],[])

def c85_1 : Cell := (((.c18_6056,7),1),[s85_1_0,s85_1_12],[])

def c85_5 : Cell := (((.c18_6056,7),5),[s85_5_0,s85_5_12],[])

def c85_6 : Cell := (((.c18_6056,7),6),[s85_6_0,s85_6_12],[])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_c84_1 : ValidCell c84_1 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s84_1_0,s84_1_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s84_1_0,List.forall_mem_cons.mpr ⟨ok_s84_1_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c84_5 : ValidCell c84_5 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s84_5_0,s84_5_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s84_5_0,List.forall_mem_cons.mpr ⟨ok_s84_5_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c84_6 : ValidCell c84_6 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s84_6_0,s84_6_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s84_6_0,List.forall_mem_cons.mpr ⟨ok_s84_6_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c85_1 : ValidCell c85_1 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s85_1_0,s85_1_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s85_1_0,List.forall_mem_cons.mpr ⟨ok_s85_1_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c85_5 : ValidCell c85_5 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s85_5_0,s85_5_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s85_5_0,List.forall_mem_cons.mpr ⟨ok_s85_5_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c85_6 : ValidCell c85_6 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s85_6_0,s85_6_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s85_6_0,List.forall_mem_cons.mpr ⟨ok_s85_6_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
end

def c86_1 : Cell := (((.c18_6056,8),1),[s86_1_0,s86_1_12],[])

def c86_5 : Cell := (((.c18_6056,8),5),[s86_5_0,s86_5_12],[])

def c86_6 : Cell := (((.c18_6056,8),6),[s86_6_0,s86_6_12],[])

def c87_0 : Cell := (((.c18_6056,9),0),[s87_0_0],[])

def c87_2 : Cell := (((.c18_6056,9),2),[s87_2_0],[])

def c87_7 : Cell := (((.c18_6056,9),7),[s87_7_0],[])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_c86_1 : ValidCell c86_1 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s86_1_0,s86_1_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s86_1_0,List.forall_mem_cons.mpr ⟨ok_s86_1_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c86_5 : ValidCell c86_5 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s86_5_0,s86_5_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s86_5_0,List.forall_mem_cons.mpr ⟨ok_s86_5_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c86_6 : ValidCell c86_6 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s86_6_0,s86_6_12], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s86_6_0,List.forall_mem_cons.mpr ⟨ok_s86_6_12,by intro z hz; contradiction⟩⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c87_0 : ValidCell c87_0 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s87_0_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s87_0_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c87_2 : ValidCell c87_2 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s87_2_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s87_2_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c87_7 : ValidCell c87_7 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s87_7_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s87_7_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
end

def c88_0 : Cell := (((.c18_6056,10),0),[s88_0_0],[])

def c88_2 : Cell := (((.c18_6056,10),2),[s88_2_0],[])

def c88_7 : Cell := (((.c18_6056,10),7),[s88_7_0],[])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
mutual
  theorem ok_c88_0 : ValidCell c88_0 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s88_0_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s88_0_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c88_2 : ValidCell c88_2 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s88_2_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s88_2_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
  theorem ok_c88_7 : ValidCell c88_7 := by
    refine ⟨?_,?_,?_⟩
    · change ∀ z ∈ [s88_7_0], sliceOK z = true
      exact List.forall_mem_cons.mpr ⟨ok_s88_7_0,by intro z hz; contradiction⟩
    · change ∀ z ∈ [], bundleOK z = true
      exact by intro z hz; contradiction
    · decide +kernel
end

def part1 : List Cell := [c82_1,c82_5,c82_6,c83_1,c83_5,c83_6,c84_1,c84_5,c84_6,c85_1,c85_5,c85_6,c86_1,c86_5,c86_6,c87_0,c87_2,c87_7,c88_0,c88_2,c88_7]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
theorem ok_part1 : ∀ z ∈ part1, ValidCell z :=
  List.forall_mem_cons.mpr ⟨ok_c82_1,List.forall_mem_cons.mpr ⟨ok_c82_5,List.forall_mem_cons.mpr ⟨ok_c82_6,List.forall_mem_cons.mpr ⟨ok_c83_1,List.forall_mem_cons.mpr ⟨ok_c83_5,List.forall_mem_cons.mpr ⟨ok_c83_6,List.forall_mem_cons.mpr ⟨ok_c84_1,List.forall_mem_cons.mpr ⟨ok_c84_5,List.forall_mem_cons.mpr ⟨ok_c84_6,List.forall_mem_cons.mpr ⟨ok_c85_1,List.forall_mem_cons.mpr ⟨ok_c85_5,List.forall_mem_cons.mpr ⟨ok_c85_6,List.forall_mem_cons.mpr ⟨ok_c86_1,List.forall_mem_cons.mpr ⟨ok_c86_5,List.forall_mem_cons.mpr ⟨ok_c86_6,List.forall_mem_cons.mpr ⟨ok_c87_0,List.forall_mem_cons.mpr ⟨ok_c87_2,List.forall_mem_cons.mpr ⟨ok_c87_7,List.forall_mem_cons.mpr ⟨ok_c88_0,List.forall_mem_cons.mpr ⟨ok_c88_2,List.forall_mem_cons.mpr ⟨ok_c88_7,by intro z hz; contradiction⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def cells : List Cell := (part0 ++ part1)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32768 in
theorem complete : cells.map Prod.fst = restricted [0,2] [7,13] := by rfl

theorem join_valid {l r : List Cell} (hl : ∀ z ∈ l, ValidCell z)
    (hr : ∀ z ∈ r, ValidCell z) : ∀ z ∈ l ++ r, ValidCell z := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact hl z h
  · exact hr z h

theorem valid_all : ∀ z ∈ cells, ValidCell z :=
  (join_valid ok_part0 ok_part1)

end Circles.Space.Retained.FD.Sym

namespace Circles.Space.Retained.FD

theorem coverage {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] :
    SliceBranch fd K [0,2] [7,13] := by
  refine Sym.assembled [0,2] [7,13] ?_ ?_ Sym.cells Sym.valid_all Sym.complete
  · intro m
    cases m <;> decide
  · intro m
    cases m <;> decide

end Circles.Space.Retained.FD

namespace Circles.Space.Retained.Sync
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem no_rows :
    allMatches.all (fun e => decide (¬(e.a.1.rank ∈ [0, 2] ∧ e.b.1.rank ∈ [7, 13]))) = true := by
  decide +kernel

theorem tail {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] :
    FinishedOn K 53 [0, 2] [7, 13] := by
  rintro Q u v q T H _ _ ha hb ⟨e,he,hv⟩
  have hit : e.a.1.rank ∈ [0, 2] ∧ e.b.1.rank ∈ [7, 13] := by
    rw [hv.1,hv.2.1]
    exact ⟨ha,hb⟩
  exact False.elim ((_root_.of_decide_eq_true (List.all_eq_true.mp no_rows e he)) hit)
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
  ∀ x y : Nat, x ≤ y → y < 17 → x ∈ ([0,2] : List Nat) → y ∈ ([7,13] : List Nat) →
    mark i ranked[x]! → mark j ranked[y]! → m ≤ 53

end Circles.Space.Retained.Projected

open Circles.Space.Retained.Projected in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H3_R1_H2_R1.H3 := by
  change realSlice @realCard
  rw [realCard_eq]
  exact fun _ _ _ hsplit hne _ _ hs sep full _ _ hxy hy hxA hyB hi hj =>
    slice_bound hsplit hne hs sep full hxy hy hi hj hxA hyB
      (Circles.Space.Retained.FD.coverage (K:=ℝ)) (Circles.Space.Retained.fd_in_all) (Circles.Space.Retained.Sync.tail (K:=ℝ))
