import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H2_R1_H1_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/- SPDX-License-Identifier: MIT -/
/- Ranks [0] × [2], with the left rank at most the right rank. -/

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

def activeSlice : List Nat := [0, 2]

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
  · exact ⟨check_p18_4701.1,check_p18_4701.2.1,fun _ => check_p18_4701.2.2⟩
  · exact ⟨check_p18_5241.1,check_p18_5241.2,fun hact => False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_5243.1,check_p18_5243.2,fun hact => False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_5253.1,check_p18_5253.2,fun hact => False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)⟩
  · exact ⟨check_p18_6056.1,check_p18_6056.2,fun hact => False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)⟩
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
  · exact False.elim ((by decide +kernel : Model.c18_2528.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) ha)
  · exact C18_4701.covered
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) ha)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) ha)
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
  private theorem test_c18_4701 : ∀ r, Model.c18_4701.test r := by decide +kernel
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
  · exact False.elim ((by decide +kernel : Model.c18_2528.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)
  · exact test_c18_4701
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)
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
  private theorem enum_c18_4701 : ∀ r, Model.c18_4701.enum r := by decide +kernel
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
  · exact False.elim ((by decide +kernel : Model.c18_2528.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)
  · exact enum_c18_4701
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)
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

theorem SortedBound.of_slice (hm : m.rank ∈ ([0] : List Nat)) (hn : n.rank ∈ ([2] : List Nat)) (ho : m.rank ≤ n.rank)
    (hb : SliceBranch table K ([0] : List Nat) ([2] : List Nat)) (inc : ∀ z ∈ table, z ∈ allMatches)
    (ht : FinishedOn K 53 ([0] : List Nat) ([2] : List Nat)) : SortedBound K m n := by
  have ha : ∀ i ∈ ([0] : List Nat), i ∈ activeSlice := by
    intro i hi
    simp [activeSlice] at hi ⊢ <;> omega
  have hb' : ∀ i ∈ ([2] : List Nat), i ∈ activeSlice := by
    intro i hi
    simp [activeSlice] at hi ⊢ <;> omega
  refine ⟨ha _ hm,hb' _ hn,?_⟩
  intro Q u v q T H hc hs hr
  have e : T.left.m.rank = m.rank ∧ T.right.m.rank = n.rank := by
    have := Twins.orderedRank hs
    rcases hr with h|h
    · exact h
    · omega
  have l : T.left.m.rank ∈ ([0] : List Nat) := e.1.symm ▸ hm
  have r : T.right.m.rank ∈ ([2] : List Nat) := e.2.symm ▸ hn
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
    (hxA : x ∈ ([0] : List Nat)) (hyB : y ∈ ([2] : List Nat))
    (branch : SliceBranch tbl K ([0] : List Nat) ([2] : List Nat))
    (inc : ∀ z ∈ tbl, z ∈ allMatches) (tail : FinishedOn K 53 ([0] : List Nat) ([2] : List Nat)) :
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
def m0 : Data := ⟨0,[0,1,6,16,25,24,14,4],[[[],[-1],[0,0,0,1],[0,0,1,2],[-1,-2],[-1,-3,-3,-2],[0,1]],[[1],[],[1,2,2],[1,2,2],[0,1],[-1,-2,-2],[1]],[[0,0,0,-1],[-1,-2,-2],[],[0,0,1,3,4,2],[-1,-4,-6,-4,-1],[-1,-5,-11,-13,-8,-2],[0,1,2,1]],[[0,0,-1,-2],[-1,-2,-2],[0,0,-1,-3,-4,-2],[],[-1,-4,-6,-5,-2],[-1,-5,-10,-10,-4],[0,1,1]],[[1,2],[0,-1],[1,4,6,4,1],[1,4,6,5,2],[],[-1,-5,-9,-7,-2],[1,2,1]],[[1,3,3,2],[1,2,2],[1,5,11,13,8,2],[1,5,10,10,4],[1,5,9,7,2],[],[1,2,1]],[[0,-1],[-1],[0,-1,-2,-1],[0,-1,-1],[-1,-2,-1],[-1,-2,-1],[]]],[([],[]),([],[]),([],[]),([1,2],[0,1]),([-1,-4,-6,-4,0],[0,0,0,0,1]),([1,3,3,2],[0,0,0,1]),([1,2,2],[0,0,1])]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def m1 : Data := ⟨1,[0,1,6,16,25,24,14,4],[[[],[0,-1,-1],[0,1,1,1],[0,0,0,1,2,2,1],[0,0,0,0,0,1,1],[0,0,0,1]],[[0,1,1],[],[1],[0,1,2,1],[0,1,2,1],[1]],[[0,-1,-1,-1],[-1],[],[0,-1,-1,-1],[0,-1,-2,-2],[-1]],[[0,0,0,-1,-2,-2,-1],[0,-1,-2,-1],[0,1,1,1],[],[0,0,0,-1,-3,-3,-1],[0,0,-1]],[[0,0,0,0,0,-1,-1],[0,-1,-2,-1],[0,1,2,2],[0,0,0,1,3,3,1],[],[0,0,0,1]],[[0,0,0,-1],[-1],[1],[0,0,1],[0,0,0,-1],[]]],[([],[]),([],[]),([],[]),([0,1],[1,1]),([0,0,0,1],[1,2,2,1]),([0,0,1],[1,1,1])]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def m2 : Data := ⟨2,[0,1,6,16,25,24,14,4],[[[],[0,0,0,0,-1,-1],[0,1,1],[0,0,0,0,0,-1,-1],[0,1,1],[0,-1,-1,-1],[0,0,0,0,-1]],[[0,0,0,0,1,1],[],[-1,-5,-10,-10,-4],[0,0,0,0,1,4,7,6,2],[-1,-5,-10,-10,-5,-1],[1,5,11,13,8,2],[0,0,0,1,4,5,2]],[[0,-1,-1],[1,5,10,10,4],[],[0,0,1,3,4,2],[0,1,1],[1,2,2],[0,0,1,2]],[[0,0,0,0,0,1,1],[0,0,0,0,-1,-4,-7,-6,-2],[0,0,-1,-3,-4,-2],[],[0,0,-1,-3,-4,-3,-1],[0,0,1,3,4,2],[0,0,0,0,0,1,1]],[[0,-1,-1],[1,5,10,10,5,1],[0,-1,-1],[0,0,1,3,4,3,1],[],[1,3,3,1],[0,0,1,2,1]],[[0,1,1,1],[-1,-5,-11,-13,-8,-2],[-1,-2,-2],[0,0,-1,-3,-4,-2],[-1,-3,-3,-1],[],[0,0,-1,-1]],[[0,0,0,0,1],[0,0,0,-1,-4,-5,-2],[0,0,-1,-2],[0,0,0,0,0,-1,-1],[0,0,-1,-2,-1],[0,0,1,1],[]]],[([],[]),([],[]),([],[]),([1,2],[1,1]),([1,4,6,4,0],[1,4,6,4,1]),([1,3,3,2],[1,3,3,1]),([1,2,2],[1,2,1])]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def m5 : Data := ⟨5,[0,4,14,24,25,16,6,1],[[[],[0,0,-1],[0,-2,-3,-1],[0,0,1,2,1],[2,2,1],[0,2,3,3,1]],[[0,0,1],[],[0,-1],[0,0,1],[1],[0,1,1]],[[0,2,3,1],[0,1],[],[0,1,1],[1],[0,2,1]],[[0,0,-1,-2,-1],[0,0,-1],[0,-1,-1],[],[1],[0,1]],[[-2,-2,-1],[-1],[-1],[-1],[],[-1]],[[0,-2,-3,-3,-1],[0,-1,-1],[0,-2,-1],[0,-1],[1],[]]],[([],[]),([],[]),([],[]),([1,1],[2,1]),([2,2,1],[2,3,1]),([1,1,1],[1,2,1])]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def m6 : Data := ⟨6,[0,4,14,24,25,16,6,1],[[[],[1,1],[1,3,4,3,1],[-1,-1,-1],[-2,-2,-1],[-1,-3,-3,-1]],[[-1,-1],[],[0,1,1],[-1],[-1],[-1,-1]],[[-1,-3,-4,-3,-1],[0,-1,-1],[],[-1,-1,-1],[-1],[-1,-2,-1]],[[1,1,1],[1],[1,1,1],[],[-1],[0,-1]],[[2,2,1],[1],[1],[1],[],[1]],[[1,3,3,1],[1,1],[1,2,1],[0,1],[-1],[]]],[([],[]),([],[]),([],[]),([0,1],[1,1]),([0,2,2,1],[1,2,2,1]),([0,1,1],[1,1,1])]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def m7 : Data := ⟨7,[0,4,14,24,25,16,6,1],[[[],[0,0,1],[0,2,3,1],[0,0,-1,-2,-1],[-2,-2,-1],[2,2,1],[0,2,3,1]],[[0,0,-1],[],[0,-1,-2,-1],[0,0,1,2,1],[1,1],[-1,-1,-1],[0,-1,-1]],[[0,-2,-3,-1],[0,1,2,1],[],[0,1,3,3,1],[-1,-3,-3,-1],[1,1],[0,2,5,4,1]],[[0,0,1,2,1],[0,0,-1,-2,-1],[0,-1,-3,-3,-1],[],[1,3,4,3,1],[-1,-3,-3,-1],[0,-1,-4,-6,-4,-1]],[[2,2,1],[-1,-1],[1,3,3,1],[-1,-3,-4,-3,-1],[],[2,2,1],[-1,-1]],[[-2,-2,-1],[1,1,1],[-1,-1],[1,3,3,1],[-2,-2,-1],[],[1,3,3,1]],[[0,-2,-3,-1],[0,1,1],[0,-2,-5,-4,-1],[0,1,4,6,4,1],[1,1],[-1,-3,-3,-1],[]]],[([],[]),([],[]),([],[]),([1,1],[2,1]),([2,2,1],[2,1,0]),([2,4,3,1],[2,3,3,1]),([1,1],[1,0])]⟩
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
def q0 : Points := [⟨[1],[1],[]⟩,⟨[1],[],[]⟩,⟨[],[1],[]⟩,⟨[],[],[1]⟩,⟨[1,3,4,2],[0,1,2,2],[0,1,2,1]⟩,⟨[1],[1],[1]⟩,⟨[1,3,3,1],[0,1,1,1],[0,1,2,1]⟩,⟨[1,1],[0,1],[0,1]⟩,⟨[1,3,3,1],[0,1,1,1],[0,1,1]⟩,⟨[1,2,1],[1,1,1],[1,2,1]⟩,⟨[1,2,2],[],[0,1,1]⟩,⟨[],[1,2,2],[1,2,1]⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem source0 : represents q0 .c18_4701 K := by
  intro t i
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨ev [-1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev,show (3:V).val=3 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev,show (4:V).val=4 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev,show (5:V).val=5 from rfl] <;> grind
  · refine ⟨ev [0,1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev,show (6:V).val=6 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev,show (7:V).val=7 from rfl] <;> grind
  · refine ⟨ev [0,1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev,show (8:V).val=8 from rfl] <;> grind
  · refine ⟨ev [0,0,1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev,show (9:V).val=9 from rfl] <;> grind
  · refine ⟨ev [0,1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev,show (10:V).val=10 from rfl] <;> grind
  · refine ⟨ev [0,1] t, ?_⟩
    simp [Model.points,C18_4701.table,ExactNormalize.scalar,ev3,pts,q0,ev,show (11:V).val=11 from rfl] <;> grind
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def q5 : Points := [⟨[1],[1],[]⟩,⟨[1],[],[]⟩,⟨[],[1],[]⟩,⟨[],[],[1]⟩,⟨[1],[1,1],[1]⟩,⟨[0,-1],[0,-1,-1],[1]⟩,⟨[1],[1],[1]⟩,⟨[0,-1],[],[1]⟩,⟨[1,1,1],[1,1],[1]⟩,⟨[1,1,1],[1,1],[2,2,1]⟩,⟨[1,1,1],[1],[1]⟩,⟨[],[0,-1,-1],[1]⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem source5 : represents q5 .c19_488 K := by
  intro t i
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨ev [-1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev,show (3:V).val=3 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev,show (4:V).val=4 from rfl] <;> grind
  · refine ⟨ev [-1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev,show (5:V).val=5 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev,show (6:V).val=6 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev,show (7:V).val=7 from rfl] <;> grind
  · refine ⟨ev [-1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev,show (8:V).val=8 from rfl] <;> grind
  · refine ⟨ev [0,0,1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev,show (9:V).val=9 from rfl] <;> grind
  · refine ⟨ev [-1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev,show (10:V).val=10 from rfl] <;> grind
  · refine ⟨ev [1] t, ?_⟩
    simp [Model.points,C19_488.table,ExactNormalize.scalar,ev3,pts,q5,ev,show (11:V).val=11 from rfl] <;> grind
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame0 : assertChart q0 .c18_4701 0 m0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem good0 : Correct m0 K := chart source0 frame0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame1 : assertChart q0 .c18_4701 1 m1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem good1 : Correct m1 K := chart source0 frame1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame2 : assertChart q0 .c18_4701 8 m2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem good2 : Correct m2 K := chart source0 frame2



set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame5 : assertChart q5 .c19_488 0 m5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem good5 : Correct m5 K := chart source5 frame5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame6 : assertChart q5 .c19_488 1 m6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem good6 : Correct m6 K := chart source5 frame6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame7 : assertChart q5 .c19_488 9 m7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem good7 : Correct m7 K := chart source5 frame7


end Circles.FreeFree
end

-- From exactFFParts.lean
section
namespace Circles.FreeFree
def cg0 : Guess := ⟨([-1,-1],[1,1,1]),[0,0,-1,-2,-1]⟩
def cg1 : Guess := ⟨([-1],[1,2,1]),[0,2,5,4,1]⟩
def cg2 : Guess := ⟨([-1,-2,-1],[1]),[0,-2,-5,-4,-1]⟩
def cg3 : Guess := ⟨([-1,-1,-1],[1,1]),[0,0,1,2,1]⟩
def cg4 : Guess := ⟨([1,2,2,1],[1]),[1,2,1]⟩
def cg5 : Guess := ⟨([1,2,3,2,1],[1,2,1]),[-1,-2,-1]⟩
def cg6 : Guess := ⟨([1,1,1],[1,3,3,1]),[-1,-1]⟩
def cg7 : Guess := ⟨([1],[1,2,2,1]),[1,2,1]⟩
def cg8 : Guess := ⟨([1,1,1],[1,3,3,1]),[1,3,3,1]⟩
def cg9 : Guess := ⟨([1],[1,4,6,4,1]),[1,2,1]⟩
def cg10 : Guess := ⟨([1,2,1],[1,2,3,2,1]),[-1,-2,-1]⟩
def cg11 : Guess := ⟨([1,3,3,1],[1,1,1]),[1,3,3,1]⟩
def cg12 : Guess := ⟨([1],[1,2,2,1]),[-1,-4,-6,-4,-1]⟩
def cg13 : Guess := ⟨([1,3,3,1],[1,1,1]),[-1,-1]⟩
def cg14 : Guess := ⟨([1,4,6,4,1],[1]),[1,2,1]⟩
def cg15 : Guess := ⟨([1,2,2,1],[1]),[-1,-4,-6,-4,-1]⟩
def cg16 : Guess := ⟨([2,2,1],[1,1]),[0,0,-1,-2,-1]⟩
def cg17 : Guess := ⟨([2,2,1],[1,1,1]),[0,0,1,2,1]⟩
def cg18 : Guess := ⟨([-2,-1],[0,1,1]),[0,1,2,1]⟩
def cg19 : Guess := ⟨([0,-1,-1],[2,1]),[0,-1,-2,-1]⟩
def cg20 : Guess := ⟨([0,1,2,1],[2,3,3,1]),[0,-1,-3,-3,-1]⟩
def cg21 : Guess := ⟨([-2,-1],[0,1,1]),[0,-1,-4,-6,-4,-1]⟩
def cg22 : Guess := ⟨([0,1,2,1],[2,3,3,1]),[0,1,1]⟩
def cg23 : Guess := ⟨([0,-1,-1],[2,1]),[0,1,4,6,4,1]⟩
def cg24 : Guess := ⟨([2,3,3,1],[0,1,2,1]),[0,-1,-3,-3,-1]⟩
def cg25 : Guess := ⟨([2,3,3,1],[0,1,2,1]),[0,1,1]⟩
def cg26 : Guess := ⟨([-2,-3,-3,-1],[0,1]),[0,1,3,3,1]⟩
def cg27 : Guess := ⟨([0,-1],[2,3,3,1]),[0,-1,-3,-3,-1]⟩
def cg28 : Guess := ⟨([-2,-3,-3,-1],[0,1]),[0,-1,-1]⟩
def cg29 : Guess := ⟨([0,-1],[2,3,3,1]),[0,1,1]⟩
def cg30 : Guess := ⟨([2,3,1],[0,1]),[0,-1,-1]⟩
def cg31 : Guess := ⟨([0,1],[2,3,1]),[0,-1,-1]⟩
def cg32 : Guess := ⟨([0,1],[2,3,1]),[0,1,3,3,1]⟩
def cg33 : Guess := ⟨([2,3,1],[0,1]),[0,1,3,3,1]⟩
def cg34 : Guess := ⟨([1,1],[2,1]),[0,0,0,-1,-1]⟩
def cg35 : Guess := ⟨([1,1,1],[1,2,1]),[0,0,-2,-1]⟩
def cg36 : Guess := ⟨([2,1],[1,1]),[0,0,0,-1,-1]⟩
def cg37 : Guess := ⟨([2,2,1],[1,2,1]),[0,0,1]⟩
def cg38 : Guess := ⟨([2,3,3,1],[1,3,3,1]),[0,0,0,1]⟩
def cg39 : Guess := ⟨([2,3,1],[2,2,1]),[0,-1]⟩
def cg40 : Guess := ⟨([1,2,1],[2,2,1]),[0,0,1]⟩
def cg41 : Guess := ⟨([2,3,3,1],[2,4,3,1]),[0,1]⟩
def cg42 : Guess := ⟨([1,2,1],[1,1,1]),[0,0,-2,-1]⟩
def cg43 : Guess := ⟨([1,3,3,1],[2,3,3,1]),[0,0,0,1]⟩
def cg44 : Guess := ⟨([2,4,3,1],[2,3,3,1]),[0,1]⟩
def cg45 : Guess := ⟨([-1,-1],[1]),[0,0,0,-1,-1]⟩
def cg46 : Guess := ⟨([-1,-1,-1],[0,1]),[0,0,-2,-1]⟩
def cg47 : Guess := ⟨([-1],[1,1]),[0,0,0,1,1]⟩
def cg48 : Guess := ⟨([2,2,1],[0,1,1]),[0,1,1]⟩
def cg49 : Guess := ⟨([0,-1],[2,2,1]),[0,1]⟩
def cg50 : Guess := ⟨([0,1,1],[2,2,1]),[0,1,1]⟩
def cg51 : Guess := ⟨([1,1,1],[2,2,1]),[0,2,1]⟩
def cg52 : Guess := ⟨([0,-1],[1,1,1]),[0,0,2,1]⟩
def cg53 : Guess := ⟨([0,1,1],[1,1,1]),[0,0,2,3,1]⟩
def cg54 : Guess := ⟨([2,2,1],[1,1,1]),[0,2,1]⟩
def cg55 : Guess := ⟨([2,1],[1]),[0,0,0,1,1]⟩
def cg56 : Guess := ⟨([2,2,1],[1]),[0,0,-1]⟩
def cg57 : Guess := ⟨([2,3,3,1],[1]),[0,0,0,-1]⟩
def cg58 : Guess := ⟨([1],[2,1]),[0,0,0,1,1]⟩
def cg59 : Guess := ⟨([1,1,1],[1]),[0,0,-2,-3,-1]⟩
def cg60 : Guess := ⟨([1],[2,2,1]),[0,0,-1]⟩
def cg61 : Guess := ⟨([2,1],[2,2,1]),[0,-1,-1]⟩
def cg62 : Guess := ⟨([2,3,3,1],[2,2,1]),[0,1]⟩
def cg63 : Guess := ⟨([1],[2,3,3,1]),[0,0,0,-1]⟩
def cg64 : Guess := ⟨([1],[1,1,1]),[0,0,-2,-3,-1]⟩
def cg65 : Guess := ⟨([2,2,1],[2,3,3,1]),[0,1]⟩
def cg66 : Guess := ⟨([2,3,1],[0,1]),[0,1]⟩
def cg67 : Guess := ⟨([-1,-2,-1],[1]),[0,0,1]⟩
def cg68 : Guess := ⟨([-2,-3,-3,-1],[0,1]),[0,1]⟩
def cg69 : Guess := ⟨([0,1],[2,3,1]),[0,1]⟩
def cg70 : Guess := ⟨([0,-1,-1],[2,1]),[0,1,1]⟩
def cg71 : Guess := ⟨([-1,-1,-1],[1,1]),[0,2,1]⟩
def cg72 : Guess := ⟨([-1],[1,2,1]),[0,0,-1]⟩
def cg73 : Guess := ⟨([-2,-1],[0,1,1]),[0,-1,-1]⟩
def cg74 : Guess := ⟨([2,3,3,1],[0,1,2,1]),[0,-1]⟩
def cg75 : Guess := ⟨([0,-1],[2,3,3,1]),[0,-1]⟩
def cg76 : Guess := ⟨([-1,-1],[1,1,1]),[0,-2,-1]⟩
def cg77 : Guess := ⟨([0,1,2,1],[2,3,3,1]),[0,-1]⟩
def cg78 : Guess := ⟨([1,2,1],[0,1]),[0,0,2,1]⟩
def cg79 : Guess := ⟨([-1,-3,-3,-1],[1]),[0,0,0,1]⟩
def cg80 : Guess := ⟨([0,1],[1,2,1]),[0,0,2,1]⟩
def cg81 : Guess := ⟨([0,-1,-1],[1]),[0,0,2,3,1]⟩
def cg82 : Guess := ⟨([2,2,1],[1,1]),[0,-2,-1]⟩
def cg83 : Guess := ⟨([-1],[1,3,3,1]),[0,0,0,-1]⟩
def cg84 : Guess := ⟨([-1],[0,1,1]),[0,0,-2,-3,-1]⟩
def cg85 : Guess := ⟨([0,1],[2,4,3,1]),[0,-1]⟩
def cg86 : Guess := ⟨([1,1],[2,2,1]),[0,-2,-1]⟩
def cg87 : Guess := ⟨([0,-1,-2,-1],[2,2,1]),[0,-1]⟩
def cg88 : Guess := ⟨([0,1],[1,1]),[-1,-2,-2,-1]⟩
def cg89 : Guess := ⟨([2,2,1],[1,1,1]),[1]⟩
def cg90 : Guess := ⟨([1,2,2,1],[0,2,2,1]),[-1,-1]⟩
def cg91 : Guess := ⟨([1,1,1],[2,2,1]),[1]⟩
def cg92 : Guess := ⟨([1,2,1],[2,2,1]),[1,1]⟩
def cg93 : Guess := ⟨([1,1,1],[0,1,1]),[-1,-3,-3,-1]⟩
def cg94 : Guess := ⟨([1,1,1],[1,2,1]),[1,1]⟩
def cg95 : Guess := ⟨([0,-1],[1]),[-1,-2,-2,-1]⟩
def cg96 : Guess := ⟨([0,-2,-2,-1],[1]),[-1,-1]⟩
def cg97 : Guess := ⟨([-1],[0,1]),[1,2,2,1]⟩
def cg98 : Guess := ⟨([1,1],[1]),[1,3,4,3,1]⟩
def cg99 : Guess := ⟨([-1],[0,2,2,1]),[1,1]⟩
def cg100 : Guess := ⟨([1],[2,2,1]),[1,1,1]⟩
def cg101 : Guess := ⟨([1,1],[2,2,1]),[1,2,1]⟩
def cg102 : Guess := ⟨([-1],[0,1,1]),[1,3,3,1]⟩
def cg103 : Guess := ⟨([1],[1,1]),[1,3,4,3,1]⟩
def cg104 : Guess := ⟨([1,1],[1]),[1,2,2,1]⟩
def cg105 : Guess := ⟨([1,2,1],[0,1]),[-1,-1]⟩
def cg106 : Guess := ⟨([1],[1,1]),[1,2,2,1]⟩
def cg107 : Guess := ⟨([1,1],[0,1]),[-1,-3,-4,-3,-1]⟩
def cg108 : Guess := ⟨([1,1],[2,2,1]),[-1]⟩
def cg109 : Guess := ⟨([1,2,1],[2,2,1]),[-1,-1,-1]⟩
def cg110 : Guess := ⟨([1,3,3,1],[0,2,2,1]),[1]⟩
def cg111 : Guess := ⟨([0,1],[1,1]),[-1,-3,-4,-3,-1]⟩
def cg112 : Guess := ⟨([0,2,2,1],[1,3,3,1]),[1]⟩
def cg113 : Guess := ⟨([-1,-1,-1],[1,1]),[1]⟩
def cg114 : Guess := ⟨([-1,-2,-1],[1]),[1,1]⟩
def cg115 : Guess := ⟨([-1],[1,2,1]),[1,1,1]⟩
def cg116 : Guess := ⟨([-1,-2,-1],[1]),[-1,-1,-1]⟩
def cg117 : Guess := ⟨([-1],[1,2,1]),[-1,-1]⟩
def cg118 : Guess := ⟨([-1,-1,-1],[1,1]),[-1,-2,-1]⟩
def cg119 : Guess := ⟨([1,1,1],[1]),[1,3,3,1]⟩
def cg120 : Guess := ⟨([-1,-1,-1],[0,1]),[1,1]⟩
def cg121 : Guess := ⟨([0,-1],[1]),[-1,-3,-4,-3,-1]⟩
def cg122 : Guess := ⟨([0,-2,-2,-1],[1,1,1]),[1]⟩
def cg123 : Guess := ⟨([1],[2,2,1]),[-1,-1]⟩
def cg124 : Guess := ⟨([1,1,1],[2,2,1]),[-1,-2,-1]⟩
def cg125 : Guess := ⟨([-1,-1,-1],[0,2,2,1]),[-1]⟩
def cg126 : Guess := ⟨([-1],[0,2,1]),[2,4,3,1]⟩
def cg127 : Guess := ⟨([-1],[0,2,1]),[-2,-4,-3,-1]⟩
def cg128 : Guess := ⟨([2,2,1],[2,1]),[0,1,2,1]⟩
def cg129 : Guess := ⟨([2,2,1],[2,3,1]),[0,1,1]⟩
def cg130 : Guess := ⟨([2,2,1],[0,1,1]),[0,-1,-2,-1]⟩
def cg131 : Guess := ⟨([-2,-2,-1],[0,1]),[0,-1,-3,-3,-1]⟩
def cg132 : Guess := ⟨([2,2,1],[2,3,1]),[0,-1,-3,-3,-1]⟩
def cg133 : Guess := ⟨([2,2,1],[2,1]),[0,-1,-4,-6,-4,-1]⟩
def cg134 : Guess := ⟨([-2,-2,-1],[0,1]),[0,1,1]⟩
def cg135 : Guess := ⟨([2,2,1],[0,1,1]),[0,1,4,6,4,1]⟩
def cg136 : Guess := ⟨([2,2,1],[2,3,1]),[0,-1]⟩
def cg137 : Guess := ⟨([-2,-2,-1],[0,1]),[0,-1]⟩
def cg138 : Guess := ⟨([1,1,1],[0,1,1]),[0,0,2,3,1]⟩
def cg139 : Guess := ⟨([2,2,1],[2,1]),[0,-1,-1]⟩
def cg140 : Guess := ⟨([2,4,3,1],[0,1]),[0,-1]⟩
def cg141 : Guess := ⟨([-2,-2,-1],[0,1,2,1]),[0,1]⟩
def cg142 : Guess := ⟨([0,1,1],[1,1,1]),[-1,-3,-3,-1]⟩
def cg143 : Guess := ⟨([0,2,2,1],[1,2,2,1]),[-1,-1]⟩
def cg144 : Guess := ⟨([1,1],[0,1]),[-1,-2,-2,-1]⟩
def cg145 : Guess := ⟨([2,2,1],[1,2,1]),[1,1]⟩
def cg146 : Guess := ⟨([0,-1,-1],[1]),[-1,-3,-3,-1]⟩
def cg147 : Guess := ⟨([2,2,1],[1,1]),[1,2,1]⟩
def cg148 : Guess := ⟨([2,2,1],[1,1]),[-1]⟩
def cg149 : Guess := ⟨([0,1],[1,2,1]),[-1,-1]⟩
def cg150 : Guess := ⟨([-1,-1],[1,1,1]),[1,2,1]⟩
def cg151 : Guess := ⟨([-1,-1],[1,1,1]),[-1]⟩
def cg152 : Guess := ⟨([2,2,1],[1]),[-1,-1]⟩
def cg153 : Guess := ⟨([1],[1,1,1]),[1,3,3,1]⟩
def cg154 : Guess := ⟨([-1],[0,1]),[1,3,4,3,1]⟩
def cg155 : Guess := ⟨([2,2,1],[1,1,1]),[-1,-2,-1]⟩
def cg156 : Guess := ⟨([-1,-1],[0,0,1]),[2,2,1]⟩
def cg157 : Guess := ⟨([-1,-1],[0,0,1]),[2,6,7,4,1]⟩
def cg158 : Guess := ⟨([0,0,-1],[1,1]),[-2,-2,-1]⟩
def cg159 : Guess := ⟨([0,-2,-1],[1]),[-2,-4,-3,-1]⟩
def cg160 : Guess := ⟨([0,-2,-1],[1]),[2,4,3,1]⟩
def cg161 : Guess := ⟨([0,0,-1],[1,1]),[-2,-6,-7,-4,-1]⟩
def cg162 : Guess := ⟨([1,1],[2,1]),[0,0,0,1,3,3,1]⟩
def cg163 : Guess := ⟨([2,4,3,1],[2,3,3,1]),[0,-1,-1]⟩
def cg164 : Guess := ⟨([1,1],[1]),[0,0,-2,-5,-4,-1]⟩
def cg165 : Guess := ⟨([2,1],[1,1]),[0,0,0,1,3,3,1]⟩
def cg166 : Guess := ⟨([2,1],[1]),[0,0,0,1,3,3,1]⟩
def cg167 : Guess := ⟨([1],[1,1]),[0,0,-2,-5,-4,-1]⟩
def cg168 : Guess := ⟨([2,2,1],[2,3,3,1]),[0,-1,-1]⟩
def cg169 : Guess := ⟨([1],[2,1]),[0,0,0,1,3,3,1]⟩
def cg170 : Guess := ⟨([-1,-1],[1]),[0,0,0,1,3,3,1]⟩
def cg171 : Guess := ⟨([2,4,3,1],[0,1]),[0,1,1]⟩
def cg172 : Guess := ⟨([1,1],[0,1]),[0,0,2,5,4,1]⟩
def cg173 : Guess := ⟨([-1],[1,1]),[0,0,0,-1,-3,-3,-1]⟩
def cg174 : Guess := ⟨([-1],[0,1]),[0,0,-2,-9,-16,-14,-6,-1]⟩
def cg175 : Guess := ⟨([-2,-2,-1],[0,1,2,1]),[0,1,3,3,1]⟩
def cg176 : Guess := ⟨([0,1],[1,1]),[0,0,2,5,4,1]⟩
def cg177 : Guess := ⟨([0,-1],[1]),[0,0,2,9,16,14,6,1]⟩
def cg178 : Guess := ⟨([2,1],[1]),[0,0,0,-1,-3,-3,-1]⟩
def cg179 : Guess := ⟨([2,1],[1,1]),[0,0,0,-1,-3,-3,-1]⟩
def cg180 : Guess := ⟨([1],[2,1]),[0,0,0,-1,-3,-3,-1]⟩
def cg181 : Guess := ⟨([1],[1,1]),[0,0,-2,-9,-16,-14,-6,-1]⟩
def cg182 : Guess := ⟨([2,2,1],[2,3,3,1]),[0,1,3,3,1]⟩
def cg183 : Guess := ⟨([1,1],[2,1]),[0,0,0,-1,-3,-3,-1]⟩
def cg184 : Guess := ⟨([2,4,3,1],[2,3,3,1]),[0,1,3,3,1]⟩
def cg185 : Guess := ⟨([1,1],[1]),[0,0,-2,-9,-16,-14,-6,-1]⟩
def cg186 : Guess := ⟨([-1],[0,1]),[0,0,-2,-5,-4,-1]⟩
def cg187 : Guess := ⟨([-2,-2,-1],[0,1,2,1]),[0,-1,-1]⟩
def cg188 : Guess := ⟨([-1],[1,1]),[0,0,0,1,3,3,1]⟩
def cg189 : Guess := ⟨([0,-1],[1]),[0,0,2,5,4,1]⟩
def cg190 : Guess := ⟨([0,1],[1,1]),[0,0,2,9,16,14,6,1]⟩
def cg191 : Guess := ⟨([-1,-1],[1]),[0,0,0,-1,-3,-3,-1]⟩
def cg192 : Guess := ⟨([2,4,3,1],[0,1]),[0,-1,-3,-3,-1]⟩
def cg193 : Guess := ⟨([1,1],[0,1]),[0,0,2,9,16,14,6,1]⟩
def cg194 : Guess := ⟨([1,1,1],[0,1,1]),[0,1,4,6,4,1]⟩
def cg195 : Guess := ⟨([-1],[1,1]),[0,-1,-3,-3,-1]⟩
def cg196 : Guess := ⟨([0,1,1],[1,1,1]),[0,1,4,6,4,1]⟩
def cg197 : Guess := ⟨([0,-1],[1,1,1]),[0,1,3,3,1]⟩
def cg198 : Guess := ⟨([-1,-1],[1]),[0,1,3,3,1]⟩
def cg199 : Guess := ⟨([-1,-1,-1],[0,1]),[0,-1,-3,-3,-1]⟩
def cg200 : Guess := ⟨([1,1,1],[1]),[0,-1,-4,-6,-4,-1]⟩
def cg201 : Guess := ⟨([1],[2,1]),[0,-1,-3,-3,-1]⟩
def cg202 : Guess := ⟨([1],[1,1,1]),[0,-1,-4,-6,-4,-1]⟩
def cg203 : Guess := ⟨([1],[2,3,3,1]),[0,-1,-4,-6,-4,-1]⟩
def cg204 : Guess := ⟨([2,1],[1]),[0,-1,-3,-3,-1]⟩
def cg205 : Guess := ⟨([2,2,1],[1]),[0,2,5,4,1]⟩
def cg206 : Guess := ⟨([0,-1,-1],[1]),[0,1,4,6,4,1]⟩
def cg207 : Guess := ⟨([0,1],[1,2,1]),[0,1,3,3,1]⟩
def cg208 : Guess := ⟨([-1],[0,1,1]),[0,-1,-4,-6,-4,-1]⟩
def cg209 : Guess := ⟨([-1],[1,3,3,1]),[0,-1,-4,-6,-4,-1]⟩
def cg210 : Guess := ⟨([1,2,1],[0,1]),[0,1,3,3,1]⟩
def cg211 : Guess := ⟨([-1,-3,-3,-1],[1]),[0,1,4,6,4,1]⟩
def cg212 : Guess := ⟨([1,1],[2,1]),[0,1,3,3,1]⟩
def cg213 : Guess := ⟨([1,1,1],[1,2,1]),[0,-1,-3,-3,-1]⟩
def cg214 : Guess := ⟨([2,1],[1,1]),[0,1,3,3,1]⟩
def cg215 : Guess := ⟨([2,2,1],[1,2,1]),[0,-2,-5,-4,-1]⟩
def cg216 : Guess := ⟨([1,2,1],[1,1,1]),[0,-1,-3,-3,-1]⟩
def cg217 : Guess := ⟨([1,3,3,1],[2,3,3,1]),[0,1,4,6,4,1]⟩
def cg218 : Guess := ⟨([1,2,1],[0,1]),[0,-1,-3,-3,-1]⟩
def cg219 : Guess := ⟨([-1,-3,-3,-1],[1]),[0,1,2,1]⟩
def cg220 : Guess := ⟨([0,1],[1,2,1]),[0,-1,-3,-3,-1]⟩
def cg221 : Guess := ⟨([0,-1,-1],[1]),[0,-1,-4,-6,-4,-1]⟩
def cg222 : Guess := ⟨([-1],[1,3,3,1]),[0,-1,-2,-1]⟩
def cg223 : Guess := ⟨([-1],[0,1,1]),[0,1,4,6,4,1]⟩
def cg224 : Guess := ⟨([1,2,1],[1,1,1]),[0,1,3,3,1]⟩
def cg225 : Guess := ⟨([1,3,3,1],[2,3,3,1]),[0,1,2,1]⟩
def cg226 : Guess := ⟨([1,1,1],[1,2,1]),[0,1,3,3,1]⟩
def cg227 : Guess := ⟨([1,1],[2,1]),[0,1,5,10,10,5,1]⟩
def cg228 : Guess := ⟨([2,1],[1,1]),[0,1,5,10,10,5,1]⟩
def cg229 : Guess := ⟨([0,-1],[1,1,1]),[0,-1,-3,-3,-1]⟩
def cg230 : Guess := ⟨([0,1,1],[1,1,1]),[0,-1,-4,-6,-4,-1]⟩
def cg231 : Guess := ⟨([-1,-1,-1],[0,1]),[0,1,3,3,1]⟩
def cg232 : Guess := ⟨([-1,-1],[1]),[0,1,5,10,10,5,1]⟩
def cg233 : Guess := ⟨([1,1,1],[0,1,1]),[0,-1,-4,-6,-4,-1]⟩
def cg234 : Guess := ⟨([-1],[1,1]),[0,-1,-5,-10,-10,-5,-1]⟩
def cg235 : Guess := ⟨([1],[2,3,3,1]),[0,-1,-2,-1]⟩
def cg236 : Guess := ⟨([1],[1,1,1]),[0,1,4,6,4,1]⟩
def cg237 : Guess := ⟨([2,1],[1]),[0,-1,-5,-10,-10,-5,-1]⟩
def cg238 : Guess := ⟨([1,1,1],[1]),[0,1,4,6,4,1]⟩
def cg239 : Guess := ⟨([1],[2,1]),[0,-1,-5,-10,-10,-5,-1]⟩
def cg240 : Guess := ⟨([1,2,1],[1,1,1]),[1,1]⟩
def cg241 : Guess := ⟨([2,2,1],[1]),[1,1,1]⟩
def cg242 : Guess := ⟨([2,2,1],[1,2,1]),[-1,-1,-1]⟩
def cg243 : Guess := ⟨([1,2,2,1],[1]),[1,1]⟩
def cg244 : Guess := ⟨([1],[1,2,2,1]),[1,1]⟩
def cg245 : Guess := ⟨([1,3,3,1],[1,1,1]),[-1]⟩
def cg246 : Guess := ⟨([1,1,1],[1,3,3,1]),[-1]⟩
def cg247 : Guess := ⟨([0,-1],[1,1,1]),[-1,-1]⟩
def cg248 : Guess := ⟨([1,2,1],[0,2,1]),[2,4,3,1]⟩
def cg249 : Guess := ⟨([1,1,1],[0,0,1]),[-2,-6,-7,-4,-1]⟩
def cg250 : Guess := ⟨([1,1,1],[0,0,1]),[-2,-2,-1]⟩
def cg251 : Guess := ⟨([1,2,1],[0,2,1]),[-2,-4,-3,-1]⟩
def cg252 : Guess := ⟨([0,2,2,1],[1,2,2,1]),[-1,-2,-1]⟩
def cg253 : Guess := ⟨([0,-2,-2,-1],[1,1,1]),[1,1]⟩
def cg254 : Guess := ⟨([0,-2,-2,-1],[1]),[-1,-2,-1]⟩
def cg255 : Guess := ⟨([0,-2,-2,-1],[1,1,1]),[-1,-3,-3,-1]⟩
def cg256 : Guess := ⟨([2,3,3,1],[1]),[0,-1,-4,-6,-4,-1]⟩
def cg257 : Guess := ⟨([0,2,2,1],[1,3,3,1]),[-1,-3,-3,-1]⟩
def cg258 : Guess := ⟨([0,-2,-2,-1],[1]),[1,4,6,4,1]⟩
def cg259 : Guess := ⟨([0,2,2,1],[1,3,3,1]),[1,1]⟩
def cg260 : Guess := ⟨([2,3,3,1],[1,3,3,1]),[0,1,4,6,4,1]⟩
def cg261 : Guess := ⟨([0,2,2,1],[1,2,2,1]),[1,4,6,4,1]⟩
def cg262 : Guess := ⟨([2,3,3,1],[1,3,3,1]),[0,1,2,1]⟩
def cg263 : Guess := ⟨([2,3,3,1],[1]),[0,-1,-2,-1]⟩
def cg264 : Guess := ⟨([0,0,2,2,1],[1,2,3,2,1]),[1,2,1]⟩
def cg265 : Guess := ⟨([0,-4,-6,-4,-1],[1]),[-1,-2,-1]⟩
def cg266 : Guess := ⟨([0,0,-2,-2,-1],[1,2,1]),[1,2,1]⟩
def cg267 : Guess := ⟨([0,4,6,4,1],[1,4,6,4,1]),[-1,-2,-1]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair07_0 : List Entry := [
([0,1,2,3,4,5,6],⟨[-2,-1],[3,1],[1],cg162,1,44,0,0,[⟨5,cg163,[5,17,9]⟩,⟨6,cg164,[34,47,44,9]⟩]⟩),
([0,1,2,3,5,4,6],⟨[-2,-1],[3,1],[1],cg162,1,34,0,0,[⟨4,cg163,[-1,-15,-9]⟩,⟨6,cg164,[32,79,106,51,9]⟩]⟩),
([0,1,2,6,4,5,3],⟨[1],[-1,1],[1],cg164,-1,1,0,0,[⟨4,cg128,[0,2,1]⟩,⟨6,cg162,[1,0,0,2,1]⟩]⟩),
([0,1,2,6,5,4,3],⟨[1],[-1,1],[1],cg164,-1,1,0,0,[⟨5,cg128,[0,1]⟩,⟨6,cg162,[1,0,-1]⟩]⟩),
([0,1,3,2,4,5,6],⟨[-1,-1],[0,1],[1],cg165,1,14,0,0,[⟨4,cg16,[-7,-9,-5]⟩,⟨6,cg166,[20,27,42,35,19,5]⟩]⟩),
([0,1,3,2,5,4,6],⟨[-1,-1],[0,1],[1],cg165,1,14,0,0,[⟨4,cg17,[-7,-3,1]⟩,⟨6,cg166,[16,15,12,1,-1]⟩]⟩),
([0,1,3,6,4,5,2],⟨[1],[0,1],[1],cg166,-1,14,0,0,[⟨4,cg16,[-7,-3,1]⟩,⟨6,cg165,[-16,-15,-12,-1,1]⟩]⟩),
([0,1,3,6,5,4,2],⟨[1],[0,1],[1],cg166,-1,14,0,0,[⟨4,cg17,[-7,-9,-5]⟩,⟨6,cg165,[-20,-27,-42,-35,-19,-5]⟩]⟩),
([0,1,6,2,4,5,3],⟨[-1,-1],[1,2],[1],cg167,1,1,0,0,[⟨5,cg168,[-4,-13,-6]⟩,⟨6,cg169,[1,-7,-17,-19,-6]⟩]⟩),
([0,1,6,2,5,4,3],⟨[-1,-1],[1,2],[1],cg167,1,1,0,0,[⟨5,cg129,[-2,-9,-6]⟩,⟨6,cg169,[1,-5,-5,3,3]⟩]⟩),
([0,1,6,3,4,5,2],⟨[-2,-1],[3,2],[1],cg169,1,11,0,0,[⟨5,cg168,[16,59,30]⟩,⟨6,cg167,[-21,13,97,104,30]⟩]⟩),
([0,1,6,3,5,4,2],⟨[-2,-1],[3,2],[1],cg169,1,1,0,0,[⟨5,cg129,[2,9,2]⟩,⟨6,cg167,[-3,1,-7,-6,-1]⟩]⟩),
([0,2,1,3,4,5,6],⟨[-1],[3,1],[1],cg170,1,44,0,0,[⟨5,cg171,[5,17,9]⟩,⟨6,cg172,[-34,-47,-44,-9]⟩]⟩),
([0,2,1,3,5,4,6],⟨[-1],[3,1],[1],cg170,1,34,0,0,[⟨4,cg171,[-1,-15,-9]⟩,⟨6,cg172,[-32,-79,-106,-51,-9]⟩]⟩),
([0,2,1,6,4,5,3],⟨[0,-1],[-1,1],[1],cg172,1,1,0,0,[⟨4,cg130,[0,2,1]⟩,⟨6,cg170,[1,0,0,2,1]⟩]⟩),
([0,2,1,6,5,4,3],⟨[0,-1],[-1,1],[1],cg172,1,1,0,0,[⟨5,cg130,[0,1]⟩,⟨6,cg170,[1,0,-1]⟩]⟩),
([0,2,3,1,4,5,6],⟨[-1,-1],[3,2],[1],cg173,1,1,0,0,[⟨5,cg131,[-2,-9,-2]⟩,⟨6,cg174,[-3,1,-7,-6,-1]⟩]⟩),
([0,2,3,1,5,4,6],⟨[-1,-1],[3,2],[1],cg173,1,11,0,0,[⟨5,cg175,[-16,-59,-30]⟩,⟨6,cg174,[-21,13,97,104,30]⟩]⟩),
([0,2,3,6,4,5,1],⟨[0,-1],[1,2],[1],cg174,1,1,0,0,[⟨5,cg131,[2,9,6]⟩,⟨6,cg173,[1,-5,-5,3,3]⟩]⟩),
([0,2,3,6,5,4,1],⟨[0,-1],[1,2],[1],cg174,1,1,0,0,[⟨5,cg175,[4,13,6]⟩,⟨6,cg173,[1,-7,-17,-19,-6]⟩]⟩),
([0,2,6,1,4,5,3],⟨[-1,-1],[2,1],[1],cg176,1,1,0,1,[⟨6,cg177,[0,2,4,3,1]⟩]⟩),
([0,2,6,1,5,4,3],⟨[-1,-1],[2,1],[1],cg176,1,1,0,1,[⟨6,cg177,[0,2,4,3,1]⟩]⟩),
([0,2,6,3,4,5,1],⟨[-1],[2,1],[1],cg177,1,1,0,1,[⟨6,cg176,[0,2,4,3,1]⟩]⟩),
([0,2,6,3,5,4,1],⟨[-1],[2,1],[1],cg177,1,1,0,1,[⟨6,cg176,[0,2,4,3,1]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair07_0_ok : pair07_0.all (check m0 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair07_24 : List Entry := [
([0,3,1,2,4,5,6],⟨[1],[0,1],[1],cg178,-1,14,0,0,[⟨4,cg17,[-7,-9,-5]⟩,⟨6,cg179,[-20,-27,-42,-35,-19,-5]⟩]⟩),
([0,3,1,2,5,4,6],⟨[1],[0,1],[1],cg178,-1,14,0,0,[⟨4,cg16,[-7,-3,1]⟩,⟨6,cg179,[-16,-15,-12,-1,1]⟩]⟩),
([0,3,1,6,4,5,2],⟨[-1,-1],[0,1],[1],cg179,1,14,0,0,[⟨4,cg17,[-7,-3,1]⟩,⟨6,cg178,[16,15,12,1,-1]⟩]⟩),
([0,3,1,6,5,4,2],⟨[-1,-1],[0,1],[1],cg179,1,14,0,0,[⟨4,cg16,[-7,-9,-5]⟩,⟨6,cg178,[20,27,42,35,19,5]⟩]⟩),
([0,3,2,1,4,5,6],⟨[-2,-1],[3,2],[1],cg180,1,1,0,0,[⟨5,cg132,[2,9,2]⟩,⟨6,cg181,[-3,1,-7,-6,-1]⟩]⟩),
([0,3,2,1,5,4,6],⟨[-2,-1],[3,2],[1],cg180,1,11,0,0,[⟨5,cg182,[16,59,30]⟩,⟨6,cg181,[-21,13,97,104,30]⟩]⟩),
([0,3,2,6,4,5,1],⟨[-1,-1],[1,2],[1],cg181,1,1,0,0,[⟨5,cg132,[-2,-9,-6]⟩,⟨6,cg180,[1,-5,-5,3,3]⟩]⟩),
([0,3,2,6,5,4,1],⟨[-1,-1],[1,2],[1],cg181,1,1,0,0,[⟨5,cg182,[-4,-13,-6]⟩,⟨6,cg180,[1,-7,-17,-19,-6]⟩]⟩),
([0,3,6,1,4,5,2],⟨[-2,-1],[3,1],[1],cg183,1,34,0,0,[⟨4,cg184,[-1,-15,-9]⟩,⟨6,cg185,[32,79,106,51,9]⟩]⟩),
([0,3,6,1,5,4,2],⟨[-2,-1],[3,1],[1],cg183,1,44,0,0,[⟨5,cg184,[5,17,9]⟩,⟨6,cg185,[34,47,44,9]⟩]⟩),
([0,3,6,2,4,5,1],⟨[1],[-1,1],[1],cg185,-1,1,0,0,[⟨5,cg133,[0,1]⟩,⟨6,cg183,[1,0,-1]⟩]⟩),
([0,3,6,2,5,4,1],⟨[1],[-1,1],[1],cg185,-1,1,0,0,[⟨4,cg133,[0,2,1]⟩,⟨6,cg183,[1,0,0,2,1]⟩]⟩),
([0,6,1,2,4,5,3],⟨[0,-1],[1,2],[1],cg186,1,1,0,0,[⟨5,cg187,[4,13,6]⟩,⟨6,cg188,[1,-7,-17,-19,-6]⟩]⟩),
([0,6,1,2,5,4,3],⟨[0,-1],[1,2],[1],cg186,1,1,0,0,[⟨5,cg134,[2,9,6]⟩,⟨6,cg188,[1,-5,-5,3,3]⟩]⟩),
([0,6,1,3,4,5,2],⟨[-1,-1],[3,2],[1],cg188,1,11,0,0,[⟨5,cg187,[-16,-59,-30]⟩,⟨6,cg186,[-21,13,97,104,30]⟩]⟩),
([0,6,1,3,5,4,2],⟨[-1,-1],[3,2],[1],cg188,1,1,0,0,[⟨5,cg134,[-2,-9,-2]⟩,⟨6,cg186,[-3,1,-7,-6,-1]⟩]⟩),
([0,6,2,1,4,5,3],⟨[-1],[2,1],[1],cg189,1,1,0,1,[⟨6,cg190,[0,2,4,3,1]⟩]⟩),
([0,6,2,1,5,4,3],⟨[-1],[2,1],[1],cg189,1,1,0,1,[⟨6,cg190,[0,2,4,3,1]⟩]⟩),
([0,6,2,3,4,5,1],⟨[-1,-1],[2,1],[1],cg190,1,1,0,1,[⟨6,cg189,[0,2,4,3,1]⟩]⟩),
([0,6,2,3,5,4,1],⟨[-1,-1],[2,1],[1],cg190,1,1,0,1,[⟨6,cg189,[0,2,4,3,1]⟩]⟩),
([0,6,3,1,4,5,2],⟨[-1],[3,1],[1],cg191,1,34,0,0,[⟨4,cg192,[-1,-15,-9]⟩,⟨6,cg193,[-32,-79,-106,-51,-9]⟩]⟩),
([0,6,3,1,5,4,2],⟨[-1],[3,1],[1],cg191,1,44,0,0,[⟨5,cg192,[5,17,9]⟩,⟨6,cg193,[-34,-47,-44,-9]⟩]⟩),
([0,6,3,2,4,5,1],⟨[0,-1],[-1,1],[1],cg193,1,1,0,0,[⟨5,cg135,[0,1]⟩,⟨6,cg191,[1,0,-1]⟩]⟩),
([0,6,3,2,5,4,1],⟨[0,-1],[-1,1],[1],cg193,1,1,0,0,[⟨4,cg135,[0,2,1]⟩,⟨6,cg191,[1,0,0,2,1]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair07_24_ok : pair07_24.all (check m0 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair07_48 : List Entry := [
([4,1,2,3,0,5,6],⟨[0,-1,-1],[-1,1,1],[1],cg194,1,7,0,1,[⟨5,cg252,[0,-16,-28,10,104,179,166,92,29,4]⟩,⟨6,cg195,[0,12,26,40,59,98,130,120,71,25,4]⟩]⟩),
([4,1,2,3,5,0,6],⟨[0,-1,-1],[-1,1,1],[1],cg194,1,1,0,1,[⟨5,cg130,[0,0,4,14,24,25,16,6,1]⟩,⟨6,cg195,[0,4,10,10,-7,-33,-48,-41,-22,-7,-1]⟩]⟩),
([4,1,2,6,0,5,3],⟨[-1,-1],[3,2],[1],cg195,1,7,0,1,[⟨4,cg130,[0,44,-62,-344,-651,-656,-391,-128,-17]⟩,⟨6,cg194,[0,-116,-1306,-4170,-7447,-8571,-6627,-3430,-1133,-213,-17]⟩]⟩),
([4,1,2,6,5,0,3],⟨[-1,-1],[3,2],[1],cg195,1,1,0,1,[⟨5,cg130,[0,-8,12,64,120,120,71,23,3]⟩,⟨6,cg194,[0,-20,-150,-388,-587,-568,-359,-143,-32,-3]⟩]⟩),
([4,1,3,2,0,5,6],⟨[-1,-1,-1],[2,1,1],[1],cg196,1,2,0,1,[⟨5,cg264,[0,-4,-18,-34,-35,-21,-7,-1]⟩,⟨6,cg197,[0,4,-2,-36,-77,-88,-63,-29,-8,-1]⟩]⟩),
([4,1,3,2,5,0,6],⟨[-1,-1,-1],[2,1,1],[1],cg196,1,4,0,1,[⟨5,cg17,[0,20,58,66,31,-5,-13,-6,-1]⟩,⟨6,cg197,[0,-12,-50,-84,-71,-24,10,14,6,1]⟩]⟩),
([4,1,3,6,0,5,2],⟨[-1,-1,-1],[2,3,2],[1],cg197,1,22,0,1,[⟨4,cg17,[0,100,1254,3568,4907,3930,1891,517,63]⟩,⟨6,cg196,[0,144,1604,8538,25772,49211,63530,57410,36660,16285,4791,832,63]⟩]⟩),
([4,1,3,6,5,0,2],⟨[-1,-1,-1],[2,3,2],[1],cg197,1,4,0,1,[⟨5,cg17,[0,156,594,1004,985,604,231,51,5]⟩,⟨6,cg196,[0,-148,-906,-2434,-3831,-3921,-2709,-1261,-379,-66,-5]⟩]⟩),
([4,1,6,2,0,5,3],⟨[-1],[3,1],[1],cg198,1,7,0,0,[⟨4,cg134,[13,59,17]⟩,⟨6,cg199,[-19,165,241,110,17]⟩]⟩),
([4,1,6,2,5,0,3],⟨[-1],[3,1],[1],cg198,1,1,0,0,[⟨5,cg134,[-3,-14,-4]⟩,⟨6,cg199,[-5,17,18,4]⟩]⟩),
([4,1,6,3,0,5,2],⟨[0,-1],[1,3,1],[1],cg199,1,7,0,0,[⟨5,cg253,[-68,-17,22,8]⟩,⟨6,cg198,[75,193,221,129,12,-51,-38,-8]⟩]⟩),
([4,1,6,3,5,0,2],⟨[0,-1],[1,3,1],[1],cg199,1,1,0,0,[⟨5,cg134,[8,27,19,4]⟩,⟨6,cg198,[1,-12,-35,-54,-50,-23,-4]⟩]⟩),
([4,2,1,3,0,5,6],⟨[1],[-1,1,1],[1],cg200,-1,7,0,1,[⟨5,cg254,[0,16,28,-10,-104,-179,-166,-92,-29,-4]⟩,⟨6,cg201,[0,12,26,40,59,98,130,120,71,25,4]⟩]⟩),
([4,2,1,3,5,0,6],⟨[1],[-1,1,1],[1],cg200,-1,1,0,1,[⟨5,cg128,[0,0,4,14,24,25,16,6,1]⟩,⟨6,cg201,[0,4,10,10,-7,-33,-48,-41,-22,-7,-1]⟩]⟩),
([4,2,1,6,0,5,3],⟨[-2,-1],[3,2],[1],cg201,1,7,0,1,[⟨4,cg128,[0,44,-62,-344,-651,-656,-391,-128,-17]⟩,⟨6,cg200,[0,116,1306,4170,7447,8571,6627,3430,1133,213,17]⟩]⟩),
([4,2,1,6,5,0,3],⟨[-2,-1],[3,2],[1],cg201,1,1,0,1,[⟨5,cg128,[0,-8,12,64,120,120,71,23,3]⟩,⟨6,cg200,[0,20,150,388,587,568,359,143,32,3]⟩]⟩),
([4,2,3,1,0,5,6],⟨[-1,-1,-1],[1,2,2],[1],cg202,1,19,0,2,[⟨5,cg255,[0,0,896,5312,15072,26960,33424,29824,19304,8916,2804,540,48]⟩,⟨6,cg203,[0,0,1200,6816,19564,36796,50112,51916,42023,26873,13525,5232,1474,270,24]⟩]⟩),
([4,2,3,1,5,0,6],⟨[-1,-1,-1],[1,2,2],[1],cg202,1,3,0,2,[⟨5,cg182,[0,0,64,192,208,-96,-608,-928,-828,-480,-180,-40,-4]⟩,⟨6,cg203,[0,0,48,160,204,28,-288,-452,-337,-111,21,36,14,2]⟩]⟩),
([4,2,3,6,0,5,1],⟨[-2,-3,-3,-1],[3,6,6,2],[1],cg203,1,19,0,1,[⟨5,cg255,[0,36,522,1206,1227,601,81,-44,-14]⟩,⟨6,cg202,[0,328,2112,5638,9234,10587,8802,5151,1899,274,-93,-50,-7]⟩]⟩),
([4,2,3,6,5,0,1],⟨[-2,-3,-3,-1],[3,6,6,2],[1],cg203,1,11,0,1,[⟨5,cg182,[0,56,200,230,-38,-303,-288,-122,-20]⟩,⟨6,cg202,[0,-68,-226,-526,-737,-329,604,1167,946,423,101,10]⟩]⟩),
([4,2,6,1,0,5,3],⟨[1],[0,1],[1],cg204,-1,1,0,2,[⟨6,cg256,[0,-16,-80,-212,-368,-456,-416,-281,-138,-47,-10,-1]⟩]⟩),
([4,2,6,1,5,0,3],⟨[1],[0,1],[1],cg204,-1,1,0,2,[⟨5,cg205,[0,16,80,212,368,456,416,281,138,47,10,1]⟩]⟩),
([4,2,6,3,0,5,1],⟨[1],[0,3,3,1],[1],cg256,-1,2,0,1,[⟨5,cg265,[0,4,18,38,49,41,22,7,1]⟩,⟨6,cg204,[0,-12,-50,-132,-243,-330,-332,-245,-129,-46,-10,-1]⟩]⟩),
([4,2,6,3,5,0,1],⟨[1],[0,3,3,1],[1],cg256,-1,1,0,1,[⟨5,cg205,[-8,-28,-52,-60,-46,-23,-7,-1]⟩,⟨6,cg204,[12,62,174,319,415,394,274,137,47,10,1]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair07_48_ok : pair07_48.all (check m0 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair07_72 : List Entry := [
([4,3,1,2,0,5,6],⟨[-1],[2,1,1],[1],cg206,1,2,0,1,[⟨5,cg266,[0,4,18,34,35,21,7,1]⟩,⟨6,cg207,[0,4,-2,-36,-77,-88,-63,-29,-8,-1]⟩]⟩),
([4,3,1,2,5,0,6],⟨[-1],[2,1,1],[1],cg206,1,4,0,1,[⟨5,cg16,[0,20,58,66,31,-5,-13,-6,-1]⟩,⟨6,cg207,[0,-12,-50,-84,-71,-24,10,14,6,1]⟩]⟩),
([4,3,1,6,0,5,2],⟨[-1,-2,-1],[2,3,2],[1],cg207,1,22,0,1,[⟨4,cg16,[0,100,1254,3568,4907,3930,1891,517,63]⟩,⟨6,cg206,[0,144,1604,8538,25772,49211,63530,57410,36660,16285,4791,832,63]⟩]⟩),
([4,3,1,6,5,0,2],⟨[-1,-2,-1],[2,3,2],[1],cg207,1,4,0,1,[⟨5,cg16,[0,156,594,1004,985,604,231,51,5]⟩,⟨6,cg206,[0,-148,-906,-2434,-3831,-3921,-2709,-1261,-379,-66,-5]⟩]⟩),
([4,3,2,1,0,5,6],⟨[0,-1,-1],[1,2,2],[1],cg208,1,19,0,2,[⟨5,cg257,[0,0,-896,-5312,-15072,-26960,-33424,-29824,-19304,-8916,-2804,-540,-48]⟩,⟨6,cg209,[0,0,1200,6816,19564,36796,50112,51916,42023,26873,13525,5232,1474,270,24]⟩]⟩),
([4,3,2,1,5,0,6],⟨[0,-1,-1],[1,2,2],[1],cg208,1,3,0,2,[⟨5,cg175,[0,0,-64,-192,-208,96,608,928,828,480,180,40,4]⟩,⟨6,cg209,[0,0,48,160,204,28,-288,-452,-337,-111,21,36,14,2]⟩]⟩),
([4,3,2,6,0,5,1],⟨[-1,-3,-3,-1],[3,6,6,2],[1],cg209,1,19,0,1,[⟨5,cg257,[0,-36,-522,-1206,-1227,-601,-81,44,14]⟩,⟨6,cg208,[0,328,2112,5638,9234,10587,8802,5151,1899,274,-93,-50,-7]⟩]⟩),
([4,3,2,6,5,0,1],⟨[-1,-3,-3,-1],[3,6,6,2],[1],cg209,1,11,0,1,[⟨5,cg175,[0,-56,-200,-230,38,303,288,122,20]⟩,⟨6,cg208,[0,-68,-226,-526,-737,-329,604,1167,946,423,101,10]⟩]⟩),
([4,3,6,1,0,5,2],⟨[0,1],[1,0,1],[1],cg210,-1,19,0,1,[⟨5,cg258,[0,36,-130,-544,-715,-476,-160,-21]⟩,⟨6,cg211,[0,40,208,558,958,1035,682,257,42]⟩]⟩),
([4,3,6,1,5,0,2],⟨[0,1],[1,0,1],[1],cg210,-1,6,0,1,[⟨5,cg192,[0,-36,-114,-154,-115,-49,-11,-1]⟩,⟨6,cg211,[0,24,72,102,106,95,68,33,9,1]⟩]⟩),
([4,3,6,2,0,5,1],⟨[-1],[3,3,3,1],[1],cg211,1,19,0,1,[⟨5,cg258,[0,8,24,-54,-298,-505,-454,-236,-67,-8]⟩,⟨6,cg210,[0,-20,114,808,2141,3414,3655,2709,1379,461,91,8]⟩]⟩),
([4,3,6,2,5,0,1],⟨[-1],[3,3,3,1],[1],cg211,1,22,0,1,[⟨5,cg192,[0,12,50,156,343,466,390,199,57,7]⟩,⟨6,cg210,[0,-64,-268,-706,-1516,-2599,-3406,-3316,-2347,-1172,-391,-78,-7]⟩]⟩),
([4,6,1,2,0,5,3],⟨[-2,-1],[3,1],[1],cg212,1,7,0,0,[⟨4,cg129,[-13,-59,-17]⟩,⟨6,cg213,[-19,165,241,110,17]⟩]⟩),
([4,6,1,2,5,0,3],⟨[-2,-1],[3,1],[1],cg212,1,1,0,0,[⟨5,cg129,[3,14,4]⟩,⟨6,cg213,[-5,17,18,4]⟩]⟩),
([4,6,1,3,0,5,2],⟨[-1,-2,-1],[1,3,1],[1],cg213,1,7,0,0,[⟨5,cg259,[68,17,-22,-8]⟩,⟨6,cg212,[75,193,221,129,12,-51,-38,-8]⟩]⟩),
([4,6,1,3,5,0,2],⟨[-1,-2,-1],[1,3,1],[1],cg213,1,1,0,0,[⟨5,cg129,[-8,-27,-19,-4]⟩,⟨6,cg212,[1,-12,-35,-54,-50,-23,-4]⟩]⟩),
([4,6,2,1,0,5,3],⟨[-1,-1],[0,1],[1],cg214,1,1,0,2,[⟨6,cg260,[0,16,80,212,368,456,416,281,138,47,10,1]⟩]⟩),
([4,6,2,1,5,0,3],⟨[-1,-1],[0,1],[1],cg214,1,1,0,2,[⟨5,cg215,[0,16,80,212,368,456,416,281,138,47,10,1]⟩]⟩),
([4,6,2,3,0,5,1],⟨[-1,-3,-3,-1],[0,3,3,1],[1],cg260,1,2,0,1,[⟨5,cg267,[0,-4,-18,-38,-49,-41,-22,-7,-1]⟩,⟨6,cg214,[0,12,50,132,243,330,332,245,129,46,10,1]⟩]⟩),
([4,6,2,3,5,0,1],⟨[-1,-3,-3,-1],[0,3,3,1],[1],cg260,1,1,0,1,[⟨5,cg215,[-8,-28,-52,-60,-46,-23,-7,-1]⟩,⟨6,cg214,[-12,-62,-174,-319,-415,-394,-274,-137,-47,-10,-1]⟩]⟩),
([4,6,3,1,0,5,2],⟨[-1,-1,-1],[1,0,1],[1],cg216,1,19,0,1,[⟨5,cg261,[0,-36,130,544,715,476,160,21]⟩,⟨6,cg217,[0,40,208,558,958,1035,682,257,42]⟩]⟩),
([4,6,3,1,5,0,2],⟨[-1,-1,-1],[1,0,1],[1],cg216,1,6,0,1,[⟨5,cg184,[0,-36,-114,-154,-115,-49,-11,-1]⟩,⟨6,cg217,[0,24,72,102,106,95,68,33,9,1]⟩]⟩),
([4,6,3,2,0,5,1],⟨[-2,-3,-3,-1],[3,3,3,1],[1],cg217,1,19,0,1,[⟨5,cg261,[0,-8,-24,54,298,505,454,236,67,8]⟩,⟨6,cg216,[0,20,-114,-808,-2141,-3414,-3655,-2709,-1379,-461,-91,-8]⟩]⟩),
([4,6,3,2,5,0,1],⟨[-2,-3,-3,-1],[3,3,3,1],[1],cg217,1,22,0,1,[⟨5,cg184,[0,12,50,156,343,466,390,199,57,7]⟩,⟨6,cg216,[0,64,268,706,1516,2599,3406,3316,2347,1172,391,78,7]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair07_72_ok : pair07_72.all (check m0 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair07_96 : List Entry := [
([5,1,2,3,0,4,6],⟨[0,1],[1,0,1],[1],cg218,-1,19,0,1,[⟨5,cg254,[0,36,-130,-544,-715,-476,-160,-21]⟩,⟨6,cg219,[0,40,208,558,958,1035,682,257,42]⟩]⟩),
([5,1,2,3,4,0,6],⟨[0,1],[1,0,1],[1],cg218,-1,6,0,1,[⟨5,cg171,[0,-36,-114,-154,-115,-49,-11,-1]⟩,⟨6,cg219,[0,24,72,102,106,95,68,33,9,1]⟩]⟩),
([5,1,2,6,0,4,3],⟨[-1],[3,3,3,1],[1],cg219,1,19,0,1,[⟨5,cg254,[0,8,24,-54,-298,-505,-454,-236,-67,-8]⟩,⟨6,cg218,[0,-20,114,808,2141,3414,3655,2709,1379,461,91,8]⟩]⟩),
([5,1,2,6,4,0,3],⟨[-1],[3,3,3,1],[1],cg219,1,22,0,1,[⟨5,cg171,[0,12,50,156,343,466,390,199,57,7]⟩,⟨6,cg218,[0,-64,-268,-706,-1516,-2599,-3406,-3316,-2347,-1172,-391,-78,-7]⟩]⟩),
([5,1,3,2,0,4,6],⟨[-1,-2,-1],[2,3,2],[1],cg220,1,22,0,1,[⟨4,cg16,[0,100,1254,3568,4907,3930,1891,517,63]⟩,⟨6,cg221,[0,144,1604,8538,25772,49211,63530,57410,36660,16285,4791,832,63]⟩]⟩),
([5,1,3,2,4,0,6],⟨[-1,-2,-1],[2,3,2],[1],cg220,1,4,0,1,[⟨5,cg16,[0,156,594,1004,985,604,231,51,5]⟩,⟨6,cg221,[0,-148,-906,-2434,-3831,-3921,-2709,-1261,-379,-66,-5]⟩]⟩),
([5,1,3,6,0,4,2],⟨[-1],[2,1,1],[1],cg221,1,2,0,1,[⟨5,cg266,[0,4,18,34,35,21,7,1]⟩,⟨6,cg220,[0,4,-2,-36,-77,-88,-63,-29,-8,-1]⟩]⟩),
([5,1,3,6,4,0,2],⟨[-1],[2,1,1],[1],cg221,1,4,0,1,[⟨5,cg16,[0,20,58,66,31,-5,-13,-6,-1]⟩,⟨6,cg220,[0,-12,-50,-84,-71,-24,10,14,6,1]⟩]⟩),
([5,1,6,2,0,4,3],⟨[-1,-3,-3,-1],[3,6,6,2],[1],cg222,1,19,0,1,[⟨5,cg259,[0,-36,-522,-1206,-1227,-601,-81,44,14]⟩,⟨6,cg223,[0,328,2112,5638,9234,10587,8802,5151,1899,274,-93,-50,-7]⟩]⟩),
([5,1,6,2,4,0,3],⟨[-1,-3,-3,-1],[3,6,6,2],[1],cg222,1,11,0,1,[⟨5,cg187,[0,-56,-200,-230,38,303,288,122,20]⟩,⟨6,cg223,[0,-68,-226,-526,-737,-329,604,1167,946,423,101,10]⟩]⟩),
([5,1,6,3,0,4,2],⟨[0,-1,-1],[1,2,2],[1],cg223,1,19,0,2,[⟨5,cg259,[0,0,-896,-5312,-15072,-26960,-33424,-29824,-19304,-8916,-2804,-540,-48]⟩,⟨6,cg222,[0,0,1200,6816,19564,36796,50112,51916,42023,26873,13525,5232,1474,270,24]⟩]⟩),
([5,1,6,3,4,0,2],⟨[0,-1,-1],[1,2,2],[1],cg223,1,3,0,2,[⟨5,cg187,[0,0,-64,-192,-208,96,608,928,828,480,180,40,4]⟩,⟨6,cg222,[0,0,48,160,204,28,-288,-452,-337,-111,21,36,14,2]⟩]⟩),
([5,2,1,3,0,4,6],⟨[-1,-1,-1],[1,0,1],[1],cg224,1,19,0,1,[⟨5,cg252,[0,-36,130,544,715,476,160,21]⟩,⟨6,cg225,[0,40,208,558,958,1035,682,257,42]⟩]⟩),
([5,2,1,3,4,0,6],⟨[-1,-1,-1],[1,0,1],[1],cg224,1,6,0,1,[⟨5,cg163,[0,-36,-114,-154,-115,-49,-11,-1]⟩,⟨6,cg225,[0,24,72,102,106,95,68,33,9,1]⟩]⟩),
([5,2,1,6,0,4,3],⟨[-2,-3,-3,-1],[3,3,3,1],[1],cg225,1,19,0,1,[⟨5,cg252,[0,-8,-24,54,298,505,454,236,67,8]⟩,⟨6,cg224,[0,20,-114,-808,-2141,-3414,-3655,-2709,-1379,-461,-91,-8]⟩]⟩),
([5,2,1,6,4,0,3],⟨[-2,-3,-3,-1],[3,3,3,1],[1],cg225,1,22,0,1,[⟨5,cg163,[0,12,50,156,343,466,390,199,57,7]⟩,⟨6,cg224,[0,64,268,706,1516,2599,3406,3316,2347,1172,391,78,7]⟩]⟩),
([5,2,3,1,0,4,6],⟨[-1,-2,-1],[1,3,1],[1],cg226,1,7,0,0,[⟨5,cg257,[68,17,-22,-8]⟩,⟨6,cg227,[75,193,221,129,12,-51,-38,-8]⟩]⟩),
([5,2,3,1,4,0,6],⟨[-1,-2,-1],[1,3,1],[1],cg226,1,1,0,0,[⟨5,cg132,[-8,-27,-19,-4]⟩,⟨6,cg227,[1,-12,-35,-54,-50,-23,-4]⟩]⟩),
([5,2,3,6,0,4,1],⟨[-2,-1],[3,1],[1],cg227,1,7,0,0,[⟨4,cg132,[-13,-59,-17]⟩,⟨6,cg226,[-19,165,241,110,17]⟩]⟩),
([5,2,3,6,4,0,1],⟨[-2,-1],[3,1],[1],cg227,1,1,0,0,[⟨5,cg132,[3,14,4]⟩,⟨6,cg226,[-5,17,18,4]⟩]⟩),
([5,2,6,1,0,4,3],⟨[-1,-3,-3,-1],[0,3,3,1],[1],cg262,1,2,0,1,[⟨5,cg267,[0,-4,-18,-38,-49,-41,-22,-7,-1]⟩,⟨6,cg228,[0,12,50,132,243,330,332,245,129,46,10,1]⟩]⟩),
([5,2,6,1,4,0,3],⟨[-1,-3,-3,-1],[0,3,3,1],[1],cg262,1,1,0,1,[⟨5,cg215,[-8,-28,-52,-60,-46,-23,-7,-1]⟩,⟨6,cg228,[-12,-62,-174,-319,-415,-394,-274,-137,-47,-10,-1]⟩]⟩),
([5,2,6,3,0,4,1],⟨[-1,-1],[0,1],[1],cg228,1,1,0,2,[⟨6,cg262,[0,16,80,212,368,456,416,281,138,47,10,1]⟩]⟩),
([5,2,6,3,4,0,1],⟨[-1,-1],[0,1],[1],cg228,1,1,0,2,[⟨5,cg215,[0,16,80,212,368,456,416,281,138,47,10,1]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair07_96_ok : pair07_96.all (check m0 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair07_120 : List Entry := [
([5,3,1,2,0,4,6],⟨[-1,-1,-1],[2,3,2],[1],cg229,1,22,0,1,[⟨4,cg17,[0,100,1254,3568,4907,3930,1891,517,63]⟩,⟨6,cg230,[0,144,1604,8538,25772,49211,63530,57410,36660,16285,4791,832,63]⟩]⟩),
([5,3,1,2,4,0,6],⟨[-1,-1,-1],[2,3,2],[1],cg229,1,4,0,1,[⟨5,cg17,[0,156,594,1004,985,604,231,51,5]⟩,⟨6,cg230,[0,-148,-906,-2434,-3831,-3921,-2709,-1261,-379,-66,-5]⟩]⟩),
([5,3,1,6,0,4,2],⟨[-1,-1,-1],[2,1,1],[1],cg230,1,2,0,1,[⟨5,cg264,[0,-4,-18,-34,-35,-21,-7,-1]⟩,⟨6,cg229,[0,4,-2,-36,-77,-88,-63,-29,-8,-1]⟩]⟩),
([5,3,1,6,4,0,2],⟨[-1,-1,-1],[2,1,1],[1],cg230,1,4,0,1,[⟨5,cg17,[0,20,58,66,31,-5,-13,-6,-1]⟩,⟨6,cg229,[0,-12,-50,-84,-71,-24,10,14,6,1]⟩]⟩),
([5,3,2,1,0,4,6],⟨[0,-1],[1,3,1],[1],cg231,1,7,0,0,[⟨5,cg255,[-68,-17,22,8]⟩,⟨6,cg232,[75,193,221,129,12,-51,-38,-8]⟩]⟩),
([5,3,2,1,4,0,6],⟨[0,-1],[1,3,1],[1],cg231,1,1,0,0,[⟨5,cg131,[8,27,19,4]⟩,⟨6,cg232,[1,-12,-35,-54,-50,-23,-4]⟩]⟩),
([5,3,2,6,0,4,1],⟨[-1],[3,1],[1],cg232,1,7,0,0,[⟨4,cg131,[13,59,17]⟩,⟨6,cg231,[-19,165,241,110,17]⟩]⟩),
([5,3,2,6,4,0,1],⟨[-1],[3,1],[1],cg232,1,1,0,0,[⟨5,cg131,[-3,-14,-4]⟩,⟨6,cg231,[-5,17,18,4]⟩]⟩),
([5,3,6,1,0,4,2],⟨[0,-1,-1],[-1,1,1],[1],cg233,1,7,0,1,[⟨5,cg261,[0,-16,-28,10,104,179,166,92,29,4]⟩,⟨6,cg234,[0,12,26,40,59,98,130,120,71,25,4]⟩]⟩),
([5,3,6,1,4,0,2],⟨[0,-1,-1],[-1,1,1],[1],cg233,1,1,0,1,[⟨5,cg135,[0,0,4,14,24,25,16,6,1]⟩,⟨6,cg234,[0,4,10,10,-7,-33,-48,-41,-22,-7,-1]⟩]⟩),
([5,3,6,2,0,4,1],⟨[-1,-1],[3,2],[1],cg234,1,7,0,1,[⟨4,cg135,[0,44,-62,-344,-651,-656,-391,-128,-17]⟩,⟨6,cg233,[0,-116,-1306,-4170,-7447,-8571,-6627,-3430,-1133,-213,-17]⟩]⟩),
([5,3,6,2,4,0,1],⟨[-1,-1],[3,2],[1],cg234,1,1,0,1,[⟨5,cg135,[0,-8,12,64,120,120,71,23,3]⟩,⟨6,cg233,[0,-20,-150,-388,-587,-568,-359,-143,-32,-3]⟩]⟩),
([5,6,1,2,0,4,3],⟨[-2,-3,-3,-1],[3,6,6,2],[1],cg235,1,19,0,1,[⟨5,cg253,[0,36,522,1206,1227,601,81,-44,-14]⟩,⟨6,cg236,[0,328,2112,5638,9234,10587,8802,5151,1899,274,-93,-50,-7]⟩]⟩),
([5,6,1,2,4,0,3],⟨[-2,-3,-3,-1],[3,6,6,2],[1],cg235,1,11,0,1,[⟨5,cg168,[0,56,200,230,-38,-303,-288,-122,-20]⟩,⟨6,cg236,[0,-68,-226,-526,-737,-329,604,1167,946,423,101,10]⟩]⟩),
([5,6,1,3,0,4,2],⟨[-1,-1,-1],[1,2,2],[1],cg236,1,19,0,2,[⟨5,cg253,[0,0,896,5312,15072,26960,33424,29824,19304,8916,2804,540,48]⟩,⟨6,cg235,[0,0,1200,6816,19564,36796,50112,51916,42023,26873,13525,5232,1474,270,24]⟩]⟩),
([5,6,1,3,4,0,2],⟨[-1,-1,-1],[1,2,2],[1],cg236,1,3,0,2,[⟨5,cg168,[0,0,64,192,208,-96,-608,-928,-828,-480,-180,-40,-4]⟩,⟨6,cg235,[0,0,48,160,204,28,-288,-452,-337,-111,21,36,14,2]⟩]⟩),
([5,6,2,1,0,4,3],⟨[1],[0,3,3,1],[1],cg263,-1,2,0,1,[⟨5,cg265,[0,4,18,38,49,41,22,7,1]⟩,⟨6,cg237,[0,-12,-50,-132,-243,-330,-332,-245,-129,-46,-10,-1]⟩]⟩),
([5,6,2,1,4,0,3],⟨[1],[0,3,3,1],[1],cg263,-1,1,0,1,[⟨5,cg205,[-8,-28,-52,-60,-46,-23,-7,-1]⟩,⟨6,cg237,[12,62,174,319,415,394,274,137,47,10,1]⟩]⟩),
([5,6,2,3,0,4,1],⟨[1],[0,1],[1],cg237,-1,1,0,2,[⟨6,cg263,[0,-16,-80,-212,-368,-456,-416,-281,-138,-47,-10,-1]⟩]⟩),
([5,6,2,3,4,0,1],⟨[1],[0,1],[1],cg237,-1,1,0,2,[⟨5,cg205,[0,16,80,212,368,456,416,281,138,47,10,1]⟩]⟩),
([5,6,3,1,0,4,2],⟨[1],[-1,1,1],[1],cg238,-1,7,0,1,[⟨5,cg258,[0,16,28,-10,-104,-179,-166,-92,-29,-4]⟩,⟨6,cg239,[0,12,26,40,59,98,130,120,71,25,4]⟩]⟩),
([5,6,3,1,4,0,2],⟨[1],[-1,1,1],[1],cg238,-1,1,0,1,[⟨5,cg133,[0,0,4,14,24,25,16,6,1]⟩,⟨6,cg239,[0,4,10,10,-7,-33,-48,-41,-22,-7,-1]⟩]⟩),
([5,6,3,2,0,4,1],⟨[-2,-1],[3,2],[1],cg239,1,7,0,1,[⟨4,cg133,[0,44,-62,-344,-651,-656,-391,-128,-17]⟩,⟨6,cg238,[0,116,1306,4170,7447,8571,6627,3430,1133,213,17]⟩]⟩),
([5,6,3,2,4,0,1],⟨[-2,-1],[3,2],[1],cg239,1,1,0,1,[⟨5,cg133,[0,-8,12,64,120,120,71,23,3]⟩,⟨6,cg238,[0,20,150,388,587,568,359,143,32,3]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair07_120_ok : pair07_120.all (check m0 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair07 : Batch := ⟨m0,m7,pair07_0 ++ pair07_24 ++ pair07_48 ++ pair07_72 ++ pair07_96 ++ pair07_120⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair07_ok : pair07.ok := join (join (join (join (join (pair07_0_ok) pair07_24_ok) pair07_48_ok) pair07_72_ok) pair07_96_ok) pair07_120_ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair15_0 : List Entry := [
([0,1,2,3,4,5],⟨[1,1],[1],[1],cg34,1,1,0,1,[⟨5,cg35,[0,-2,-5,-6,-4,-1]⟩]⟩),
([0,1,2,3,5,4],⟨[1,1],[1],[1],cg34,1,11,0,0,[⟨4,cg35,[1,10]⟩,⟨5,cg136,[-4,-10,-13,-5]⟩]⟩),
([0,1,2,4,3,5],⟨[2,2,1],[0,1],[1],cg136,1,32,0,0,[⟨4,cg34,[4,97,94]⟩,⟨5,cg35,[-420,-538,105,467,260,47]⟩]⟩),
([0,1,2,4,5,3],⟨[2,2,1],[0,1],[1],cg136,1,104,0,0,[⟨4,cg35,[-81,81]⟩,⟨5,cg34,[26,-39,-42,-90,45,81,27]⟩]⟩),
([0,1,2,5,3,4],⟨[1,1,1],[0,1],[1],cg35,1,7,0,0,[⟨4,cg34,[7,-20,-28,-10]⟩,⟨5,cg136,[-13,-10,38,57,29,5]⟩]⟩),
([0,1,2,5,4,3],⟨[1,1,1],[0,1],[1],cg35,1,7,0,0,[⟨4,cg136,[30,29,-39]⟩,⟨5,cg34,[7,83,394,653,547,244,39]⟩]⟩),
([0,1,3,2,4,5],⟨[-2,-1],[1],[1],cg36,-1,26,0,0,[⟨4,cg37,[-15,19,16,3]⟩,⟨5,cg38,[2,57,35,6]⟩]⟩),
([0,1,3,2,5,4],⟨[-2,-1],[1],[1],cg36,-1,2,0,0,[⟨4,cg38,[-10,6,7]⟩,⟨5,cg37,[9,69,112,68,14]⟩]⟩),
([0,1,3,4,2,5],⟨[-2,-2,-1],[1],[1],cg37,-1,4,0,0,[⟨4,cg36,[-7,3,10,6,1]⟩,⟨5,cg38,[5,12,-2,-10,-6,-1]⟩]⟩),
([0,1,3,4,5,2],⟨[-2,-2,-1],[1],[1],cg37,-1,4,0,0,[⟨4,cg38,[-9,-6,-11,-3]⟩,⟨5,cg36,[7,63,141,168,116,43,6]⟩]⟩),
([0,1,3,5,2,4],⟨[-2,-3,-3,-1],[1],[1],cg38,-1,2,0,0,[⟨4,cg36,[0,2,1,4,4,1]⟩,⟨5,cg37,[-1,0,-2,3,20,33,24,8,1]⟩]⟩),
([0,1,3,5,4,2],⟨[-2,-3,-3,-1],[1],[1],cg38,-1,34,0,0,[⟨4,cg37,[-9,-26,-83,-54,-16,-3]⟩,⟨5,cg36,[-8,91,137,69,-80,-131,-70,-19,-3]⟩]⟩),
([0,1,4,2,3,5],⟨[-2,-3,-1],[0,1],[1],cg39,-1,96,0,0,[⟨4,cg40,[-12,846,1735,1325,530,97]⟩,⟨5,cg41,[780,4090,7576,7445,4240,1351,194]⟩]⟩),
([0,1,4,2,5,3],⟨[-2,-3,-1],[0,1],[1],cg39,-1,592,0,0,[⟨4,cg41,[-263,-3026,-3356,-1646,-461]⟩,⟨5,cg40,[148,-2096,-18098,-35592,-35930,-20539,-6519,-922]⟩]⟩),
([0,1,4,3,2,5],⟨[1,2,1],[1],[1],cg40,1,2,0,0,[⟨4,cg39,[3,-2,-3,-1]⟩,⟨5,cg41,[-8,-7,7,18,15,6,1]⟩]⟩),
([0,1,4,3,5,2],⟨[1,2,1],[1],[1],cg40,1,38,0,0,[⟨4,cg41,[-123,-188,-181,-99,-21]⟩,⟨5,cg39,[298,819,1188,1028,541,162,21]⟩]⟩),
([0,1,4,5,2,3],⟨[2,3,3,1],[0,1],[1],cg41,1,16,0,0,[⟨4,cg39,[167,280,235,111,33]⟩,⟨5,cg40,[4,992,4030,7912,9586,7787,4307,1573,342,33]⟩]⟩),
([0,1,4,5,3,2],⟨[2,3,3,1],[0,1],[1],cg41,1,352,0,0,[⟨4,cg40,[44,-2502,-3393,-2389,-757,69,59]⟩,⟨5,cg39,[-2348,-4266,-2566,1773,3905,2615,698,-69,-59]⟩]⟩),
([0,1,5,2,3,4],⟨[-1,-2,-1],[0,1],[1],cg42,-1,7,0,1,[⟨4,cg43,[0,-28,-122,-296,-513,-674,-673,-497,-254,-81,-12]⟩,⟨5,cg44,[0,-248,-1364,-4012,-7920,-11434,-12523,-10527,-6753,-3226,-1090,-234,-24]⟩]⟩),
([0,1,5,2,4,3],⟨[-1,-2,-1],[0,1],[1],cg42,-1,14,0,1,[⟨4,cg44,[0,332,1334,2846,4009,4041,3021,1670,655,163,19]⟩,⟨5,cg43,[0,56,912,3866,9454,15643,18754,16722,11112,5392,1818,383,38]⟩]⟩),
([0,1,5,3,2,4],⟨[1,3,3,1],[1],[1],cg43,1,7,0,1,[⟨4,cg42,[0,-12,58,342,877,1393,1534,1207,673,254,58,6]⟩,⟨5,cg44,[0,8,-40,-542,-2110,-4909,-7948,-9560,-8789,-6227,-3373,-1361,-388,-70,-6]⟩]⟩),
([0,1,5,3,4,2],⟨[1,3,3,1],[1],[1],cg43,1,14,0,1,[⟨4,cg44,[0,-88,-392,-1018,-1796,-2341,-2295,-1694,-918,-347,-82,-9]⟩,⟨5,cg42,[0,412,2722,9096,20287,33232,41890,41491,32488,19990,9488,3354,829,127,9]⟩]⟩),
([0,1,5,4,2,3],⟨[-2,-4,-3,-1],[0,1],[1],cg44,-1,8,0,2,[⟨4,cg42,[0,0,592,4096,14532,34252,59188,78720,82657,69345,46576,24867,10367,3265,732,104,7]⟩,⟨5,cg43,[0,0,32,80,-472,-4148,-15884,-40216,-75318,-109757,-127779,-120469,-92433,-57588,-28851,-11402,-3438,-746,-104,-7]⟩]⟩),
([0,1,5,4,3,2],⟨[-2,-4,-3,-1],[0,1],[1],cg44,-1,32,0,4,[⟨4,cg43,[0,0,0,0,-1024,-9472,-45824,-150912,-376128,-751056,-1245616,-1759456,-2156192,-2323848,-2222664,-1894872,-1439148,-968709,-572487,-293174,-127922,-46543,-13721,-3146,-526,-57,-3]⟩,⟨5,cg42,[0,0,0,0,9216,101888,577280,2205696,6340544,14540896,27593040,44424368,61803152,75339216,81335528,78370264,67719972,52565454,36595029,22742271,12520351,6043114,2523681,896885,265533,63642,11851,1607,141,6]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair15_0_ok : pair15_0.all (check m1 m5) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair15_24 : List Entry := [
([0,2,1,3,4,5],⟨[-1,-1],[2,1],[1],cg45,1,27,0,0,[⟨4,cg137,[-17,-33,-19,-5]⟩,⟨5,cg46,[43,28,10]⟩]⟩),
([0,2,1,3,5,4],⟨[-1,-1],[2,1],[3,5,4,1],cg45,1,1,0,0,[⟨4,cg46,[1]⟩]⟩),
([0,2,1,4,3,5],⟨[-2,-2,-1],[2,3,1],[1],cg137,1,24,0,0,[⟨4,cg45,[33,173,267,232,98,17]⟩,⟨5,cg46,[72,187,145,34]⟩]⟩),
([0,2,1,4,5,3],⟨[-2,-2,-1],[2,3,1],[1],cg137,1,32,0,0,[⟨4,cg46,[-302,-713,-620,-243,-37]⟩,⟨5,cg45,[4,-162,-303,-206,-37]⟩]⟩),
([0,2,1,5,3,4],⟨[-1,-1,-1],[1,2,1],[1],cg46,1,17,0,0,[⟨4,cg45,[3,322,651,584,291,56]⟩,⟨5,cg137,[10,119,20,-67,-56]⟩]⟩),
([0,2,1,5,4,3],⟨[-1,-1,-1],[1,2,1],[1],cg46,1,2,0,0,[⟨4,cg137,[6,-1,-7,-7,-2]⟩,⟨5,cg45,[1,-6,-2,7,8,4]⟩]⟩),
([0,2,3,1,4,5],⟨[-1],[2,1],[1],cg47,1,27,0,0,[⟨4,cg48,[-31,-36,-47,-17]⟩,⟨5,cg138,[53,180,164,81,17]⟩]⟩),
([0,2,3,1,5,4],⟨[-1],[2,1],[3,4,3,1],cg47,1,1,0,1,[⟨5,cg48,[0,-2,-6,-9,-8,-4,-1]⟩]⟩),
([0,2,3,4,1,5],⟨[-2,-2,-1],[2,1],[1],cg48,-1,24,0,0,[⟨4,cg47,[57,56,17,-35,-28]⟩,⟨5,cg138,[-120,-445,-778,-748,-466,-175,-28]⟩]⟩),
([0,2,3,4,5,1],⟨[-2,-2,-1],[2,1],[1],cg48,-1,32,0,0,[⟨4,cg138,[-50,-97,-107,-62,-13]⟩,⟨5,cg47,[4,-34,-95,-195,-191,-111,-26]⟩]⟩),
([0,2,3,5,1,4],⟨[-1,-1,-1],[1],[1],cg138,-1,17,0,0,[⟨4,cg47,[-3,-16,-5,-11,-7]⟩,⟨5,cg48,[-7,26,34,41,41,25,7]⟩]⟩),
([0,2,3,5,4,1],⟨[-1,-1,-1],[1],[1],cg138,-1,2,0,0,[⟨4,cg48,[-2,-1]⟩,⟨5,cg47,[1,-1,1,1]⟩]⟩),
([0,2,4,1,3,5],⟨[0,-1],[2,3,1],[1],cg49,1,368,0,0,[⟨4,cg50,[2223,4805,6044,4712,1973,355]⟩,⟨5,cg51,[-92,-4124,-14654,-22016,-18704,-9368,-2683,-355]⟩]⟩),
([0,2,4,1,5,3],⟨[0,-1],[2,3,1],[1],cg49,1,32,0,0,[⟨4,cg51,[-4,-138,-383,-361,-156,-27]⟩,⟨5,cg50,[312,1154,2172,2429,1729,781,210,27]⟩]⟩),
([0,2,4,3,1,5],⟨[0,1,1],[2,1],[1],cg50,1,368,0,0,[⟨4,cg49,[379,909,770,202]⟩,⟨5,cg51,[-92,988,1542,1856,1878,1376,587,101]⟩]⟩),
([0,2,4,3,5,1],⟨[0,1,1],[2,1],[1],cg50,1,32,0,0,[⟨4,cg51,[-4,-34,-29,-36,-21,-3]⟩,⟨5,cg49,[-96,-158,-220,-185,-105,-30,-3]⟩]⟩),
([0,2,4,5,1,3],⟨[1,1,1],[1,1],[1],cg51,1,6,0,0,[⟨4,cg49,[23,34]⟩,⟨5,cg50,[-20,-165,-396,-514,-429,-243,-88,-17]⟩]⟩),
([0,2,4,5,3,1],⟨[1,1,1],[1,1],[1],cg51,1,6,0,0,[⟨4,cg50,[-31,-155,-238,-196,-101,-25]⟩,⟨5,cg49,[34,33,-122,-239,-221,-101,-25]⟩]⟩),
([0,2,5,1,3,4],⟨[0,-1],[1,2,1],[1],cg52,1,2,0,0,[⟨4,cg53,[30,106,150,112,51,11]⟩,⟨5,cg54,[-1,-11,-76,-149,-179,-123,-51,-11]⟩]⟩),
([0,2,5,1,4,3],⟨[0,-1],[1,2,1],[1],cg52,1,6,0,0,[⟨4,cg54,[-3,-55,-175,-189,-110,-27]⟩,⟨5,cg53,[140,561,1085,1298,1020,517,164,27]⟩]⟩),
([0,2,5,3,1,4],⟨[0,1,1],[1],[1],cg53,1,2,0,0,[⟨4,cg52,[-12,-16,-20,-18,-5]⟩,⟨5,cg54,[-1,-4,-9,-23,-36,-38,-23,-5]⟩]⟩),
([0,2,5,3,4,1],⟨[0,1,1],[1],[1],cg53,1,6,0,0,[⟨4,cg54,[-3,2,-29,-46,-34,-9]⟩,⟨5,cg52,[-14,-57,-113,-148,-114,-52,-9]⟩]⟩),
([0,2,5,4,1,3],⟨[-2,-2,-1],[1,1],[1],cg54,-1,4,0,0,[⟨4,cg52,[-155,-281,-236,-148,-43]⟩,⟨5,cg53,[-309,-1223,-2313,-2731,-2094,-1043,-320,-43]⟩]⟩),
([0,2,5,4,3,1],⟨[-2,-2,-1],[1,1],[1],cg54,-1,4,0,0,[⟨4,cg53,[33,94,102,64,22,3]⟩,⟨5,cg52,[67,176,252,220,121,41,6]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair15_24_ok : pair15_24.all (check m1 m5) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair15_48 : List Entry := [
([0,3,1,2,4,5],⟨[-2,-1],[1,1],[1],cg55,-1,26,0,1,[⟨4,cg56,[0,-68,-266,-546,-705,-617,-366,-142,-32,-3]⟩,⟨5,cg57,[0,16,-4,-66,-140,-143,-84,-26,-3]⟩]⟩),
([0,3,1,2,5,4],⟨[-2,-1],[1,1],[1],cg55,-1,2,0,1,[⟨4,cg57,[0,0,8,24,38,36,21,7,1]⟩,⟨5,cg56,[0,-4,-6,8,37,58,51,27,8,1]⟩]⟩),
([0,3,1,4,2,5],⟨[-2,-2,-1],[1,2,1],[1],cg56,-1,4,0,1,[⟨4,cg55,[0,-180,-1018,-2802,-4939,-6099,-5483,-3616,-1722,-565,-115,-11]⟩,⟨5,cg57,[0,172,682,1504,2187,2284,1748,975,379,93,11]⟩]⟩),
([0,3,1,4,5,2],⟨[-2,-2,-1],[1,2,1],[1],cg56,-1,4,0,1,[⟨4,cg57,[0,20,102,240,349,338,222,96,25,3]⟩,⟨5,cg55,[0,-28,-62,-6,223,521,665,557,318,121,28,3]⟩]⟩),
([0,3,1,5,2,4],⟨[-2,-3,-3,-1],[1,3,3,1],[1],cg57,-1,2,0,1,[⟨4,cg55,[0,24,124,352,664,908,931,725,427,186,57,11,1]⟩,⟨5,cg56,[0,-28,-150,-442,-901,-1371,-1611,-1476,-1052,-575,-234,-67,-12,-1]⟩]⟩),
([0,3,1,5,4,2],⟨[-2,-3,-3,-1],[1,3,3,1],[1],cg57,-1,34,0,1,[⟨4,cg56,[0,164,726,1488,1815,1290,347,-287,-374,-200,-57,-7]⟩,⟨5,cg55,[0,-232,-904,-2106,-3334,-3799,-2996,-1342,126,718,581,257,64,7]⟩]⟩),
([0,3,2,1,4,5],⟨[1],[1,1],[1],cg58,1,1,0,2,[⟨5,cg59,[0,0,-8,-32,-70,-98,-95,-64,-29,-8,-1]⟩]⟩),
([0,3,2,1,5,4],⟨[1],[1,1],[1],cg58,1,11,0,1,[⟨4,cg59,[0,-76,-242,-416,-441,-308,-139,-38,-5]⟩,⟨5,cg139,[0,84,318,636,809,704,424,172,43,5]⟩]⟩),
([0,3,2,4,1,5],⟨[-2,-2,-1],[0,1,1],[1],cg139,-1,32,0,1,[⟨4,cg58,[0,-16,-388,-1290,-2432,-3001,-2600,-1607,-691,-190,-25]⟩,⟨5,cg59,[0,1648,7408,17192,25954,27736,21747,12623,5346,1576,290,25]⟩]⟩),
([0,3,2,4,5,1],⟨[-2,-2,-1],[0,1,1],[1],cg139,-1,104,0,1,[⟨4,cg59,[0,1108,3874,7186,8417,6679,3640,1335,307,34]⟩,⟨5,cg58,[0,104,0,-978,-3186,-5635,-6620,-5476,-3196,-1267,-307,-34]⟩]⟩),
([0,3,2,5,1,4],⟨[-1,-1,-1],[0,1,1],[1],cg59,-1,7,0,1,[⟨4,cg58,[0,-28,-94,-90,93,395,564,478,254,81,12]⟩,⟨5,cg139,[0,-164,-686,-1640,-2689,-3290,-3080,-2202,-1172,-440,-105,-12]⟩]⟩),
([0,3,2,5,4,1],⟨[-1,-1,-1],[0,1,1],[1],cg59,-1,7,0,1,[⟨4,cg139,[0,48,156,286,340,287,176,77,22,3]⟩,⟨5,cg58,[0,28,130,332,561,694,649,466,253,99,25,3]⟩]⟩),
([0,3,4,1,2,5],⟨[1],[1,2,1],[1],cg60,1,2,0,1,[⟨4,cg61,[0,12,82,240,441,560,515,346,167,55,11,1]⟩,⟨5,cg62,[0,-32,-180,-482,-818,-963,-817,-503,-221,-66,-12,-1]⟩]⟩),
([0,3,4,1,5,2],⟨[1],[1,2,1],[1],cg60,1,38,0,1,[⟨4,cg62,[0,212,530,626,249,-251,-420,-266,-84,-11]⟩,⟨5,cg61,[0,-568,-2368,-5126,-6812,-5447,-1443,2496,4062,3272,1693,573,117,11]⟩]⟩),
([0,3,4,2,1,5],⟨[2,1],[0,1,1],[1],cg61,1,96,0,1,[⟨4,cg60,[0,48,-288,-1040,-1878,-2004,-1389,-589,-100,44,34,7]⟩,⟨5,cg62,[0,-336,-848,-1092,-632,44,332,195,24,-20,-7]⟩]⟩),
([0,3,4,2,5,1],⟨[2,1],[0,1,1],[1],cg61,1,592,0,1,[⟨4,cg62,[0,-324,-2754,-5994,-7695,-5751,-2511,-486]⟩,⟨5,cg60,[0,592,-1352,-18376,-60352,-116080,-153230,-148602,-109254,-61587,-26316,-8154,-1647,-162]⟩]⟩),
([0,3,4,5,1,2],⟨[-2,-3,-3,-1],[0,1,2,1],[1],cg62,-1,352,0,1,[⟨4,cg60,[0,-176,1040,21192,73914,146474,194541,185782,131136,67991,24805,5675,601]⟩,⟨5,cg61,[0,336,24256,157868,534792,1202808,1979660,2498203,2473632,1936537,1193288,568955,203064,51111,8079,601]⟩]⟩),
([0,3,4,5,2,1],⟨[-2,-3,-3,-1],[0,1,2,1],[1],cg62,-1,16,0,1,[⟨4,cg61,[0,-284,-1806,-5382,-10309,-14023,-14197,-10881,-6288,-2669,-786,-143,-12]⟩,⟨5,cg60,[0,16,-1736,-10216,-30888,-62328,-92574,-105994,-95616,-68385,-38538,-16796,-5468,-1251,-179,-12]⟩]⟩),
([0,3,5,1,2,4],⟨[1],[1,3,3,1],[1],cg63,1,7,0,1,[⟨4,cg64,[0,212,958,1916,2021,606,-1450,-2593,-2288,-1281,-465,-101,-10]⟩,⟨5,cg65,[0,-272,-1172,-2602,-3376,-2207,720,3488,4338,3286,1665,556,111,10]⟩]⟩),
([0,3,5,1,4,2],⟨[1],[1,3,3,1],[1],cg63,1,14,0,1,[⟨4,cg65,[0,80,268,426,354,81,-145,-176,-94,-26,-3]⟩,⟨5,cg64,[0,-428,-2246,-6158,-10961,-13489,-11203,-5002,1298,4444,4194,2456,974,257,41,3]⟩]⟩),
([0,3,5,2,1,4],⟨[1],[0,1,1],[1],cg64,1,7,0,1,[⟨4,cg63,[0,28,38,-34,-201,-333,-322,-200,-80,-19,-2]⟩,⟨5,cg65,[0,-32,-64,-48,56,166,196,139,63,17,2]⟩]⟩),
([0,3,5,2,4,1],⟨[1],[0,1,1],[1],cg64,1,14,0,1,[⟨4,cg65,[0,80,240,304,170,-56,-139,-85,-19]⟩,⟨5,cg63,[0,56,324,1152,2610,4262,5174,4795,3383,1785,669,161,19]⟩]⟩),
([0,3,5,4,1,2],⟨[2,2,1],[0,1,2,1],[1],cg65,1,32,0,1,[⟨4,cg63,[0,16,-292,-750,-1058,-809,-345,-53,6]⟩,⟨5,cg64,[0,1072,5776,15384,26422,31746,27595,17314,7594,2144,312,4,-3]⟩]⟩),
([0,3,5,4,2,1],⟨[2,2,1],[0,1,2,1],[1],cg65,1,8,0,1,[⟨4,cg64,[0,-900,-3526,-6808,-8095,-6064,-2539,-42,687,467,157,23]⟩,⟨5,cg63,[0,8,-8,-890,-3312,-6705,-8471,-6956,-3285,-239,817,578,180,23]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair15_48_ok : pair15_48.all (check m1 m5) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair15_72 : List Entry := [
([0,4,1,2,3,5],⟨[-2,-3,-1],[2,2,1],[1],cg66,-1,8,0,1,[⟨4,cg67,[0,28,82,106,64,-8,-39,-26,-8,-1]⟩,⟨5,cg68,[0,32,92,116,67,-12,-43,-27,-8,-1]⟩]⟩),
([0,4,1,2,5,3],⟨[-2,-3,-1],[2,2,1],[1],cg66,-1,128,0,1,[⟨4,cg68,[0,1266,4863,8921,10011,7138,3175,819,95]⟩,⟨5,cg67,[0,64,2516,11052,23265,30022,25385,14022,4908,1009,95]⟩]⟩),
([0,4,1,3,2,5],⟨[-1,-2,-1],[2,2,1],[1],cg67,1,9,0,1,[⟨4,cg66,[0,46,219,510,742,726,485,214,57,7]⟩,⟨5,cg68,[0,52,218,474,671,655,449,207,57,7]⟩]⟩),
([0,4,1,3,5,2],⟨[-1,-2,-1],[2,2,1],[1],cg67,1,9,0,1,[⟨4,cg68,[0,34,119,209,229,161,73,19,2]⟩,⟨5,cg66,[0,28,118,230,269,198,88,21,2]⟩]⟩),
([0,4,1,5,2,3],⟨[-2,-3,-3,-1],[2,4,3,1],[1],cg68,1,128,0,1,[⟨4,cg66,[0,-1110,-4687,-9804,-13007,-11689,-7276,-3078,-826,-122,-7]⟩,⟨5,cg67,[0,64,-2268,-10520,-23607,-34031,-34129,-24672,-12843,-4622,-1063,-136,-7]⟩]⟩),
([0,4,1,5,3,2],⟨[-2,-3,-3,-1],[2,4,3,1],[1],cg68,1,8,0,1,[⟨4,cg67,[0,68,390,1006,1594,1714,1288,679,242,52,5]⟩,⟨5,cg66,[0,-72,-352,-828,-1239,-1290,-967,-526,-200,-47,-5]⟩]⟩),
([0,4,2,1,3,5],⟨[0,1],[2,2,1],[1],cg69,1,64,0,1,[⟨4,cg70,[0,114,303,343,146,-104,-157,-74,-13]⟩,⟨5,cg71,[0,64,-228,-980,-1401,-878,153,610,392,113,13]⟩]⟩),
([0,4,2,1,5,3],⟨[0,1],[2,2,1],[1],cg69,1,8,0,1,[⟨4,cg71,[0,4,-66,-242,-398,-387,-220,-68,-9]⟩,⟨5,cg70,[0,120,616,1584,2595,2917,2305,1260,451,95,9]⟩]⟩),
([0,4,2,3,1,5],⟨[0,-1,-1],[2,2,1],[1],cg70,1,64,0,1,[⟨4,cg69,[0,-26,-85,-190,-305,-334,-248,-107,-19]⟩,⟨5,cg71,[0,64,12,-176,-317,-373,-376,-406,-317,-126,-19]⟩]⟩),
([0,4,2,3,5,1],⟨[0,-1,-1],[2,2,1],[1],cg70,1,8,0,1,[⟨4,cg71,[0,4,26,40,12,-37,-58,-34,-7]⟩,⟨5,cg69,[0,48,180,360,469,412,246,89,14]⟩]⟩),
([0,4,2,5,1,3],⟨[-1,-1,-1],[2,2,1],[1],cg71,1,7,0,1,[⟨4,cg69,[0,54,165,247,219,107,23,-3,-2]⟩,⟨5,cg70,[0,68,266,516,644,548,323,124,20,-5,-2]⟩]⟩),
([0,4,2,5,3,1],⟨[-1,-1,-1],[2,2,1],[1],cg71,1,7,0,1,[⟨4,cg70,[0,2,13,40,67,69,44,15,2]⟩,⟨5,cg69,[0,16,34,29,4,-16,-11,-2]⟩]⟩),
([0,4,3,1,2,5],⟨[-1],[2,2,1],[1],cg72,1,9,0,1,[⟨4,cg73,[0,-4,-6,0,1,-12,-28,-27,-12,-2]⟩,⟨5,cg74,[0,-10,-11,3,5,-17,-43,-37,-14,-2]⟩]⟩),
([0,4,3,1,5,2],⟨[-1],[2,2,1],[1],cg72,1,9,0,1,[⟨4,cg74,[0,-22,-99,-190,-211,-141,-50,-7]⟩,⟨5,cg73,[0,-16,-160,-566,-1207,-1787,-1917,-1508,-848,-319,-71,-7]⟩]⟩),
([0,4,3,2,1,5],⟨[-2,-1],[2,2,1],[1],cg73,1,8,0,1,[⟨4,cg72,[0,-100,-342,-614,-786,-770,-599,-344,-118,-17]⟩,⟨5,cg74,[0,96,388,660,607,265,-24,-67,-17]⟩]⟩),
([0,4,3,2,5,1],⟨[-2,-1],[2,2,1],[1],cg73,1,128,0,1,[⟨4,cg74,[0,542,1719,2536,2176,999,182]⟩,⟨5,cg72,[0,64,1164,5124,11055,15134,14597,10462,5919,2587,727,91]⟩]⟩),
([0,4,3,5,1,2],⟨[-2,-3,-3,-1],[2,2,1],[1],cg74,-1,8,0,1,[⟨4,cg72,[0,196,866,2028,3294,3932,3490,2239,956,236,25]⟩,⟨5,cg73,[0,200,1552,5888,14293,24752,32188,32110,24636,14317,6076,1764,311,25]⟩]⟩),
([0,4,3,5,2,1],⟨[-2,-3,-3,-1],[2,2,1],[1],cg74,-1,128,0,1,[⟨4,cg73,[0,358,1733,4587,8125,10096,8941,5510,2217,518,53]⟩,⟨5,cg72,[0,64,700,4472,14607,30791,46553,52452,44593,28206,12732,3824,677,53]⟩]⟩),
([0,4,5,1,2,3],⟨[0,-1],[2,4,3,1],[1],cg75,1,8,0,1,[⟨4,cg76,[0,4,138,744,1948,3179,3531,2740,1478,531,114,11]⟩,⟨5,cg77,[0,296,1760,5220,10081,13897,14238,10987,6341,2665,770,136,11]⟩]⟩),
([0,4,5,1,3,2],⟨[0,-1],[2,4,3,1],[1],cg75,1,64,0,1,[⟨4,cg77,[0,430,4459,13510,22906,25092,18179,8650,2435,297]⟩,⟨5,cg76,[0,64,796,11100,51975,141126,260909,351680,357182,275797,160636,68577,20172,3623,297]⟩]⟩),
([0,4,5,2,1,3],⟨[-1,-1],[2,2,1],[1],cg76,1,7,0,1,[⟨4,cg75,[0,-34,-81,-40,128,308,333,212,79,13]⟩,⟨5,cg77,[0,-20,-94,-174,-180,-79,41,80,53,13]⟩]⟩),
([0,4,5,2,3,1],⟨[-1,-1],[2,2,1],[1],cg76,1,7,0,1,[⟨4,cg77,[0,-176,-664,-1232,-1384,-968,-400,-72]⟩,⟨5,cg75,[0,-162,-861,-2354,-4276,-5615,-5552,-4188,-2386,-992,-272,-36]⟩]⟩),
([0,4,5,3,1,2],⟨[0,1,2,1],[2,2,1],[1],cg77,1,64,0,1,[⟨4,cg75,[0,-326,-1397,-3149,-4930,-5934,-5653,-4139,-2161,-690,-97]⟩,⟨5,cg76,[0,64,652,3088,8299,15843,24142,31090,34232,31171,22392,12002,4425,981,97]⟩]⟩),
([0,4,5,3,2,1],⟨[0,1,2,1],[2,2,1],[1],cg77,1,8,0,1,[⟨4,cg76,[0,4,10,-28,-130,-337,-626,-807,-718,-408,-129,-17]⟩,⟨5,cg75,[0,-32,-4,368,1299,2599,3666,3999,3518,2504,1401,571,146,17]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair15_72_ok : pair15_72.all (check m1 m5) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair15_96 : List Entry := [
([0,5,1,2,3,4],⟨[-1,-2,-1],[1,1,1],[1],cg78,-1,2,0,1,[⟨4,cg79,[0,0,-28,-66,-72,-43,-14,-2]⟩,⟨5,cg140,[0,-4,18,68,101,86,45,14,2]⟩]⟩),
([0,5,1,2,4,3],⟨[-1,-2,-1],[1,1,1],[1],cg78,-1,1,0,3,[⟨5,cg79,[0,0,0,32,176,504,948,1280,1288,978,557,232,67,12,1]⟩]⟩),
([0,5,1,3,2,4],⟨[-1,-3,-3,-1],[2,3,3,1],[1],cg79,1,9,0,1,[⟨4,cg78,[0,188,710,1470,1971,1783,1084,426,98,10]⟩,⟨5,cg140,[0,-100,-394,-1014,-1843,-2313,-1985,-1152,-436,-98,-10]⟩]⟩),
([0,5,1,3,4,2],⟨[-1,-3,-3,-1],[2,3,3,1],[1],cg79,1,9,0,1,[⟨4,cg140,[0,-40,-100,-156,-162,-116,-54,-15,-2]⟩,⟨5,cg78,[0,68,254,540,791,822,603,306,103,21,2]⟩]⟩),
([0,5,1,4,2,3],⟨[-2,-4,-3,-1],[2,3,3,1],[1],cg140,-1,32,0,2,[⟨4,cg78,[0,0,-1696,-9232,-26008,-48444,-65464,-66988,-52882,-32279,-15042,-5190,-1250,-187,-13]⟩,⟨5,cg79,[0,0,64,-736,-5568,-17736,-35436,-50044,-52704,-42430,-26311,-12475,-4410,-1102,-174,-13]⟩]⟩),
([0,5,1,4,3,2],⟨[-2,-4,-3,-1],[2,3,3,1],[1],cg140,-1,8,0,2,[⟨4,cg79,[0,0,-16,-112,-372,-776,-1128,-1196,-941,-548,-231,-67,-12,-1]⟩,⟨5,cg78,[0,0,0,208,1120,3092,5604,7320,7196,5429,3155,1397,458,105,15,1]⟩]⟩),
([0,5,2,1,3,4],⟨[0,1],[1,1,1],[1],cg80,1,14,0,1,[⟨4,cg81,[0,-208,-1072,-2220,-2532,-1772,-768,-195,-23]⟩,⟨5,cg82,[0,-28,-90,-744,-2425,-3954,-3857,-2391,-940,-218,-23]⟩]⟩),
([0,5,2,1,4,3],⟨[0,1],[1,1,1],[1],cg80,1,2,0,1,[⟨4,cg82,[0,-4,50,192,295,254,130,38,5]⟩,⟨5,cg81,[0,80,492,1354,2186,2297,1643,806,264,53,5]⟩]⟩),
([0,5,2,3,1,4],⟨[0,-1,-1],[1,1,1],[1],cg81,1,14,0,1,[⟨4,cg80,[0,72,220,328,370,338,220,87,15]⟩,⟨5,cg82,[0,-28,-78,-74,-91,-335,-652,-661,-379,-117,-15]⟩]⟩),
([0,5,2,3,4,1],⟨[0,-1,-1],[1,1,1],[1],cg81,1,2,0,1,[⟨4,cg82,[0,-4,-10,-2,19,29,20,7,1]⟩,⟨5,cg80,[0,8,24,46,76,91,71,34,9,1]⟩]⟩),
([0,5,2,4,1,3],⟨[-2,-2,-1],[1,1,1],[1],cg82,-1,28,0,1,[⟨4,cg80,[0,-228,-546,-562,-319,-67,31,32,9]⟩,⟨5,cg81,[0,-428,-1926,-3622,-3745,-2215,-563,167,195,68,9]⟩]⟩),
([0,5,2,4,3,1],⟨[-2,-2,-1],[1,1,1],[1],cg82,-1,28,0,1,[⟨4,cg81,[0,332,1466,2756,2953,1988,849,219,27]⟩,⟨5,cg80,[0,692,3022,5932,6969,5436,2918,1068,246,27]⟩]⟩),
([0,5,3,1,2,4],⟨[-1],[2,3,3,1],[1],cg83,1,9,0,1,[⟨4,cg84,[0,-92,-538,-1508,-2563,-2874,-2204,-1157,-402,-84,-8]⟩,⟨5,cg141,[0,52,334,1224,2807,4210,4299,3043,1483,478,92,8]⟩]⟩),
([0,5,3,1,4,2],⟨[-1],[2,3,3,1],[1],cg83,1,9,0,1,[⟨4,cg141,[0,-56,-236,-432,-448,-284,-109,-23,-2]⟩,⟨5,cg84,[0,124,866,3196,7529,12144,14001,11823,7378,3380,1108,246,33,2]⟩]⟩),
([0,5,3,2,1,4],⟨[-1],[1,1,1],[1],cg84,1,2,0,1,[⟨4,cg83,[0,0,4,10,10,5,1]⟩,⟨5,cg141,[0,4,6,0,-5,-4,-1]⟩]⟩),
([0,5,3,2,4,1],⟨[-1],[1,1,1],[1],cg84,1,1,0,1,[⟨5,cg83,[0,2,3,1]⟩]⟩),
([0,5,3,4,1,2],⟨[-2,-2,-1],[2,3,3,1],[1],cg141,1,8,0,1,[⟨4,cg83,[0,-68,-318,-660,-795,-602,-287,-80,-10]⟩,⟨5,cg84,[0,-128,-908,-2666,-4488,-4887,-3602,-1804,-592,-115,-10]⟩]⟩),
([0,5,3,4,2,1],⟨[-2,-2,-1],[2,3,3,1],[1],cg141,1,32,0,1,[⟨4,cg84,[0,-56,144,1034,2044,2155,1371,531,116,11]⟩,⟨5,cg83,[0,16,-32,72,546,776,261,-431,-591,-332,-94,-11]⟩]⟩),
([0,5,4,1,2,3],⟨[0,1],[2,3,3,1],[1],cg85,1,32,0,1,[⟨4,cg86,[0,-16,608,3000,6778,9518,9133,6170,2912,918,174,15]⟩,⟨5,cg87,[0,1120,6728,19244,34640,43504,39926,27267,13830,5096,1296,204,15]⟩]⟩),
([0,5,4,1,3,2],⟨[0,1],[2,3,3,1],[1],cg85,1,112,0,1,[⟨4,cg87,[0,-2740,-11254,-22060,-26859,-21860,-12061,-4355,-931,-90]⟩,⟨5,cg86,[0,-112,-5368,-39088,-134696,-286980,-423586,-458024,-372800,-230322,-107196,-36628,-8709,-1291,-90]⟩]⟩),
([0,5,4,2,1,3],⟨[1,1],[1,1,1],[1],cg86,1,14,0,1,[⟨4,cg85,[0,44,22,-246,-617,-771,-602,-304,-93,-13]⟩,⟨5,cg87,[0,-16,60,186,110,-141,-285,-211,-80,-13]⟩]⟩),
([0,5,4,2,3,1],⟨[1,1],[1,1,1],[1],cg86,1,14,0,1,[⟨4,cg87,[0,228,818,1190,905,367,62]⟩,⟨5,cg85,[0,-200,-1816,-6410,-12886,-17019,-15726,-10414,-4919,-1596,-323,-31]⟩]⟩),
([0,5,4,3,1,2],⟨[0,-1,-2,-1],[2,3,3,1],[1],cg87,1,112,0,1,[⟨4,cg85,[0,1180,4490,7348,5879,890,-2724,-2793,-1289,-295,-26]⟩,⟨5,cg86,[0,-112,-2360,-9008,-17688,-26228,-37818,-51384,-56116,-45166,-25886,-10248,-2651,-399,-26]⟩]⟩),
([0,5,4,3,2,1],⟨[0,-1,-2,-1],[2,3,3,1],[1],cg87,1,32,0,1,[⟨4,cg86,[0,-16,16,288,458,-170,-1245,-1662,-1173,-484,-111,-11]⟩,⟨5,cg85,[0,0,-584,-2364,-4548,-5932,-6482,-6519,-5675,-3847,-1879,-617,-122,-11]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair15_96_ok : pair15_96.all (check m1 m5) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair15 : Batch := ⟨m1,m5,pair15_0 ++ pair15_24 ++ pair15_48 ++ pair15_72 ++ pair15_96⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair15_ok : pair15.ok := join (join (join (join (pair15_0_ok) pair15_24_ok) pair15_48_ok) pair15_72_ok) pair15_96_ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair16_0 : List Entry := [
([0,1,2,3,4,5],⟨[0,1],[1],[1],cg88,1,1,0,1,[⟨5,cg142,[-4,-10,-10,-5,-1]⟩]⟩),
([0,1,2,3,5,4],⟨[0,1],[1],[1],cg88,1,1,0,1,[⟨5,cg143,[-2,-4,-3,-1]⟩]⟩),
([0,1,2,4,3,5],⟨[0,2,2,1],[1],[1],cg143,1,1,0,1,[⟨4,cg88,[-4,-6,0,9,6,-13,-29,-29,-17,-6,-1]⟩,⟨5,cg142,[0,8,24,22,-16,-53,-25,66,142,144,91,37,9,1]⟩]⟩),
([0,1,2,4,5,3],⟨[0,2,2,1],[1],[1],cg143,1,1,0,1,[⟨4,cg142,[4,6,-48,-217,-450,-583,-509,-303,-119,-28,-3]⟩,⟨5,cg88,[-8,-56,-198,-428,-593,-477,-47,441,673,575,325,122,28,3]⟩]⟩),
([0,1,2,5,3,4],⟨[0,1,1],[1],[1],cg142,1,1,0,1,[⟨4,cg88,[-28,-118,-258,-377,-399,-319,-192,-83,-23,-3]⟩,⟨5,cg143,[12,62,166,271,277,158,7,-66,-54,-20,-3]⟩]⟩),
([0,1,2,5,4,3],⟨[0,1,1],[1],[1],cg142,1,5,0,1,[⟨4,cg143,[-28,-74,-68,25,134,154,93,30,4]⟩,⟨5,cg88,[36,246,832,1823,2870,3391,3053,2084,1049,368,80,8]⟩]⟩),
([0,1,3,2,4,5],⟨[-1,-1],[1],[1],cg144,-1,1,0,2,[⟨4,cg89,[0,0,-16,-80,-180,-240,-208,-120,-45,-10,-1]⟩]⟩),
([0,1,3,2,5,4],⟨[-1,-1],[1],[1],cg144,-1,1,0,1,[⟨5,cg89,[0,-4,-10,-10,-5,-1]⟩]⟩),
([0,1,3,4,2,5],⟨[-2,-2,-1],[1,1],[-1,0,1,1],cg89,-1,1,0,0,[⟨5,cg240,[-1]⟩]⟩),
([0,1,3,4,5,2],⟨[-2,-2,-1],[1,1],[1],cg89,-1,1,0,0,[⟨4,cg240,[4,9,3]⟩,⟨5,cg144,[-7,-26,-46,-50,-34,-15,-3]⟩]⟩),
([0,1,3,5,2,4],⟨[-1,-2,-1],[0,1],[1],cg240,-1,1,0,0,[⟨4,cg144,[-4,-3,-1,2]⟩,⟨5,cg89,[-5,-4,1,3,1,-1]⟩]⟩),
([0,1,3,5,4,2],⟨[-1,-2,-1],[0,1],[1],cg240,-1,1,0,0,[⟨4,cg89,[17,18,2]⟩,⟨5,cg144,[16,21,14,-11,-18,-10,-1]⟩]⟩),
([0,1,4,2,3,5],⟨[-1,-2,-2,-1],[1],[1],cg90,-1,1,0,0,[⟨4,cg91,[1,19,38,34,17,4]⟩,⟨5,cg92,[3,32,111,225,298,277,182,84,25,4]⟩]⟩),
([0,1,4,2,5,3],⟨[-1,-2,-2,-1],[1],[1],cg90,-1,11,0,0,[⟨4,cg92,[-45,-167,-314,-334,-232,-96,-20]⟩,⟨5,cg91,[-79,-321,-876,-1509,-1664,-1202,-560,-156,-20]⟩]⟩),
([0,1,4,3,2,5],⟨[1,1,1],[1,1],[1],cg91,1,11,0,0,[⟨4,cg90,[-61,-286,-291,-145,-34]⟩,⟨5,cg92,[355,1294,2527,3044,2452,1298,426,68]⟩]⟩),
([0,1,4,3,5,2],⟨[1,1,1],[1,1],[1],cg91,1,5,0,0,[⟨4,cg92,[52,34,10,-64,-46,-17]⟩,⟨5,cg90,[-71,-190,-70,107,191,109,34]⟩]⟩),
([0,1,4,5,2,3],⟨[1,2,1],[1],[1],cg92,1,7,0,0,[⟨4,cg90,[5,3,-51,-48,-17]⟩,⟨5,cg91,[-37,-195,-473,-605,-444,-181,-34]⟩]⟩),
([0,1,4,5,3,2],⟨[1,2,1],[1],[1],cg92,1,1,0,0,[⟨4,cg91,[17,57,63,31,7]⟩,⟨5,cg90,[-23,-56,-29,33,56,31,7]⟩]⟩),
([0,1,5,2,3,4],⟨[-1,-1,-1],[1],[1],cg93,-1,5,0,0,[⟨4,cg94,[-7,6,4]⟩,⟨5,cg145,[2,22,44,60,49,22,4]⟩]⟩),
([0,1,5,2,4,3],⟨[-1,-1,-1],[1],[1],cg93,-1,1,0,1,[⟨5,cg94,[2,3,1]⟩]⟩),
([0,1,5,3,2,4],⟨[1,1,1],[0,1],[1],cg94,1,1,0,0,[⟨4,cg93,[11,53,62,38,8]⟩,⟨5,cg145,[-12,-60,-133,-174,-142,-68,-16]⟩]⟩),
([0,1,5,3,4,2],⟨[1,1,1],[0,1],[1],cg94,1,2,0,0,[⟨4,cg145,[-16,-33,-40,-24,-5]⟩,⟨5,cg93,[14,103,230,262,172,63,10]⟩]⟩),
([0,1,5,4,2,3],⟨[-2,-2,-1],[1],[1],cg145,-1,1,0,0,[⟨4,cg93,[4,24,38,22,5]⟩,⟨5,cg94,[-11,-23,-9,16,17,5]⟩]⟩),
([0,1,5,4,3,2],⟨[-2,-2,-1],[1],[1],cg145,-1,1,0,0,[⟨4,cg94,[-5,-7,-2]⟩,⟨5,cg93,[8,40,76,79,47,15,2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair16_0_ok : pair16_0.all (check m1 m6) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair16_24 : List Entry := [
([0,2,1,3,4,5],⟨[0,-1],[1,1],[1],cg95,1,7,0,1,[⟨4,cg96,[40,160,326,426,381,240,104,29,4]⟩,⟨5,cg146,[-52,-226,-502,-731,-755,-575,-323,-129,-33,-4]⟩]⟩),
([0,2,1,3,5,4],⟨[0,-1],[1,1],[1],cg95,1,1,0,1,[⟨4,cg146,[-20,-98,-238,-371,-403,-315,-177,-69,-17,-2]⟩,⟨5,cg96,[12,46,94,127,121,84,41,13,2]⟩]⟩),
([0,2,1,4,3,5],⟨[0,-2,-2,-1],[1,2,2,1],[1],cg96,1,1,0,1,[⟨4,cg95,[8,28,28,-56,-246,-457,-555,-484,-311,-146,-48,-10,-1]⟩,⟨5,cg146,[-4,-2,34,87,51,-166,-481,-675,-621,-401,-183,-57,-11,-1]⟩]⟩),
([0,2,1,4,5,3],⟨[0,-2,-2,-1],[1,2,2,1],[1,3,2,1],cg96,1,1,0,3,[⟨5,cg95,[0,0,64,480,1872,4888,9432,14124,16856,16254,12726,8069,4101,1638,497,108,15,1]⟩]⟩),
([0,2,1,5,3,4],⟨[0,-1,-1],[1,1,1],[1],cg146,1,1,0,1,[⟨4,cg95,[12,74,228,461,672,735,611,383,176,56,11,1]⟩,⟨5,cg96,[-4,-26,-62,-71,-21,57,96,76,35,9,1]⟩]⟩),
([0,2,1,5,4,3],⟨[0,-1,-1],[1,1,1],[1],cg146,1,11,0,1,[⟨4,cg96,[-20,-182,-608,-1169,-1482,-1294,-782,-316,-78,-9]⟩,⟨5,cg95,[84,430,1132,2021,2712,2880,2460,1670,869,325,78,9]⟩]⟩),
([0,2,3,1,4,5],⟨[-1],[1,1],[1],cg97,1,1,0,1,[⟨5,cg98,[-2,-5,-6,-4,-1]⟩]⟩),
([0,2,3,1,5,4],⟨[-1],[1,1],[1],cg97,1,7,0,0,[⟨4,cg98,[-12,-11,-8,-2]⟩,⟨5,cg241,[5,3,6,2]⟩]⟩),
([0,2,3,4,1,5],⟨[-2,-2,-1],[1,2,1],[1],cg241,-1,1,0,0,[⟨4,cg97,[-1,2,3,1]⟩,⟨5,cg98,[-2,-10,-14,-11,-5,-1]⟩]⟩),
([0,2,3,4,5,1],⟨[-2,-2,-1],[1,2,1],[1],cg241,-1,1,0,0,[⟨4,cg98,[1,-11,-23,-14,-4]⟩,⟨5,cg97,[2,-20,-29,-27,-14,-4]⟩]⟩),
([0,2,3,5,1,4],⟨[-1,-1],[0,1],[1,2,4,3,1],cg98,-1,1,0,0,[⟨4,cg97,[-1]⟩]⟩),
([0,2,3,5,4,1],⟨[-1,-1],[0,1],[1],cg98,-1,7,0,0,[⟨4,cg241,[9,-1,-2]⟩,⟨5,cg97,[-2,-4,-1,2]⟩]⟩),
([0,2,4,1,3,5],⟨[-1],[1,2,2,1],[1],cg99,1,5,0,0,[⟨4,cg100,[4,-6,-40,-65,-63,-34,-8]⟩,⟨5,cg101,[13,17,32,82,142,154,105,42,8]⟩]⟩),
([0,2,4,1,5,3],⟨[-1],[1,2,2,1],[1],cg99,1,11,0,0,[⟨4,cg101,[-18,21,60,59,33,6]⟩,⟨5,cg100,[-25,-30,-83,-242,-442,-509,-381,-182,-51,-6]⟩]⟩),
([0,2,4,3,1,5],⟨[1],[1,2,1],[1],cg100,1,3,0,0,[⟨4,cg99,[5,25,27,12,2]⟩,⟨5,cg101,[27,61,66,41,14,2]⟩]⟩),
([0,2,4,3,5,1],⟨[1],[1,2,1],[1],cg100,1,11,0,0,[⟨4,cg101,[-8,-42,-28,-5]⟩,⟨5,cg99,[-7,-96,-191,-199,-118,-38,-5]⟩]⟩),
([0,2,4,5,1,3],⟨[1,1],[1,1,1],[1],cg101,1,1,0,0,[⟨4,cg99,[0,-3,4]⟩,⟨5,cg100,[-1,-18,-37,-44,-26,-8]⟩]⟩),
([0,2,4,5,3,1],⟨[1,1],[1,1,1],[1],cg101,1,2,0,0,[⟨4,cg100,[13,32,36,25,6]⟩,⟨5,cg99,[18,38,42,35,19,6]⟩]⟩),
([0,2,5,1,3,4],⟨[-1],[1,1,1],[1],cg102,1,11,0,0,[⟨4,cg103,[19,77,122,135,77,21]⟩,⟨5,cg147,[-30,-25,-29,-58,-56,-21]⟩]⟩),
([0,2,5,1,4,3],⟨[-1],[1,1,1],[1],cg102,1,1,0,2,[⟨5,cg103,[-8,-48,-142,-270,-361,-352,-252,-130,-46,-10,-1]⟩]⟩),
([0,2,5,3,1,4],⟨[1],[0,1],[1],cg103,1,1,0,0,[⟨4,cg102,[-4,-9,-6,-2]⟩,⟨5,cg147,[-5,-6,-2]⟩]⟩),
([0,2,5,3,4,1],⟨[1],[0,1],[1],cg103,1,5,0,0,[⟨4,cg147,[8,-8]⟩,⟨5,cg102,[13,6,-6,-8,-4]⟩]⟩),
([0,2,5,4,1,3],⟨[-2,-2,-1],[1,1,1],[1],cg147,-1,1,0,0,[⟨4,cg102,[-3,-6,0,1,1]⟩,⟨5,cg103,[-8,-21,-28,-18,-1,6,4,1]⟩]⟩),
([0,2,5,4,3,1],⟨[-2,-2,-1],[1,1,1],[1],cg147,-1,1,0,0,[⟨4,cg103,[31,55,65,33,9]⟩,⟨5,cg102,[52,156,194,131,51,9]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair16_24_ok : pair16_24.all (check m1 m6) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair16_48 : List Entry := [
([0,3,1,2,4,5],⟨[-1,-1],[0,1],[1],cg104,-1,5,0,0,[⟨4,cg148,[7,3,5,4]⟩,⟨5,cg105,[2,-1,-4]⟩]⟩),
([0,3,1,2,5,4],⟨[-1,-1],[0,1],[1],cg104,-1,1,0,0,[⟨4,cg105,[-1,-1,-2,-1]⟩,⟨5,cg148,[-2,-1]⟩]⟩),
([0,3,1,4,2,5],⟨[-2,-2,-1],[1,1,1],[1],cg148,-1,1,0,0,[⟨4,cg104,[4,7,8,5,2]⟩,⟨5,cg105,[-7,-9,-7,-2]⟩]⟩),
([0,3,1,4,5,2],⟨[-2,-2,-1],[1,1,1],[1],cg148,-1,1,0,0,[⟨4,cg105,[1,0,-6,-4,-3]⟩,⟨5,cg104,[-2,-9,-8,-6]⟩]⟩),
([0,3,1,5,2,4],⟨[-1,-2,-1],[1,1,1],[1],cg105,-1,11,0,0,[⟨4,cg104,[-5,-58,-107,-138,-85,-25]⟩,⟨5,cg148,[-6,101,191,145,50]⟩]⟩),
([0,3,1,5,4,2],⟨[-1,-2,-1],[1,1,1],[1],cg105,-1,1,0,2,[⟨5,cg104,[-8,-40,-102,-168,-193,-159,-93,-37,-9,-1]⟩]⟩),
([0,3,2,1,4,5],⟨[1],[0,1],[1],cg106,1,7,0,0,[⟨4,cg242,[3,-3,-2]⟩,⟨5,cg107,[-10,1,9,7,2]⟩]⟩),
([0,3,2,1,5,4],⟨[1],[0,1],[1,2,4,3,1],cg106,1,1,0,0,[⟨4,cg107,[-1]⟩]⟩),
([0,3,2,4,1,5],⟨[-2,-2,-1],[1],[1],cg242,-1,1,0,0,[⟨4,cg106,[-2,-1,-1]⟩,⟨5,cg107,[3,10,12,9,4,1]⟩]⟩),
([0,3,2,4,5,1],⟨[-2,-2,-1],[1],[1],cg242,-1,1,0,0,[⟨4,cg107,[2,8,9,6,2]⟩,⟨5,cg106,[-5,-8,-10,-9,-6,-2]⟩]⟩),
([0,3,2,5,1,4],⟨[-1,-1],[1],[1],cg107,-1,7,0,0,[⟨4,cg106,[-3,-1,5]⟩,⟨5,cg242,[-4,10,9,5]⟩]⟩),
([0,3,2,5,4,1],⟨[-1,-1],[1],[1],cg107,-1,1,0,1,[⟨5,cg106,[2,5,6,4,1]⟩]⟩),
([0,3,4,1,2,5],⟨[1,1],[1,1,1],[1],cg108,1,2,0,2,[⟨4,cg109,[0,0,-80,-624,-2420,-6168,-11460,-16344,-18385,-16528,-11910,-6836,-3073,-1048,-256,-40,-3]⟩,⟨5,cg110,[0,0,96,928,4152,11840,24208,37644,45978,44892,35314,22383,11345,4522,1375,302,43,3]⟩]⟩),
([0,3,4,1,5,2],⟨[1,1],[1,1,1],[1],cg108,1,1,0,3,[⟨4,cg110,[0,0,0,0,64,480,1872,4888,9432,14124,16856,16254,12726,8069,4101,1638,497,108,15,1]⟩,⟨5,cg109,[0,0,0,-64,-672,-3632,-13096,-34960,-72956,-122924,-170626,-197572,-192209,-157556,-108718,-62849,-30161,-11839,-3715,-899,-158,-18,-1]⟩]⟩),
([0,3,4,2,1,5],⟨[1,2,1],[1],[1],cg109,1,11,0,1,[⟨4,cg108,[0,-8,92,400,844,1108,989,611,255,66,8]⟩,⟨5,cg110,[0,-4,-130,-322,-255,379,1279,1753,1492,850,321,74,8]⟩]⟩),
([0,3,4,2,5,1],⟨[1,2,1],[1],[1],cg109,1,3,0,1,[⟨4,cg110,[0,8,0,-70,-208,-325,-325,-217,-95,-25,-3]⟩,⟨5,cg108,[0,-60,-374,-1202,-2477,-3591,-3809,-2998,-1743,-731,-210,-37,-3]⟩]⟩),
([0,3,4,5,1,2],⟨[-1,-3,-3,-1],[1,1,1],[1],cg110,-1,11,0,1,[⟨4,cg108,[0,4,882,3914,8723,12395,12119,8380,4081,1352,278,27]⟩,⟨5,cg109,[0,52,1574,10496,36693,84412,140070,175583,170090,128389,75266,33758,11238,2626,386,27]⟩]⟩),
([0,3,4,5,2,1],⟨[-1,-3,-3,-1],[1,1,1],[1],cg110,-1,5,0,1,[⟨4,cg109,[0,-244,-2030,-7144,-15571,-23512,-25893,-21180,-12830,-5621,-1690,-313,-27]⟩,⟨5,cg108,[0,-468,-4170,-18862,-53825,-107017,-156450,-173099,-146860,-95613,-47226,-17224,-4400,-707,-54]⟩]⟩),
([0,3,5,1,2,4],⟨[0,1],[1,1,1],[1],cg149,1,1,0,1,[⟨4,cg111,[60,366,1110,2181,3049,3161,2466,1441,616,183,34,3]⟩,⟨5,cg112,[-32,-228,-790,-1724,-2615,-2884,-2351,-1413,-613,-183,-34,-3]⟩]⟩),
([0,3,5,1,4,2],⟨[0,1],[1,1,1],[1],cg149,1,11,0,1,[⟨4,cg112,[-16,-164,-578,-1148,-1489,-1322,-807,-327,-80,-9]⟩,⟨5,cg111,[-12,390,2672,8593,17750,26168,28880,24363,15771,7753,2818,719,116,9]⟩]⟩),
([0,3,5,2,1,4],⟨[0,1],[1],[1],cg111,1,1,0,1,[⟨4,cg149,[-20,-94,-204,-269,-230,-126,-41,-6]⟩,⟨5,cg112,[8,48,114,144,91,-5,-59,-49,-19,-3]⟩]⟩),
([0,3,5,2,4,1],⟨[0,1],[1],[1],cg111,1,7,0,1,[⟨4,cg112,[-24,-64,-62,12,101,119,72,23,3]⟩,⟨5,cg149,[20,174,552,999,1180,943,508,176,35,3]⟩]⟩),
([0,3,5,4,1,2],⟨[0,2,2,1],[1,1,1],[-1,0,1,1],cg112,1,1,0,1,[⟨5,cg111,[4,14,24,25,16,6,1]⟩]⟩),
([0,3,5,4,2,1],⟨[0,2,2,1],[1,1,1],[1],cg112,1,1,0,1,[⟨4,cg111,[4,-2,-36,-77,-48,101,295,394,337,196,76,18,2]⟩,⟨5,cg149,[-8,-40,-86,-80,63,357,687,871,805,551,274,94,20,2]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair16_48_ok : pair16_48.all (check m1 m6) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair16_72 : List Entry := [
([0,4,1,2,3,5],⟨[-1,-2,-2,-1],[0,2,2,1],[1],cg243,-1,11,0,1,[⟨4,cg113,[0,-76,-358,-932,-1644,-2071,-1903,-1253,-565,-159,-21]⟩,⟨5,cg114,[0,-54,-445,-1551,-3411,-5338,-6252,-5612,-3859,-1998,-745,-180,-21]⟩]⟩),
([0,4,1,2,5,3],⟨[-1,-2,-2,-1],[0,2,2,1],[1],cg243,-1,1,0,1,[⟨4,cg114,[0,-2,17,93,228,349,362,261,126,37,5]⟩,⟨5,cg113,[0,0,14,105,327,603,746,645,392,163,42,5]⟩]⟩),
([0,4,1,3,2,5],⟨[-1,-1,-1],[2,2,1],[2,5,6,3,1],cg113,1,1,0,1,[⟨5,cg114,[0,2,5,6,4,1]⟩]⟩),
([0,4,1,3,5,2],⟨[-1,-1,-1],[2,2,1],[1],cg113,1,1,0,1,[⟨4,cg114,[0,-22,-89,-197,-285,-287,-206,-101,-32,-5]⟩,⟨5,cg243,[0,-24,-108,-248,-356,-346,-233,-106,-32,-5]⟩]⟩),
([0,4,1,5,2,3],⟨[-1,-2,-1],[2,2,1],[2,5,7,4,1],cg114,1,1,0,1,[⟨5,cg113,[0,2,5,6,4,1]⟩]⟩),
([0,4,1,5,3,2],⟨[-1,-2,-1],[2,2,1],[1],cg114,1,5,0,1,[⟨4,cg113,[0,2,-5,-17,-13,11,33,29,12,2]⟩,⟨5,cg243,[0,-8,-6,13,23,6,-23,-27,-12,-2]⟩]⟩),
([0,4,2,1,3,5],⟨[1],[0,2,2,1],[1],cg244,1,1,0,1,[⟨4,cg115,[0,4,12,15,5,-12,-20,-15,-6,-1]⟩,⟨5,cg150,[0,-2,-13,-30,-34,-11,26,47,41,22,7,1]⟩]⟩),
([0,4,2,1,5,3],⟨[1],[0,2,2,1],[1],cg244,1,7,0,1,[⟨4,cg150,[0,8,24,34,30,17,8,4,1]⟩,⟨5,cg115,[0,6,-11,-89,-211,-301,-294,-215,-125,-60,-24,-7,-1]⟩]⟩),
([0,4,2,3,1,5],⟨[-1],[2,2,1],[1],cg115,1,1,0,1,[⟨5,cg150,[0,1,1]⟩]⟩),
([0,4,2,3,5,1],⟨[-1],[2,2,1],[1],cg115,1,1,0,1,[⟨5,cg244,[0,-2,-3,-1]⟩]⟩),
([0,4,2,5,1,3],⟨[-1,-1],[2,2,1],[2,3,2],cg150,1,1,0,1,[⟨5,cg115,[0,2,5,6,4,1]⟩]⟩),
([0,4,2,5,3,1],⟨[-1,-1],[2,2,1],[1],cg150,1,1,0,1,[⟨4,cg115,[0,-2,-3,1,7,9,5,1]⟩,⟨5,cg244,[0,-4,-10,-14,-15,-13,-10,-5,-1]⟩]⟩),
([0,4,3,1,2,5],⟨[-1,-1],[2,2,1],[1],cg151,1,1,0,2,[⟨4,cg116,[0,0,32,152,392,666,814,737,498,247,86,19,2]⟩,⟨5,cg245,[0,0,24,144,426,826,1147,1196,952,580,266,88,19,2]⟩]⟩),
([0,4,3,1,5,2],⟨[-1,-1],[2,2,1],[2,1,1],cg151,1,1,0,2,[⟨5,cg116,[0,0,8,32,70,98,95,64,29,8,1]⟩]⟩),
([0,4,3,2,1,5],⟨[-1,-2,-1],[2,2,1],[1],cg116,1,1,0,3,[⟨5,cg245,[0,0,0,-32,-176,-504,-948,-1280,-1288,-978,-557,-232,-67,-12,-1]⟩]⟩),
([0,4,3,2,5,1],⟨[-1,-2,-1],[2,2,1],[1],cg116,1,1,0,1,[⟨5,cg151,[0,1]⟩]⟩),
([0,4,3,5,1,2],⟨[-1,-3,-3,-1],[0,2,2,1],[1],cg245,-1,7,0,1,[⟨4,cg151,[0,-162,-593,-1084,-1224,-895,-419,-117,-15]⟩,⟨5,cg116,[0,-148,-952,-2869,-5461,-7225,-6909,-4807,-2386,-800,-162,-15]⟩]⟩),
([0,4,3,5,2,1],⟨[-1,-3,-3,-1],[0,2,2,1],[1],cg245,-1,1,0,1,[⟨4,cg116,[0,-48,-280,-630,-857,-733,-399,-124,-16]⟩,⟨5,cg151,[0,-46,-381,-1233,-2341,-2935,-2530,-1500,-587,-140,-16]⟩]⟩),
([0,4,5,1,2,3],⟨[-1],[2,2,1],[1],cg117,1,5,0,1,[⟨4,cg118,[0,-8,-22,-25,-8,14,19,10,2]⟩,⟨5,cg246,[0,-18,-59,-93,-78,-12,49,64,41,14,2]⟩]⟩),
([0,4,5,1,3,2],⟨[-1],[2,2,1],[2,3,4,3,1],cg117,1,1,0,1,[⟨5,cg118,[0,2,5,6,4,1]⟩]⟩),
([0,4,5,2,1,3],⟨[-1,-1,-1],[2,2,1],[1],cg118,1,1,0,1,[⟨4,cg117,[0,-6,-17,-19,0,29,41,30,12,2]⟩,⟨5,cg246,[0,-8,-20,-10,35,90,110,85,44,14,2]⟩]⟩),
([0,4,5,2,3,1],⟨[-1,-1,-1],[2,2,1],[2,3,3,2,1],cg118,1,1,0,1,[⟨5,cg117,[0,2,5,6,4,1]⟩]⟩),
([0,4,5,3,1,2],⟨[1,1,1],[0,2,2,1],[1],cg246,1,1,0,1,[⟨4,cg117,[0,10,27,23,-36,-131,-187,-162,-88,-28,-4]⟩,⟨5,cg118,[0,-8,-48,-92,-19,232,506,569,394,168,40,4]⟩]⟩),
([0,4,5,3,2,1],⟨[1,1,1],[0,2,2,1],[1],cg246,1,11,0,1,[⟨4,cg118,[0,-100,-720,-1983,-3104,-3074,-1923,-702,-112]⟩,⟨5,cg117,[0,122,909,3790,10649,21457,32109,36309,31129,20024,9390,3031,603,56]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair16_72_ok : pair16_72.all (check m1 m6) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair16_96 : List Entry := [
([0,5,1,2,3,4],⟨[-1,-1,-1],[0,1,1],[1],cg119,-1,1,0,1,[⟨4,cg120,[0,8,28,56,74,70,48,23,7,1]⟩,⟨5,cg152,[0,-12,-42,-88,-123,-128,-100,-59,-25,-7,-1]⟩]⟩),
([0,5,1,2,4,3],⟨[-1,-1,-1],[0,1,1],[1],cg119,-1,2,0,1,[⟨4,cg152,[0,12,38,70,85,75,49,23,7,1]⟩,⟨5,cg120,[0,-4,-10,-18,-21,-19,-12,-5,-1]⟩]⟩),
([0,5,1,3,2,4],⟨[-1,-1,-1],[1,2,1],[1],cg120,1,5,0,1,[⟨4,cg119,[0,-52,-154,-218,-135,49,175,168,90,28,4]⟩,⟨5,cg152,[0,32,100,186,194,87,-81,-183,-168,-90,-28,-4]⟩]⟩),
([0,5,1,3,4,2],⟨[-1,-1,-1],[1,2,1],[1],cg120,1,1,0,1,[⟨5,cg119,[-2,-1]⟩]⟩),
([0,5,1,4,2,3],⟨[-2,-2,-1],[1,2,1],[1],cg152,-1,1,0,1,[⟨4,cg119,[0,4,30,88,157,188,158,93,37,9,1]⟩,⟨5,cg120,[0,8,40,94,136,131,85,36,9,1]⟩]⟩),
([0,5,1,4,3,2],⟨[-2,-2,-1],[1,2,1],[1],cg152,-1,1,0,1,[⟨4,cg120,[0,4,2,-38,-125,-207,-215,-147,-65,-17,-2]⟩,⟨5,cg119,[0,16,104,336,672,920,896,626,309,103,21,2]⟩]⟩),
([0,5,2,1,3,4],⟨[1],[0,1,1],[1],cg153,1,1,0,1,[⟨4,cg154,[0,-4,-22,-64,-115,-142,-123,-75,-31,-8,-1]⟩,⟨5,cg155,[0,-8,-24,-50,-74,-87,-78,-52,-24,-7,-1]⟩]⟩),
([0,5,2,1,4,3],⟨[1],[0,1,1],[1],cg153,1,1,0,1,[⟨4,cg155,[0,0,0,4,10,14,11,5,1]⟩,⟨5,cg154,[0,4,6,8,19,58,111,141,123,75,31,8,1]⟩]⟩),
([0,5,2,3,1,4],⟨[-1],[1,1],[1],cg154,1,1,0,1,[⟨4,cg153,[0,-4,-6,-4,-1]⟩]⟩),
([0,5,2,3,4,1],⟨[-1],[1,1],[1],cg154,1,1,0,2,[⟨4,cg155,[0,0,-16,-64,-116,-124,-84,-36,-9,-1]⟩]⟩),
([0,5,2,4,1,3],⟨[-2,-2,-1],[1,1],[1],cg155,-1,1,0,1,[⟨4,cg153,[0,-8,-32,-70,-98,-95,-64,-29,-8,-1]⟩,⟨5,cg154,[0,-12,-70,-206,-405,-577,-621,-510,-318,-147,-48,-10,-1]⟩]⟩),
([0,5,2,4,3,1],⟨[-2,-2,-1],[1,1],[1,3,2,1],cg155,-1,1,0,3,[⟨5,cg153,[0,0,0,64,480,1872,4888,9432,14124,16856,16254,12726,8069,4101,1638,497,108,15,1]⟩]⟩),
([0,5,3,1,2,4],⟨[0,-1],[1,2,1],[1],cg247,1,1,0,1,[⟨4,cg121,[-28,-146,-368,-583,-636,-492,-271,-103,-25,-3]⟩,⟨5,cg122,[16,64,168,286,350,305,190,81,22,3]⟩]⟩),
([0,5,3,1,4,2],⟨[0,-1],[1,2,1],[1],cg247,1,5,0,1,[⟨4,cg122,[52,170,306,343,259,129,40,6]⟩,⟨5,cg121,[-84,-454,-1308,-2523,-3552,-3777,-3069,-1891,-864,-279,-58,-6]⟩]⟩),
([0,5,3,2,1,4],⟨[0,-1],[1,1],[1],cg121,1,1,0,1,[⟨5,cg122,[2,2,1]⟩]⟩),
([0,5,3,2,4,1],⟨[0,-1],[1,1],[1],cg121,1,2,0,1,[⟨4,cg122,[4,6,4,1]⟩]⟩),
([0,5,3,4,1,2],⟨[0,-2,-2,-1],[1,3,3,1],[1],cg122,1,1,0,1,[⟨4,cg247,[4,-54,-326,-787,-1143,-1088,-694,-288,-71,-8]⟩,⟨5,cg121,[0,48,204,338,30,-1049,-2547,-3529,-3355,-2287,-1116,-375,-79,-8]⟩]⟩),
([0,5,3,4,2,1],⟨[0,-2,-2,-1],[1,3,3,1],[1],cg122,1,1,0,1,[⟨4,cg121,[52,322,934,1695,2125,1917,1258,594,194,40,4]⟩,⟨5,cg247,[-48,-184,-360,-436,-348,-180,-56,-8]⟩]⟩),
([0,5,4,1,2,3],⟨[1],[1,2,1],[1],cg123,1,1,0,1,[⟨4,cg124,[0,20,82,178,253,255,188,101,38,9,1]⟩,⟨5,cg125,[0,28,158,446,821,1083,1069,803,458,194,58,11,1]⟩]⟩),
([0,5,4,1,3,2],⟨[1],[1,2,1],[1],cg123,1,7,0,1,[⟨4,cg125,[0,8,8,-22,-94,-165,-182,-136,-68,-21,-3]⟩,⟨5,cg124,[0,20,18,-78,-327,-643,-850,-822,-593,-314,-116,-27,-3]⟩]⟩),
([0,5,4,2,1,3],⟨[1,1,1],[1,1],[1],cg124,1,5,0,1,[⟨4,cg123,[0,88,384,914,1446,1661,1428,925,442,148,31,3]⟩,⟨5,cg125,[0,124,374,534,243,-449,-1070,-1194,-869,-436,-148,-31,-3]⟩]⟩),
([0,5,4,2,3,1],⟨[1,1,1],[1,1],[1],cg124,1,11,0,1,[⟨4,cg125,[0,-20,2,92,247,326,278,149,47,5,-1]⟩,⟨5,cg123,[0,-164,-662,-1660,-2829,-3644,-3602,-2794,-1686,-780,-259,-53,-3,1]⟩]⟩),
([0,5,4,3,1,2],⟨[-1,-1,-1],[1,3,3,1],[1],cg125,1,11,0,1,[⟨4,cg123,[0,76,274,-140,-2289,-6432,-10448,-11596,-9153,-5139,-1971,-469,-53]⟩,⟨5,cg124,[0,196,1266,4642,12019,23153,33721,37383,31457,19847,9134,2909,575,53]⟩]⟩),
([0,5,4,3,2,1],⟨[-1,-1,-1],[1,3,3,1],[1],cg125,1,1,0,1,[⟨4,cg124,[0,8,4,-20,-34,-12,30,41,23,5]⟩,⟨5,cg123,[0,20,62,148,221,156,-278,-1112,-2021,-2458,-2173,-1419,-677,-226,-48,-5]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair16_96_ok : pair16_96.all (check m1 m6) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair16 : Batch := ⟨m1,m6,pair16_0 ++ pair16_24 ++ pair16_48 ++ pair16_72 ++ pair16_96⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair16_ok : pair16.ok := join (join (join (join (pair16_0_ok) pair16_24_ok) pair16_48_ok) pair16_72_ok) pair16_96_ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair27_0 : List Entry := [
([0,4,1,2,5,3,6],⟨[-2,-2,-1],[2,3,2],[1],cg18,1,3424,0,0,[⟨4,cg156,[-59448,-195324,-355790,-387296,-252637,-92958,-14294]⟩,⟨5,cg0,[-428,1712,115686,393751,644487,632795,389676,139437,21441]⟩]⟩),
([0,4,1,2,5,6,3],⟨[-2,-2,-1],[2,3,2],[1],cg18,1,568,0,0,[⟨4,cg156,[-5418,-12536,-20412,-20143,-11256,-2964]⟩,⟨6,cg0,[142,-426,-21175,-71887,-120063,-120114,-75759,-27999,-4446]⟩]⟩),
([0,4,1,3,5,2,6],⟨[-2,-2,-1],[3,3,2],[1],cg0,1,34,0,0,[⟨4,cg156,[444,366,383,843,754,313]⟩,⟨6,cg30,[205,1088,-511,-7883,-16394,-18065,-12004,-4766,-939]⟩]⟩),
([0,4,1,3,5,6,2],⟨[-2,-2,-1],[3,3,2],[1],cg0,1,17,0,0,[⟨4,cg156,[-139,-503,-984,-952,-499,-114]⟩,⟨6,cg18,[78,209,-262,-1864,-3594,-3821,-2458,-948,-171]⟩]⟩),
([0,4,1,6,5,2,3],⟨[-2,-2,-1],[2,1,1],[1],cg30,-1,568,0,0,[⟨4,cg156,[562,2240,3040,2185,841,168]⟩,⟨6,cg0,[142,-426,2745,11279,18755,18756,12286,5212,1345,168]⟩]⟩),
([0,4,1,6,5,3,2],⟨[-2,-2,-1],[2,1,1],[1],cg30,-1,68,0,1,[⟨5,cg0,[0,-34,203,814,1368,1352,782,262,41]⟩,⟨6,cg18,[0,372,1780,4421,7088,7896,6299,3563,1388,344,41]⟩]⟩),
([0,4,2,1,5,3,6],⟨[-2,-2,-1],[4,3,1],[1],cg19,1,8,0,0,[⟨4,cg248,[-14,-28,-20,-6]⟩,⟨6,cg2,[-18,-76,-187,-361,-470,-412,-248,-100,-25,-3]⟩]⟩),
([0,4,2,1,5,6,3],⟨[-2,-2,-1],[4,3,1],[1],cg19,1,92,0,1,[⟨5,cg2,[0,-258,-931,-1751,-2179,-1894,-1197,-527,-139,-16]⟩,⟨6,cg20,[0,152,386,385,75,-250,-265,-107,-16]⟩]⟩),
([0,4,2,3,5,1,6],⟨[-2,-2,-1],[4,5,4,1],[1],cg20,1,1832,0,0,[⟨4,cg248,[34918,86116,133692,138828,96507,41753,9701,873]⟩,⟨6,cg2,[46710,331580,1014829,1858325,2355636,2205474,1563577,837945,326963,85795,13193,873]⟩]⟩),
([0,4,2,3,5,6,1],⟨[-2,-2,-1],[4,5,4,1],[1],cg20,1,64,0,1,[⟨5,cg2,[0,144,820,2072,3353,3866,3275,2052,888,227,25]⟩,⟨6,cg19,[0,-56,-748,-3476,-9556,-17997,-24797,-25813,-20483,-12297,-5422,-1644,-302,-25]⟩]⟩),
([0,4,2,6,5,1,3],⟨[-2,-2,-1],[3,2,1],[1],cg2,1,382,0,0,[⟨4,cg248,[-1032,-2006,-2855,-2330,-1125,-299,-30]⟩,⟨6,cg20,[-65,-3308,-11297,-19466,-20687,-14614,-6931,-2142,-389,-30]⟩]⟩),
([0,4,2,6,5,3,1],⟨[-2,-2,-1],[3,2,1],[1],cg2,1,92,0,0,[⟨4,cg248,[-142,-56,-13,15,9]⟩,⟨6,cg19,[-5,-449,-1225,-1565,-1065,-329,75,119,51,9]⟩]⟩),
([0,4,3,1,5,2,6],⟨[-2,-2,-1],[3,3,1],[1],cg3,1,6,0,0,[⟨4,cg249,[-36,-146,-207,-131,-38]⟩,⟨6,cg26,[-15,-73,-341,-858,-1344,-1408,-989,-461,-132,-19]⟩]⟩),
([0,4,3,1,5,6,2],⟨[-2,-2,-1],[3,3,1],[1],cg3,1,6,0,0,[⟨4,cg249,[-26,0,112,197,159,67,13]⟩,⟨6,cg24,[10,55,272,679,1041,1063,729,332,93,13]⟩]⟩),
([0,4,3,2,5,1,6],⟨[2,2,1],[-2,-1,1,1],[1],cg24,1,4,0,1,[⟨5,cg3,[0,2,17,48,102,183,253,255,176,77,19,2]⟩,⟨6,cg26,[0,-36,-148,-303,-403,-408,-409,-470,-512,-431,-253,-96,-21,-2]⟩]⟩),
([0,4,3,2,5,6,1],⟨[2,2,1],[-2,-1,1,1],[1],cg24,1,248,0,0,[⟨4,cg249,[-2478,-2248,-1210,-2861,-2182,346,1379,520]⟩,⟨6,cg3,[62,-186,-9633,-19245,-19020,-10532,-8496,-11738,-8195,1614,5523,2939,520]⟩]⟩),
([0,4,3,6,5,1,2],⟨[-2,-4,-3,-1],[2,5,3,1],[1],cg26,1,4,0,1,[⟨5,cg3,[0,-2,-67,-333,-824,-1287,-1377,-1035,-544,-192,-41,-4]⟩,⟨6,cg24,[0,-148,-856,-2473,-4641,-6194,-6119,-4535,-2507,-1010,-282,-49,-4]⟩]⟩),
([0,4,3,6,5,2,1],⟨[-2,-4,-3,-1],[2,5,3,1],[1],cg26,1,248,0,0,[⟨4,cg249,[6354,11548,10580,4617,635,-375,-148]⟩,⟨6,cg3,[62,-310,26253,120921,273192,392372,386414,266360,124433,33884,1072,-3016,-1115,-148]⟩]⟩),
([0,4,6,1,5,2,3],⟨[-2,-2,-1],[4,5,2],[1],cg31,1,5216,0,0,[⟨4,cg126,[-49872,-245804,-450442,-440108,-245651,-74254,-8985]⟩,⟨5,cg1,[100396,487696,1363424,2232563,2277786,1464093,578112,127957,11980]⟩]⟩),
([0,4,6,1,5,3,2],⟨[-2,-2,-1],[4,5,2],[1],cg31,1,8,0,0,[⟨4,cg126,[14,0,-30,-42,-24,-6]⟩,⟨6,cg1,[-18,-40,-41,113,321,375,237,81,12]⟩]⟩),
([0,4,6,2,5,1,3],⟨[-2,-2,-1],[3,4,2],[1],cg1,1,2,0,0,[⟨4,cg126,[184,840,1539,1503,848,260,34]⟩,⟨5,cg31,[13,-283,-1440,-2822,-3061,-1934,-678,-102]⟩]⟩),
([0,4,6,2,5,3,1],⟨[-2,-2,-1],[3,4,2],[1],cg1,1,23,0,0,[⟨4,cg126,[933,3724,5982,4952,2200,416]⟩,⟨6,cg31,[-91,2026,9724,18655,19866,12326,4236,624]⟩]⟩),
([0,4,6,3,5,1,2],⟨[-2,-4,-3,-1],[4,7,6,2],[1],cg27,1,1832,0,0,[⟨4,cg126,[9254,28236,52080,68904,62019,35871,11922,1722]⟩,⟨6,cg1,[-12186,-54812,-94711,-77539,46893,253905,410403,400347,255654,104508,24771,2583]⟩]⟩),
([0,4,6,3,5,2,1],⟨[-2,-4,-3,-1],[4,7,6,2],[1],cg27,1,32,0,0,[⟨4,cg126,[-768,-2220,-1186,3600,8037,7846,4353,1349,182]⟩,⟨5,cg1,[1540,9036,21092,19655,-11674,-57635,-81896,-69225,-38272,-13688,-2888,-273]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair27_0_ok : pair27_0.all (check m2 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair27_24 : List Entry := [
([0,5,1,2,4,3,6],⟨[-2,-4,-3,-1],[2,5,3,1],[1],cg28,1,4,0,1,[⟨5,cg3,[0,-2,-67,-333,-824,-1287,-1377,-1035,-544,-192,-41,-4]⟩,⟨6,cg25,[0,-148,-856,-2473,-4641,-6194,-6119,-4535,-2507,-1010,-282,-49,-4]⟩]⟩),
([0,5,1,2,4,6,3],⟨[-2,-4,-3,-1],[2,5,3,1],[1],cg28,1,248,0,0,[⟨4,cg250,[6354,11548,10580,4617,635,-375,-148]⟩,⟨6,cg3,[62,-310,26253,120921,273192,392372,386414,266360,124433,33884,1072,-3016,-1115,-148]⟩]⟩),
([0,5,1,3,4,2,6],⟨[-2,-2,-1],[3,3,1],[1],cg3,1,6,0,0,[⟨4,cg250,[-26,0,112,197,159,67,13]⟩,⟨6,cg25,[10,55,272,679,1041,1063,729,332,93,13]⟩]⟩),
([0,5,1,3,4,6,2],⟨[-2,-2,-1],[3,3,1],[1],cg3,1,6,0,0,[⟨4,cg250,[-36,-146,-207,-131,-38]⟩,⟨6,cg28,[-15,-73,-341,-858,-1344,-1408,-989,-461,-132,-19]⟩]⟩),
([0,5,1,6,4,2,3],⟨[2,2,1],[-2,-1,1,1],[1],cg25,1,248,0,0,[⟨4,cg250,[-2478,-2248,-1210,-2861,-2182,346,1379,520]⟩,⟨6,cg3,[62,-186,-9633,-19245,-19020,-10532,-8496,-11738,-8195,1614,5523,2939,520]⟩]⟩),
([0,5,1,6,4,3,2],⟨[2,2,1],[-2,-1,1,1],[1],cg25,1,4,0,1,[⟨5,cg3,[0,2,17,48,102,183,253,255,176,77,19,2]⟩,⟨6,cg28,[0,-36,-148,-303,-403,-408,-409,-470,-512,-431,-253,-96,-21,-2]⟩]⟩),
([0,5,2,1,4,3,6],⟨[-2,-4,-3,-1],[4,7,6,2],[1],cg29,1,1832,0,0,[⟨4,cg127,[9254,28236,52080,68904,62019,35871,11922,1722]⟩,⟨6,cg1,[-12186,-54812,-94711,-77539,46893,253905,410403,400347,255654,104508,24771,2583]⟩]⟩),
([0,5,2,1,4,6,3],⟨[-2,-4,-3,-1],[4,7,6,2],[1],cg29,1,32,0,0,[⟨4,cg127,[-768,-2220,-1186,3600,8037,7846,4353,1349,182]⟩,⟨5,cg1,[1540,9036,21092,19655,-11674,-57635,-81896,-69225,-38272,-13688,-2888,-273]⟩]⟩),
([0,5,2,3,4,1,6],⟨[-2,-2,-1],[4,5,2],[1],cg32,1,8,0,0,[⟨4,cg127,[14,0,-30,-42,-24,-6]⟩,⟨6,cg1,[-18,-40,-41,113,321,375,237,81,12]⟩]⟩),
([0,5,2,3,4,6,1],⟨[-2,-2,-1],[4,5,2],[1],cg32,1,5216,0,0,[⟨4,cg127,[-49872,-245804,-450442,-440108,-245651,-74254,-8985]⟩,⟨5,cg1,[100396,487696,1363424,2232563,2277786,1464093,578112,127957,11980]⟩]⟩),
([0,5,2,6,4,1,3],⟨[-2,-2,-1],[3,4,2],[1],cg1,1,23,0,0,[⟨4,cg127,[933,3724,5982,4952,2200,416]⟩,⟨6,cg32,[-91,2026,9724,18655,19866,12326,4236,624]⟩]⟩),
([0,5,2,6,4,3,1],⟨[-2,-2,-1],[3,4,2],[1],cg1,1,2,0,0,[⟨4,cg127,[184,840,1539,1503,848,260,34]⟩,⟨5,cg32,[13,-283,-1440,-2822,-3061,-1934,-678,-102]⟩]⟩),
([0,5,3,1,4,2,6],⟨[-2,-2,-1],[3,3,2],[1],cg0,1,17,0,0,[⟨4,cg157,[-139,-503,-984,-952,-499,-114]⟩,⟨6,cg21,[78,209,-262,-1864,-3594,-3821,-2458,-948,-171]⟩]⟩),
([0,5,3,1,4,6,2],⟨[-2,-2,-1],[3,3,2],[1],cg0,1,34,0,0,[⟨4,cg157,[444,366,383,843,754,313]⟩,⟨6,cg33,[205,1088,-511,-7883,-16394,-18065,-12004,-4766,-939]⟩]⟩),
([0,5,3,2,4,1,6],⟨[-2,-2,-1],[2,1,1],[1],cg33,-1,68,0,1,[⟨5,cg0,[0,-34,203,814,1368,1352,782,262,41]⟩,⟨6,cg21,[0,372,1780,4421,7088,7896,6299,3563,1388,344,41]⟩]⟩),
([0,5,3,2,4,6,1],⟨[-2,-2,-1],[2,1,1],[1],cg33,-1,568,0,0,[⟨4,cg157,[562,2240,3040,2185,841,168]⟩,⟨6,cg0,[142,-426,2745,11279,18755,18756,12286,5212,1345,168]⟩]⟩),
([0,5,3,6,4,1,2],⟨[-2,-2,-1],[2,3,2],[1],cg21,1,3424,0,0,[⟨4,cg157,[-59448,-195324,-355790,-387296,-252637,-92958,-14294]⟩,⟨5,cg0,[-428,1712,115686,393751,644487,632795,389676,139437,21441]⟩]⟩),
([0,5,3,6,4,2,1],⟨[-2,-2,-1],[2,3,2],[1],cg21,1,568,0,0,[⟨4,cg157,[-5418,-12536,-20412,-20143,-11256,-2964]⟩,⟨6,cg0,[142,-426,-21175,-71887,-120063,-120114,-75759,-27999,-4446]⟩]⟩),
([0,5,6,1,4,2,3],⟨[-2,-2,-1],[4,5,4,1],[1],cg22,1,64,0,1,[⟨5,cg2,[0,144,820,2072,3353,3866,3275,2052,888,227,25]⟩,⟨6,cg23,[0,-56,-748,-3476,-9556,-17997,-24797,-25813,-20483,-12297,-5422,-1644,-302,-25]⟩]⟩),
([0,5,6,1,4,3,2],⟨[-2,-2,-1],[4,5,4,1],[1],cg22,1,1832,0,0,[⟨4,cg251,[34918,86116,133692,138828,96507,41753,9701,873]⟩,⟨6,cg2,[46710,331580,1014829,1858325,2355636,2205474,1563577,837945,326963,85795,13193,873]⟩]⟩),
([0,5,6,2,4,1,3],⟨[-2,-2,-1],[3,2,1],[1],cg2,1,92,0,0,[⟨4,cg251,[-142,-56,-13,15,9]⟩,⟨6,cg23,[-5,-449,-1225,-1565,-1065,-329,75,119,51,9]⟩]⟩),
([0,5,6,2,4,3,1],⟨[-2,-2,-1],[3,2,1],[1],cg2,1,382,0,0,[⟨4,cg251,[-1032,-2006,-2855,-2330,-1125,-299,-30]⟩,⟨6,cg22,[-65,-3308,-11297,-19466,-20687,-14614,-6931,-2142,-389,-30]⟩]⟩),
([0,5,6,3,4,1,2],⟨[-2,-2,-1],[4,3,1],[1],cg23,1,8,0,0,[⟨4,cg251,[-14,-28,-20,-6]⟩,⟨6,cg2,[-18,-76,-187,-361,-470,-412,-248,-100,-25,-3]⟩]⟩),
([0,5,6,3,4,2,1],⟨[-2,-2,-1],[4,3,1],[1],cg23,1,92,0,1,[⟨5,cg2,[0,-258,-931,-1751,-2179,-1894,-1197,-527,-139,-16]⟩,⟨6,cg22,[0,152,386,385,75,-250,-265,-107,-16]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair27_24_ok : pair27_24.all (check m2 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair27_48 : List Entry := [
([4,0,1,2,5,3,6],⟨[-2,-2,-1],[4,3,1],[1],cg19,1,2048,0,0,[⟨4,cg158,[9676,20614,23062,14601,5617,1051]⟩,⟨6,cg31,[128,19000,61084,98969,101409,67013,28988,7719,1051]⟩]⟩),
([4,0,1,2,5,6,3],⟨[-2,-2,-1],[4,3,1],[1],cg19,1,456,0,0,[⟨4,cg158,[1246,2076,1866,771,178]⟩,⟨6,cg3,[38,3234,10355,16691,17073,11292,4891,1305,178]⟩]⟩),
([4,0,1,3,5,2,6],⟨[-2,-2,-1],[3,3,1],[1],cg3,1,11,0,0,[⟨4,cg158,[227,511,596,384,134,13,-3]⟩,⟨5,cg19,[-244,-927,-1686,-1826,-1281,-572,-138,-10,3]⟩]⟩),
([4,0,1,3,5,6,2],⟨[-2,-2,-1],[3,3,1],[1],cg3,1,55,0,0,[⟨4,cg158,[1323,2003,1400,426,43]⟩,⟨6,cg19,[1990,7753,14742,17300,13608,7273,2510,512,43]⟩]⟩),
([4,0,1,6,5,2,3],⟨[-2,-2,-1],[4,5,2],[1],cg31,1,6,0,1,[⟨5,cg19,[0,106,521,1124,1423,1133,544,139,14]⟩,⟨6,cg3,[0,2,-283,-1376,-3049,-4090,-3583,-2051,-739,-153,-14]⟩]⟩),
([4,0,1,6,5,3,2],⟨[-2,-2,-1],[4,5,2],[1],cg31,1,2048,0,0,[⟨4,cg158,[-45508,-134290,-160914,-102223,-33015,-4099]⟩,⟨6,cg19,[128,90600,451340,1006023,1342147,1155473,645178,225862,45312,4099]⟩]⟩),
([4,0,2,1,5,3,6],⟨[-2,-2,-1],[2,3,2],[1],cg18,1,2,0,2,[⟨6,cg1,[0,0,8,24,38,36,21,7,1]⟩]⟩),
([4,0,2,1,5,6,3],⟨[-2,-2,-1],[2,3,2],[1],cg18,1,12,0,2,[⟨5,cg1,[0,0,-24,-120,-322,-568,-719,-673,-469,-239,-85,-19,-2]⟩,⟨6,cg24,[0,0,-144,-728,-1916,-3286,-3992,-3545,-2308,-1079,-344,-67,-6]⟩]⟩),
([4,0,2,3,5,1,6],⟨[2,2,1],[-2,-1,1,1],[1],cg24,1,6,0,1,[⟨5,cg18,[0,-28,-60,-89,-93,-76,-49,-17,-2]⟩,⟨6,cg1,[0,6,53,123,183,211,232,228,172,83,21,2]⟩]⟩),
([4,0,2,3,5,6,1],⟨[2,2,1],[-2,-1,1,1],[1],cg24,1,76,0,1,[⟨5,cg1,[0,38,93,177,190,128,36,-15,-8]⟩,⟨6,cg18,[0,-300,-652,-817,-627,-482,-503,-430,-200,-6,31,8]⟩]⟩),
([4,0,2,6,5,1,3],⟨[-2,-2,-1],[3,4,2],[1],cg1,1,1,0,1,[⟨5,cg18,[0,0,-2,-1,2,5,4,1]⟩,⟨6,cg24,[0,-2,-3,-5,-6,-6,-4,-1]⟩]⟩),
([4,0,2,6,5,3,1],⟨[-2,-2,-1],[3,4,2],[1],cg1,1,2,0,1,[⟨5,cg24,[0,20,44,55,37,13,2]⟩,⟨6,cg18,[0,24,110,227,289,240,132,47,10,1]⟩]⟩),
([4,0,3,1,5,2,6],⟨[-2,-2,-1],[3,3,2],[1],cg0,1,3,0,1,[⟨5,cg20,[0,-8,-20,-16,-4]⟩,⟨6,cg27,[0,-10,-39,-53,-34,-12,-2]⟩]⟩),
([4,0,3,1,5,6,2],⟨[-2,-2,-1],[3,3,2],[1],cg0,1,3,0,1,[⟨5,cg27,[0,22,53,45,16,2]⟩,⟨6,cg20,[0,32,106,147,107,40,6]⟩]⟩),
([4,0,3,2,5,1,6],⟨[-2,-2,-1],[4,5,4,1],[1],cg20,1,44,0,1,[⟨5,cg0,[0,-234,-753,-1088,-943,-509,-155,-20]⟩,⟨6,cg27,[0,128,690,1889,3004,2994,1961,819,195,20]⟩]⟩),
([4,0,3,2,5,6,1],⟨[-2,-2,-1],[4,5,4,1],[1],cg20,1,6,0,1,[⟨5,cg27,[0,-2,-17,-32,-24,-8,-1]⟩,⟨6,cg0,[0,2,5,54,184,301,289,171,61,12,1]⟩]⟩),
([4,0,3,6,5,1,2],⟨[-2,-4,-3,-1],[4,7,6,2],[1],cg27,1,44,0,1,[⟨5,cg0,[0,-442,-1723,-2709,-2215,-1004,-241,-24]⟩,⟨6,cg20,[0,232,682,919,888,747,473,169,24]⟩]⟩),
([4,0,3,6,5,2,1],⟨[-2,-4,-3,-1],[4,7,6,2],[1],cg27,1,6,0,1,[⟨5,cg20,[0,-50,-121,-118,-67,-24,-4]⟩,⟨6,cg0,[0,2,-135,-462,-727,-729,-508,-250,-86,-19,-2]⟩]⟩),
([4,0,6,1,5,2,3],⟨[-2,-2,-1],[2,1,1],[1],cg30,-1,512,0,0,[⟨4,cg159,[-32,-3034,-5494,-3977,-1270]⟩,⟨6,cg26,[-12648,-39924,-64426,-63989,-40924,-17569,-4846,-635]⟩]⟩),
([4,0,6,1,5,3,2],⟨[-2,-2,-1],[2,1,1],[1],cg30,-1,2,0,1,[⟨6,cg2,[0,2,3,1]⟩]⟩),
([4,0,6,2,5,1,3],⟨[-2,-2,-1],[3,2,1],[1],cg2,1,5,0,0,[⟨4,cg159,[3,18,20,11,3]⟩,⟨6,cg26,[25,128,249,273,190,85,23,3]⟩]⟩),
([4,0,6,2,5,3,1],⟨[-2,-2,-1],[3,2,1],[1],cg2,1,115,0,0,[⟨4,cg159,[-91,164,204,122,26]⟩,⟨6,cg30,[625,2216,3568,3451,2190,900,226,26]⟩]⟩),
([4,0,6,3,5,1,2],⟨[-2,-4,-3,-1],[2,5,3,1],[1],cg26,1,168,0,0,[⟨4,cg159,[-2542,-9224,-11762,-8252,-3017,-551]⟩,⟨6,cg2,[-10126,-77736,-260367,-527599,-731989,-736445,-549803,-305147,-123872,-35170,-6323,-551]⟩]⟩),
([4,0,6,3,5,2,1],⟨[-2,-4,-3,-1],[2,5,3,1],[1],cg26,1,512,0,0,[⟨4,cg159,[-32,2510,5068,4657,2109,448,13]⟩,⟨6,cg30,[9016,65196,186254,317379,368940,307623,186922,82245,25304,5018,526,13]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair27_48_ok : pair27_48.all (check m2 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair27_72 : List Entry := [
([4,5,1,2,0,3,6],⟨[0,-2,-2,-1],[-1,2,2,1],[1],cg4,-1,2,0,1,[⟨5,cg5,[-2,-15,-43,-72,-79,-58,-28,-8,-1]⟩,⟨6,cg6,[4,4,-21,-83,-156,-188,-158,-93,-37,-9,-1]⟩]⟩),
([4,5,1,2,0,6,3],⟨[0,-2,-2,-1],[-1,2,2,1],[1],cg4,-1,2,0,1,[⟨5,cg6,[-4,-10,-6,13,33,35,21,7,1]⟩,⟨6,cg5,[0,-10,-39,-61,-18,110,250,300,237,128,46,10,1]⟩]⟩),
([4,5,1,3,0,2,6],⟨[0,0,-2,-2,-1],[-1,-2,1,2,1],[1],cg5,-1,22,0,1,[⟨5,cg4,[2338,10983,24249,36753,49403,65521,77459,70906,46057,19878,5136,601]⟩,⟨6,cg6,[-2294,-15725,-48421,-91866,-115378,-93054,-34897,20149,41930,33446,15944,4535,601]⟩]⟩),
([4,5,1,3,0,6,2],⟨[0,0,-2,-2,-1],[-1,-2,1,2,1],[1],cg5,-1,22,0,1,[⟨5,cg6,[1242,5179,9681,10277,5852,660,-1349,-861,-171]⟩,⟨6,cg4,[-1286,-7597,-21413,-37170,-43895,-41109,-45882,-72968,-110590,-128266,-109868,-69093,-31317,-9764,-1887,-171]⟩]⟩),
([4,5,1,6,0,2,3],⟨[0,-2,-2,-1],[1,5,5,2],[1],cg6,1,2,0,1,[⟨5,cg4,[-4,-6,8,83,271,500,592,460,224,61,7]⟩,⟨6,cg5,[-32,-194,-701,-1812,-3489,-5100,-5686,-4816,-3051,-1397,-435,-82,-7]⟩]⟩),
([4,5,1,6,0,3,2],⟨[0,-2,-2,-1],[1,5,5,2],[1],cg6,1,2,0,1,[⟨5,cg5,[-6,-27,-36,6,81,122,95,42,10,1]⟩,⟨6,cg4,[-4,12,97,223,215,-97,-606,-959,-920,-596,-263,-76,-13,-1]⟩]⟩),
([4,5,2,1,0,3,6],⟨[0,-2,-2,-1],[1,4,4,2],[1],cg7,1,1,0,2,[⟨5,cg8,[0,8,112,566,1662,3303,4762,5139,4194,2569,1150,356,68,6]⟩,⟨6,cg9,[0,0,-56,-296,-770,-1228,-1229,-619,212,706,683,394,144,31,3]⟩]⟩),
([4,5,2,1,0,6,3],⟨[0,-2,-2,-1],[1,4,4,2],[1],cg7,1,1,0,2,[⟨5,cg9,[0,-96,-672,-2224,-4736,-7146,-8010,-6779,-4326,-2037,-674,-141,-14]⟩,⟨6,cg8,[0,200,1440,5134,11890,19769,24726,23764,17630,9999,4220,1256,236,21]⟩]⟩),
([4,5,2,3,0,1,6],⟨[0,-2,-2,-1],[1,5,5,2],[1],cg8,1,29,0,1,[⟨5,cg7,[-650,-2297,-4116,-4637,-3498,-1833,-686,-178,-24]⟩,⟨6,cg9,[354,1491,3557,5328,5607,4162,2232,852,231,36]⟩]⟩),
([4,5,2,3,0,6,1],⟨[0,-2,-2,-1],[1,5,5,2],[1],cg8,1,1,0,1,[⟨5,cg9,[-2,-81,-226,-337,-300,-161,-48,-6]⟩,⟨6,cg7,[6,157,769,1946,3122,3425,2626,1389,483,99,9]⟩]⟩),
([4,5,2,6,0,1,3],⟨[0,-4,-6,-4,-1],[1,8,12,8,2],[1],cg9,1,11,0,1,[⟨5,cg7,[206,1183,3046,4823,5107,3701,1798,541,84,4]⟩,⟨6,cg8,[-184,-656,-1172,-1129,-398,452,764,542,210,39,2]⟩]⟩),
([4,5,2,6,0,3,1],⟨[0,-4,-6,-4,-1],[1,8,12,8,2],[1],cg9,1,59,0,1,[⟨5,cg8,[626,2267,4421,5156,3631,1129,-414,-558,-210,-28]⟩,⟨6,cg7,[-508,-1356,-379,4806,11788,14480,10293,3443,-715,-1338,-636,-147,-14]⟩]⟩),
([4,5,3,1,0,2,6],⟨[0,0,-2,-2,-1],[1,2,5,4,2],[1],cg10,1,23,0,1,[⟨5,cg11,[-170,-435,-893,-1269,-1031,-472,-72,10]⟩,⟨6,cg12,[-124,-844,-2319,-4222,-6055,-6825,-5782,-3482,-1386,-319,-21,5]⟩]⟩),
([4,5,3,1,0,6,2],⟨[0,0,-2,-2,-1],[1,2,5,4,2],[1],cg10,1,23,0,1,[⟨5,cg12,[-798,-2935,-4616,-4514,-3344,-1984,-839,-164]⟩,⟨6,cg11,[-844,-4462,-12834,-26065,-38229,-39692,-28459,-13484,-3829,-492]⟩]⟩),
([4,5,3,2,0,1,6],⟨[0,-2,-2,-1],[-1,1,1,1],[1],cg11,-1,1,0,1,[⟨5,cg10,[-24,-78,-101,-68,-25,-4]⟩,⟨6,cg12,[2,-27,-150,-350,-493,-462,-295,-126,-33,-4]⟩]⟩),
([4,5,3,2,0,6,1],⟨[0,-2,-2,-1],[-1,1,1,1],[1],cg11,-1,11,0,1,[⟨5,cg12,[-22,-49,-87,-116,-85,-36,-7]⟩,⟨6,cg10,[-20,-76,-147,-245,-326,-286,-157,-50,-7]⟩]⟩),
([4,5,3,6,0,1,2],⟨[0,-2,-2,-1],[1,4,4,2],[1],cg12,1,1,0,1,[⟨5,cg10,[0,0,2,5,4,1]⟩,⟨6,cg11,[-2,-1,4,4,-1,-5,-4,-1]⟩]⟩),
([4,5,3,6,0,2,1],⟨[0,-2,-2,-1],[1,4,4,2],[1],cg12,1,11,0,1,[⟨5,cg11,[-22,-169,-423,-588,-488,-212,-36]⟩,⟨6,cg10,[-82,-345,-942,-1657,-1831,-1318,-607,-160,-18]⟩]⟩),
([4,5,6,1,0,2,3],⟨[0,-2,-2,-1],[-1,1,1,1],[1],cg13,-1,8,0,1,[⟨5,cg14,[-10,-27,-39,-50,-56,-51,-30,-7]⟩,⟨6,cg15,[-36,-164,-389,-622,-744,-714,-563,-357,-169,-51,-7]⟩]⟩),
([4,5,6,1,0,3,2],⟨[0,-2,-2,-1],[-1,1,1,1],[1],cg13,-1,2,0,1,[⟨5,cg15,[-24,-86,-187,-293,-329,-264,-139,-41,-5]⟩,⟨6,cg14,[-14,-63,-116,-100,-10,69,72,31,5]⟩]⟩),
([4,5,6,2,0,1,3],⟨[0,-4,-6,-4,-1],[-1,4,6,4,1],[1],cg14,-1,88,0,1,[⟨5,cg13,[314,1315,2789,3785,3488,2220,935,231,25]⟩,⟨6,cg15,[138,1979,10253,31757,68438,109870,136146,132446,101642,61170,28357,9786,2365,356,25]⟩]⟩),
([4,5,6,2,0,3,1],⟨[0,-4,-6,-4,-1],[-1,4,6,4,1],[1],cg14,-1,118,0,1,[⟨5,cg15,[334,1361,2859,3847,3466,2068,695,24,-79,-28,-3]⟩,⟨6,cg13,[98,1555,6255,13499,18702,17532,11062,4302,640,-266,-169,-37,-3]⟩]⟩),
([4,5,6,3,0,1,2],⟨[0,-2,-2,-1],[-1,2,2,1],[1],cg15,-1,58,0,1,[⟨5,cg13,[-8,-10,-13,-21,-26,-23,-7]⟩,⟨6,cg14,[-62,-181,-317,-429,-498,-548,-530,-435,-286,-137,-44,-7]⟩]⟩),
([4,5,6,3,0,2,1],⟨[0,-2,-2,-1],[-1,2,2,1],[1],cg15,-1,2,0,1,[⟨5,cg14,[2,7,9,1,-13,-20,-15,-6,-1]⟩,⟨6,cg13,[0,6,17,17,-3,-28,-34,-21,-7,-1]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair27_72_ok : pair27_72.all (check m2 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair27_96 : List Entry := [
([5,0,1,2,4,3,6],⟨[-2,-4,-3,-1],[4,7,6,2],[1],cg29,1,44,0,1,[⟨5,cg0,[0,-442,-1723,-2709,-2215,-1004,-241,-24]⟩,⟨6,cg22,[0,232,682,919,888,747,473,169,24]⟩]⟩),
([5,0,1,2,4,6,3],⟨[-2,-4,-3,-1],[4,7,6,2],[1],cg29,1,6,0,1,[⟨5,cg22,[0,-50,-121,-118,-67,-24,-4]⟩,⟨6,cg0,[0,2,-135,-462,-727,-729,-508,-250,-86,-19,-2]⟩]⟩),
([5,0,1,3,4,2,6],⟨[-2,-2,-1],[3,3,2],[1],cg0,1,3,0,1,[⟨5,cg29,[0,22,53,45,16,2]⟩,⟨6,cg22,[0,32,106,147,107,40,6]⟩]⟩),
([5,0,1,3,4,6,2],⟨[-2,-2,-1],[3,3,2],[1],cg0,1,3,0,1,[⟨5,cg22,[0,-8,-20,-16,-4]⟩,⟨6,cg29,[0,-10,-39,-53,-34,-12,-2]⟩]⟩),
([5,0,1,6,4,2,3],⟨[-2,-2,-1],[4,5,4,1],[1],cg22,1,6,0,1,[⟨5,cg29,[0,-2,-17,-32,-24,-8,-1]⟩,⟨6,cg0,[0,2,5,54,184,301,289,171,61,12,1]⟩]⟩),
([5,0,1,6,4,3,2],⟨[-2,-2,-1],[4,5,4,1],[1],cg22,1,44,0,1,[⟨5,cg0,[0,-234,-753,-1088,-943,-509,-155,-20]⟩,⟨6,cg29,[0,128,690,1889,3004,2994,1961,819,195,20]⟩]⟩),
([5,0,2,1,4,3,6],⟨[-2,-4,-3,-1],[2,5,3,1],[1],cg28,1,168,0,0,[⟨4,cg160,[-2542,-9224,-11762,-8252,-3017,-551]⟩,⟨6,cg2,[-10126,-77736,-260367,-527599,-731989,-736445,-549803,-305147,-123872,-35170,-6323,-551]⟩]⟩),
([5,0,2,1,4,6,3],⟨[-2,-4,-3,-1],[2,5,3,1],[1],cg28,1,512,0,0,[⟨4,cg160,[-32,2510,5068,4657,2109,448,13]⟩,⟨6,cg33,[9016,65196,186254,317379,368940,307623,186922,82245,25304,5018,526,13]⟩]⟩),
([5,0,2,3,4,1,6],⟨[-2,-2,-1],[2,1,1],[1],cg33,-1,2,0,1,[⟨6,cg2,[0,2,3,1]⟩]⟩),
([5,0,2,3,4,6,1],⟨[-2,-2,-1],[2,1,1],[1],cg33,-1,512,0,0,[⟨4,cg160,[-32,-3034,-5494,-3977,-1270]⟩,⟨6,cg28,[-12648,-39924,-64426,-63989,-40924,-17569,-4846,-635]⟩]⟩),
([5,0,2,6,4,1,3],⟨[-2,-2,-1],[3,2,1],[1],cg2,1,115,0,0,[⟨4,cg160,[-91,164,204,122,26]⟩,⟨6,cg33,[625,2216,3568,3451,2190,900,226,26]⟩]⟩),
([5,0,2,6,4,3,1],⟨[-2,-2,-1],[3,2,1],[1],cg2,1,5,0,0,[⟨4,cg160,[3,18,20,11,3]⟩,⟨6,cg28,[25,128,249,273,190,85,23,3]⟩]⟩),
([5,0,3,1,4,2,6],⟨[-2,-2,-1],[3,3,1],[1],cg3,1,55,0,0,[⟨4,cg161,[1323,2003,1400,426,43]⟩,⟨6,cg23,[1990,7753,14742,17300,13608,7273,2510,512,43]⟩]⟩),
([5,0,3,1,4,6,2],⟨[-2,-2,-1],[3,3,1],[1],cg3,1,11,0,0,[⟨4,cg161,[227,511,596,384,134,13,-3]⟩,⟨5,cg23,[-244,-927,-1686,-1826,-1281,-572,-138,-10,3]⟩]⟩),
([5,0,3,2,4,1,6],⟨[-2,-2,-1],[4,5,2],[1],cg32,1,2048,0,0,[⟨4,cg161,[-45508,-134290,-160914,-102223,-33015,-4099]⟩,⟨6,cg23,[128,90600,451340,1006023,1342147,1155473,645178,225862,45312,4099]⟩]⟩),
([5,0,3,2,4,6,1],⟨[-2,-2,-1],[4,5,2],[1],cg32,1,6,0,1,[⟨5,cg23,[0,106,521,1124,1423,1133,544,139,14]⟩,⟨6,cg3,[0,2,-283,-1376,-3049,-4090,-3583,-2051,-739,-153,-14]⟩]⟩),
([5,0,3,6,4,1,2],⟨[-2,-2,-1],[4,3,1],[1],cg23,1,2048,0,0,[⟨4,cg161,[9676,20614,23062,14601,5617,1051]⟩,⟨6,cg32,[128,19000,61084,98969,101409,67013,28988,7719,1051]⟩]⟩),
([5,0,3,6,4,2,1],⟨[-2,-2,-1],[4,3,1],[1],cg23,1,456,0,0,[⟨4,cg161,[1246,2076,1866,771,178]⟩,⟨6,cg3,[38,3234,10355,16691,17073,11292,4891,1305,178]⟩]⟩),
([5,0,6,1,4,2,3],⟨[2,2,1],[-2,-1,1,1],[1],cg25,1,76,0,1,[⟨5,cg1,[0,38,93,177,190,128,36,-15,-8]⟩,⟨6,cg21,[0,-300,-652,-817,-627,-482,-503,-430,-200,-6,31,8]⟩]⟩),
([5,0,6,1,4,3,2],⟨[2,2,1],[-2,-1,1,1],[1],cg25,1,6,0,1,[⟨5,cg21,[0,-28,-60,-89,-93,-76,-49,-17,-2]⟩,⟨6,cg1,[0,6,53,123,183,211,232,228,172,83,21,2]⟩]⟩),
([5,0,6,2,4,1,3],⟨[-2,-2,-1],[3,4,2],[1],cg1,1,2,0,1,[⟨5,cg25,[0,20,44,55,37,13,2]⟩,⟨6,cg21,[0,24,110,227,289,240,132,47,10,1]⟩]⟩),
([5,0,6,2,4,3,1],⟨[-2,-2,-1],[3,4,2],[1],cg1,1,1,0,1,[⟨5,cg21,[0,0,-2,-1,2,5,4,1]⟩,⟨6,cg25,[0,-2,-3,-5,-6,-6,-4,-1]⟩]⟩),
([5,0,6,3,4,1,2],⟨[-2,-2,-1],[2,3,2],[1],cg21,1,2,0,2,[⟨6,cg1,[0,0,8,24,38,36,21,7,1]⟩]⟩),
([5,0,6,3,4,2,1],⟨[-2,-2,-1],[2,3,2],[1],cg21,1,12,0,2,[⟨5,cg1,[0,0,-24,-120,-322,-568,-719,-673,-469,-239,-85,-19,-2]⟩,⟨6,cg25,[0,0,-144,-728,-1916,-3286,-3992,-3545,-2308,-1079,-344,-67,-6]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair27_96_ok : pair27_96.all (check m2 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair27_120 : List Entry := [
([5,4,1,2,0,3,6],⟨[0,-2,-2,-1],[1,4,4,2],[1],cg7,1,1,0,1,[⟨5,cg10,[0,0,2,5,4,1]⟩,⟨6,cg13,[-2,-1,4,4,-1,-5,-4,-1]⟩]⟩),
([5,4,1,2,0,6,3],⟨[0,-2,-2,-1],[1,4,4,2],[1],cg7,1,11,0,1,[⟨5,cg13,[-22,-169,-423,-588,-488,-212,-36]⟩,⟨6,cg10,[-82,-345,-942,-1657,-1831,-1318,-607,-160,-18]⟩]⟩),
([5,4,1,3,0,2,6],⟨[0,0,-2,-2,-1],[1,2,5,4,2],[1],cg10,1,23,0,1,[⟨5,cg7,[-798,-2935,-4616,-4514,-3344,-1984,-839,-164]⟩,⟨6,cg13,[-844,-4462,-12834,-26065,-38229,-39692,-28459,-13484,-3829,-492]⟩]⟩),
([5,4,1,3,0,6,2],⟨[0,0,-2,-2,-1],[1,2,5,4,2],[1],cg10,1,23,0,1,[⟨5,cg13,[-170,-435,-893,-1269,-1031,-472,-72,10]⟩,⟨6,cg7,[-124,-844,-2319,-4222,-6055,-6825,-5782,-3482,-1386,-319,-21,5]⟩]⟩),
([5,4,1,6,0,2,3],⟨[0,-2,-2,-1],[-1,1,1,1],[1],cg13,-1,11,0,1,[⟨5,cg7,[-22,-49,-87,-116,-85,-36,-7]⟩,⟨6,cg10,[-20,-76,-147,-245,-326,-286,-157,-50,-7]⟩]⟩),
([5,4,1,6,0,3,2],⟨[0,-2,-2,-1],[-1,1,1,1],[1],cg13,-1,1,0,1,[⟨5,cg10,[-24,-78,-101,-68,-25,-4]⟩,⟨6,cg7,[2,-27,-150,-350,-493,-462,-295,-126,-33,-4]⟩]⟩),
([5,4,2,1,0,3,6],⟨[0,-2,-2,-1],[-1,2,2,1],[1],cg4,-1,58,0,1,[⟨5,cg11,[-8,-10,-13,-21,-26,-23,-7]⟩,⟨6,cg14,[-62,-181,-317,-429,-498,-548,-530,-435,-286,-137,-44,-7]⟩]⟩),
([5,4,2,1,0,6,3],⟨[0,-2,-2,-1],[-1,2,2,1],[1],cg4,-1,2,0,1,[⟨5,cg14,[2,7,9,1,-13,-20,-15,-6,-1]⟩,⟨6,cg11,[0,6,17,17,-3,-28,-34,-21,-7,-1]⟩]⟩),
([5,4,2,3,0,1,6],⟨[0,-2,-2,-1],[-1,1,1,1],[1],cg11,-1,2,0,1,[⟨5,cg4,[-24,-86,-187,-293,-329,-264,-139,-41,-5]⟩,⟨6,cg14,[-14,-63,-116,-100,-10,69,72,31,5]⟩]⟩),
([5,4,2,3,0,6,1],⟨[0,-2,-2,-1],[-1,1,1,1],[1],cg11,-1,8,0,1,[⟨5,cg14,[-10,-27,-39,-50,-56,-51,-30,-7]⟩,⟨6,cg4,[-36,-164,-389,-622,-744,-714,-563,-357,-169,-51,-7]⟩]⟩),
([5,4,2,6,0,1,3],⟨[0,-4,-6,-4,-1],[-1,4,6,4,1],[1],cg14,-1,118,0,1,[⟨5,cg4,[334,1361,2859,3847,3466,2068,695,24,-79,-28,-3]⟩,⟨6,cg11,[98,1555,6255,13499,18702,17532,11062,4302,640,-266,-169,-37,-3]⟩]⟩),
([5,4,2,6,0,3,1],⟨[0,-4,-6,-4,-1],[-1,4,6,4,1],[1],cg14,-1,88,0,1,[⟨5,cg11,[314,1315,2789,3785,3488,2220,935,231,25]⟩,⟨6,cg4,[138,1979,10253,31757,68438,109870,136146,132446,101642,61170,28357,9786,2365,356,25]⟩]⟩),
([5,4,3,1,0,2,6],⟨[0,0,-2,-2,-1],[-1,-2,1,2,1],[1],cg5,-1,22,0,1,[⟨5,cg8,[1242,5179,9681,10277,5852,660,-1349,-861,-171]⟩,⟨6,cg15,[-1286,-7597,-21413,-37170,-43895,-41109,-45882,-72968,-110590,-128266,-109868,-69093,-31317,-9764,-1887,-171]⟩]⟩),
([5,4,3,1,0,6,2],⟨[0,0,-2,-2,-1],[-1,-2,1,2,1],[1],cg5,-1,22,0,1,[⟨5,cg15,[2338,10983,24249,36753,49403,65521,77459,70906,46057,19878,5136,601]⟩,⟨6,cg8,[-2294,-15725,-48421,-91866,-115378,-93054,-34897,20149,41930,33446,15944,4535,601]⟩]⟩),
([5,4,3,2,0,1,6],⟨[0,-2,-2,-1],[1,5,5,2],[1],cg8,1,2,0,1,[⟨5,cg5,[-6,-27,-36,6,81,122,95,42,10,1]⟩,⟨6,cg15,[-4,12,97,223,215,-97,-606,-959,-920,-596,-263,-76,-13,-1]⟩]⟩),
([5,4,3,2,0,6,1],⟨[0,-2,-2,-1],[1,5,5,2],[1],cg8,1,2,0,1,[⟨5,cg15,[-4,-6,8,83,271,500,592,460,224,61,7]⟩,⟨6,cg5,[-32,-194,-701,-1812,-3489,-5100,-5686,-4816,-3051,-1397,-435,-82,-7]⟩]⟩),
([5,4,3,6,0,1,2],⟨[0,-2,-2,-1],[-1,2,2,1],[1],cg15,-1,2,0,1,[⟨5,cg5,[-2,-15,-43,-72,-79,-58,-28,-8,-1]⟩,⟨6,cg8,[4,4,-21,-83,-156,-188,-158,-93,-37,-9,-1]⟩]⟩),
([5,4,3,6,0,2,1],⟨[0,-2,-2,-1],[-1,2,2,1],[1],cg15,-1,2,0,1,[⟨5,cg8,[-4,-10,-6,13,33,35,21,7,1]⟩,⟨6,cg5,[0,-10,-39,-61,-18,110,250,300,237,128,46,10,1]⟩]⟩),
([5,4,6,1,0,2,3],⟨[0,-2,-2,-1],[1,5,5,2],[1],cg6,1,1,0,1,[⟨5,cg9,[-2,-81,-226,-337,-300,-161,-48,-6]⟩,⟨6,cg12,[6,157,769,1946,3122,3425,2626,1389,483,99,9]⟩]⟩),
([5,4,6,1,0,3,2],⟨[0,-2,-2,-1],[1,5,5,2],[1],cg6,1,29,0,1,[⟨5,cg12,[-650,-2297,-4116,-4637,-3498,-1833,-686,-178,-24]⟩,⟨6,cg9,[354,1491,3557,5328,5607,4162,2232,852,231,36]⟩]⟩),
([5,4,6,2,0,1,3],⟨[0,-4,-6,-4,-1],[1,8,12,8,2],[1],cg9,1,59,0,1,[⟨5,cg6,[626,2267,4421,5156,3631,1129,-414,-558,-210,-28]⟩,⟨6,cg12,[-508,-1356,-379,4806,11788,14480,10293,3443,-715,-1338,-636,-147,-14]⟩]⟩),
([5,4,6,2,0,3,1],⟨[0,-4,-6,-4,-1],[1,8,12,8,2],[1],cg9,1,11,0,1,[⟨5,cg12,[206,1183,3046,4823,5107,3701,1798,541,84,4]⟩,⟨6,cg6,[-184,-656,-1172,-1129,-398,452,764,542,210,39,2]⟩]⟩),
([5,4,6,3,0,1,2],⟨[0,-2,-2,-1],[1,4,4,2],[1],cg12,1,1,0,2,[⟨5,cg6,[0,8,112,566,1662,3303,4762,5139,4194,2569,1150,356,68,6]⟩,⟨6,cg9,[0,0,-56,-296,-770,-1228,-1229,-619,212,706,683,394,144,31,3]⟩]⟩),
([5,4,6,3,0,2,1],⟨[0,-2,-2,-1],[1,4,4,2],[1],cg12,1,1,0,2,[⟨5,cg9,[0,-96,-672,-2224,-4736,-7146,-8010,-6779,-4326,-2037,-674,-141,-14]⟩,⟨6,cg6,[0,200,1440,5134,11890,19769,24726,23764,17630,9999,4220,1256,236,21]⟩]⟩)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair27_120_ok : pair27_120.all (check m2 m7) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def pair27 : Batch := ⟨m2,m7,pair27_0 ++ pair27_24 ++ pair27_48 ++ pair27_72 ++ pair27_96 ++ pair27_120⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem pair27_ok : pair27.ok := join (join (join (join (join (pair27_0_ok) pair27_24_ok) pair27_48_ok) pair27_72_ok) pair27_96_ok) pair27_120_ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
def groups : List Batch := [pair07,pair15,pair16,pair27]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem checked : ∀ b ∈ groups, b.ok := by
  intro b hb
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact pair07_ok
  · exact pair15_ok
  · exact pair16_ok
  · exact pair27_ok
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
    if a.1.rank ∈ [0] ∧ b.1.rank ∈ [2] ∧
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
def selected (e : MatchRow) := decide (e.a.1.rank ∈ [0] ∧ e.b.1.rank ∈ [2])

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
theorem full07 : Full pair07 := by unfold Full; decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem full15 : Full pair15 := by unfold Full; decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem full16 : Full pair16 := by unfold Full; decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem full27 : Full pair27 := by unfold Full; decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem full : ∀ b ∈ groups, Correct b.A K ∧ Correct b.B K ∧ Full b := by
  intro b hb
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact ⟨good0,good7,full07⟩
  · exact ⟨good1,good5,full15⟩
  · exact ⟨good1,good6,full16⟩
  · exact ⟨good2,good7,full27⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem freeLeft (m : Model) : m.rank ∈ [0] → m.free = true := by
  cases m <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem freeRight (m : Model) : m.rank ∈ [2] → m.free = true := by
  cases m <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem complete [Lean.Grind.IsCharP K 0] :
    ∀ {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} (H : T.Pairing),
      Reduction.Compatible H → T.ordered →
      T.left.m.rank ∈ [0] → T.right.m.rank ∈ [2] → Validated ff H := by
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
    rw [if_pos (show a.1.rank ∈ [0] ∧ b.1.rank ∈ [2] ∧ a.1.key a.2 ≤ b.1.key b.2 ∧ _ from ⟨ha',hb',ho,heq⟩)]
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
  · exact False.elim ((by decide +kernel : Model.c18_2528.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2587.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_2588.rank ∉ activeSlice) hact)
  · exact rows_c18_4701 t i
  · exact False.elim ((by decide +kernel : Model.c18_5241.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5243.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_5253.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_6056.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_8302.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9099.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c18_9772.rank ∉ activeSlice) hact)
  · exact False.elim ((by decide +kernel : Model.c19_238.rank ∉ activeSlice) hact)
  · exact rows_c19_488 t i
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
  ⟨13,13,[192495099,0,192495099,0,227250508,189716751,155462308,189716751,192495099,170016949,192495099,170016949,0,170016949,0,170016949,95699125,0,95699125,0,95699125,107560443,95699125,107560443,102127887,139537060,102127887,261755212,0,107560443,0,107560443],[[4,0,7,3,10,2,5,1,9,8,6,11],[4,0,7,3,11,2,5,1,9,8,6,10],[4,0,7,6,10,1,8,2,9,5,3,11],[4,0,7,6,11,1,8,2,9,5,3,10],[7,0,4,3,10,2,5,1,9,8,6,11],[7,0,4,3,11,2,5,1,9,8,6,10],[7,0,4,6,10,1,8,2,9,5,3,11],[7,0,4,6,11,1,8,2,9,5,3,10]]⟩,
  ⟨14,14,[0,96943611,0,96943611,94165263,259101004,94165263,123611812,106315957,96943611,106315957,96943611,106315957,0,106315957,0,0,191250613,0,191250613,171261435,191250613,171261435,191250613,203238052,165828879,229904716,165828879,171261435,0,171261435,0],[[4,0,7,5,10,1,3,2,9,6,8,11],[4,0,7,5,11,1,3,2,9,6,8,10],[4,0,7,8,10,2,6,1,9,3,5,11],[4,0,7,8,11,2,6,1,9,3,5,10],[7,0,4,5,10,1,3,2,9,6,8,11],[7,0,4,5,11,1,3,2,9,6,8,10],[7,0,4,8,10,2,6,1,9,3,5,11],[7,0,4,8,11,2,6,1,9,3,5,10]]⟩,
  ⟨15,15,[0,46513659,253920449,46513659,49043727,68497906,154216273,154216273,0,46513659,253920449,46513659,49043727,0,154216273,154216273,289705921,276185269,289705921,276185269,191375185,276185269,289705921,276185269,0,0,253920449,62944062,191375185,191375185,253920449,0],[[3,1,7,6,5,4,0,8,9,2,10,11],[3,1,7,10,5,4,0,8,9,2,6,11],[3,1,7,10,5,8,2,4,9,0,6,11],[7,1,3,10,5,4,0,8,9,2,6,11],[7,1,3,10,5,8,0,4,9,2,6,11],[7,1,3,10,11,8,2,4,9,0,6,5]]⟩,
  ⟨16,16,[78364155,0,58664785,58664785,0,80894223,174420798,80894223,78364155,0,58664785,58664785,0,80894223,174420798,80894223,0,0,221318679,221318679,0,206271294,221318679,221318679,224097171,224097171,0,282864292,224097171,224097171,174420798,282864292],[[5,1,11,3,4,10,0,6,9,2,7,8],[5,1,11,3,4,6,2,10,9,0,7,8],[5,1,11,7,4,10,0,6,9,2,3,8],[5,1,11,7,4,6,2,10,9,0,3,8],[11,1,5,3,4,6,0,10,9,2,7,8],[11,1,5,3,4,10,0,6,9,2,7,8],[11,1,5,3,4,6,2,10,9,0,7,8],[11,1,5,7,8,6,0,10,9,2,3,4]]⟩,
  ⟨17,17,[220571473,220571473,0,0,0,33368740,0,0,220571473,220571473,263163841,263163841,263163841,263163841,263163841,263163841,54352143,33368740,54352143,0,0,59784699,0,59784699,79773877,286142962,79773877,0,79773877,59784699,79773877,59784699],[[5,1,11,6,7,0,4,2,9,8,10,3],[5,1,11,6,7,2,4,0,9,8,10,3],[5,1,11,6,3,0,8,2,9,4,10,7],[5,1,11,6,7,0,8,2,9,4,10,3],[5,1,11,6,7,2,8,0,9,4,10,3],[11,1,5,6,7,2,4,0,9,8,10,3],[11,1,5,6,3,0,8,2,9,4,10,7],[11,1,5,6,7,0,8,2,9,4,10,3],[11,1,5,10,7,2,4,0,9,8,6,3]]⟩,
  ⟨18,18,[0,0,0,59910820,0,0,278964049,278964049,265818049,265818049,265818049,265818049,265818049,265818049,278964049,278964049,0,33242619,0,33242619,30464271,0,30464271,59910820,74465461,33242619,74465461,33242619,74465461,0,74465461,217133554],[[6,1,10,5,4,0,3,2,9,7,11,8],[6,1,10,5,4,2,3,0,9,7,11,8],[6,1,10,5,8,0,3,2,9,7,11,4],[6,1,10,5,4,0,7,2,9,3,11,8],[6,1,10,5,4,2,7,0,9,3,11,8],[10,1,6,5,4,0,3,2,9,7,11,8],[10,1,6,5,8,0,3,2,9,7,11,4],[10,1,6,5,4,2,7,0,9,3,11,8],[10,1,6,11,4,2,7,0,9,3,5,8]]⟩,
  ⟨19,19,[32122705,32122705,70401531,0,182383422,75585807,0,75585807,32122705,32122705,70401531,0,182383422,75585807,0,75585807,0,213854884,274527123,274527123,182383422,213854884,274527123,274527123,279711255,279711255,0,0,279711255,279711255,0,158495550],[[6,1,10,4,7,11,0,5,9,2,8,3],[6,1,10,4,7,5,2,11,9,0,8,3],[6,1,10,8,7,11,0,5,9,2,4,3],[6,1,10,8,7,5,2,11,9,0,4,3],[10,1,6,4,3,5,0,11,9,2,8,7],[10,1,6,8,7,5,0,11,9,2,4,3],[10,1,6,8,7,11,0,5,9,2,4,3],[10,1,6,8,7,5,2,11,9,0,4,3]]⟩,
  ⟨20,20,[147000855,147000855,253920449,195025167,147000855,147000855,71935825,71935825,39960757,195025167,39960757,184159767,39960757,296259916,39960757,71935825,0,216509092,253920449,0,0,216509092,253920449,0,0,0,253920449,0,296259916,296259916,296259916,296259916],[[2,1,0,3,5,4,6,8,9,10,7,11],[2,1,0,3,11,8,6,4,9,10,7,5],[2,1,0,3,5,4,10,8,9,6,7,11],[2,1,0,3,11,8,10,4,9,6,7,5],[2,1,0,7,5,4,6,8,9,10,3,11],[2,1,0,7,5,8,6,4,9,10,3,11],[2,1,0,7,11,8,6,4,9,10,3,5]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem group0_ok : group0.all Group.check = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def group1 : List Group := [
  ⟨21,21,[18727093,147000855,18727093,200333583,18727093,50702161,18727093,227250508,259228865,200333583,184159767,184159767,50702161,50702161,184159767,184159767,259228865,0,0,0,227250508,227250508,227250508,227250508,259228865,0,0,0,259228865,0,214479346,214479346],[[2,1,0,3,5,10,4,6,9,8,7,11],[2,1,0,3,11,6,4,10,9,8,7,5],[2,1,0,3,11,10,4,6,9,8,7,5],[2,1,0,7,5,10,4,6,9,8,3,11],[2,1,0,7,11,6,4,10,9,8,3,5],[2,1,0,7,11,10,4,6,9,8,3,5],[2,1,0,7,5,10,8,6,9,4,3,11]]⟩,
  ⟨22,22,[178851351,178851351,40085329,40085329,178851351,178851351,168483087,296387777,253792588,71811253,40085329,71811253,168483087,71811253,152309271,71811253,0,0,0,296387777,280589118,0,0,296387777,253792588,253792588,253792588,253792588,280589118,0,219787762,296387777],[[2,1,0,5,3,6,4,10,9,8,11,7],[2,1,0,5,3,10,4,6,9,8,11,7],[2,1,0,5,7,6,4,10,9,8,11,3],[2,1,0,5,3,10,8,6,9,4,11,7],[2,1,0,5,7,6,8,10,9,4,11,3],[2,1,0,11,3,10,8,6,9,4,5,7]]⟩,
  ⟨23,23,[179099919,248612033,168234519,168234519,34776913,34776913,168234519,168234519,200085015,66502837,179099919,66502837,34776913,66502837,301568332,66502837,0,248612033,222196542,0,0,248612033,0,0,278180338,248612033,222196542,0,301568332,301568332,301568332,301568332],[[2,1,0,6,4,5,3,11,9,7,10,8],[2,1,0,6,8,11,3,5,9,7,10,4],[2,1,0,6,4,5,7,11,9,3,10,8],[2,1,0,6,8,5,7,11,9,3,10,4],[2,1,0,6,8,11,7,5,9,3,10,4],[2,1,0,10,8,11,3,5,9,7,6,4]]⟩,
  ⟨24,24,[24160081,24160081,162926103,162926103,261883073,152557839,162926103,162926103,55886005,24160081,55886005,229904716,55886005,194776599,55886005,152557839,261883073,0,283488754,283488754,261883073,0,0,0,229904716,229904716,229904716,229904716,261883073,0,0,0],[[2,1,0,4,6,11,3,5,9,7,8,10],[2,1,0,4,6,11,7,5,9,3,8,10],[2,1,0,4,10,5,7,11,9,3,8,6],[2,1,0,4,10,11,7,5,9,3,8,6],[2,1,0,8,6,11,7,5,9,3,4,10],[2,1,0,8,10,5,7,11,9,3,4,6],[2,1,0,8,10,11,7,5,9,3,4,6]]⟩,
  ⟨25,25,[147249423,34652341,162926103,34652341,248484172,34652341,66627409,34652341,194776599,194776599,147249423,301696193,194776599,194776599,66627409,66627409,0,0,0,301696193,248484172,248484172,248484172,248484172,285518500,0,0,301696193,285518500,0,0,301696193],[[2,1,0,4,6,3,5,7,9,11,8,10],[2,1,0,4,6,7,5,3,9,11,8,10],[2,1,0,4,10,3,5,7,9,11,8,6],[2,1,0,8,6,7,5,3,9,11,4,10],[2,1,0,8,10,3,5,7,9,11,4,6],[2,1,0,8,6,7,11,3,9,5,4,10],[2,1,0,8,10,3,11,7,9,5,4,6]]⟩,
  ⟨26,26,[217792693,241930177,217792693,241930177,217792693,170141521,217792693,241930177,0,0,23130942,301696193,170141521,170141521,0,301696193,38551035,0,38551035,301696193,73806322,43735311,201992017,201992017,38551035,0,38551035,301696193,0,43735311,201992017,201992017],[[4,1,8,11,6,3,0,7,9,2,5,10],[4,1,8,11,6,7,0,3,9,2,5,10],[4,1,8,11,10,3,2,7,9,0,5,6],[8,1,4,5,6,7,0,3,9,2,11,10],[8,1,4,11,6,7,0,3,9,2,5,10],[8,1,4,11,6,3,2,7,9,0,5,10]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem group1_ok : group1.all Group.check = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def groups : List Group := [group0,group1].flatten
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def selectedIds : List Nat := [13,14,15,16,17,18,19,20,21,22,23,24,25,26]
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
def leftRanks : List Nat := [0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def rightRanks : List Nat := [2]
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
def D013 : Reduced := ⟨[([],[5,7,2],[]),([],[],[]),([],[5,7,2],[1,2,1]),([-3,-6,-2],[-3,-6,-2],[1,1,1]),([0,12,5],[3,8,3],[-3,-5,-4]),([0,-12,-5],[9,9,2],[3,2,2]),([-6,0,1],[9,11,3],[1,1]),([0,-12,-5],[9,9,2],[6,10,5]),([1],[],[]),([-6,0,1],[9,11,3],[0,3,1]),([-3,-6,-2],[-3,-6,-2],[]),([0,12,5],[3,8,3],[-6,-7,-6])],[[],[-12,-14,-3],[15,25,8],[0,-3,-1],[],[-9,-6,-1],[6,7,2],[-3,1,1],[6,10,3],[],[-12,-11,-4],[]],1,[3,5,4,1]⟩
def D014 : Reduced := ⟨[([],[-5,-8,-3],[]),([],[],[]),([],[-5,-8,-3],[-1,-1]),([0,-5,-3],[0,-5,-3],[1]),([54,165,79],[-3,47,29],[-24,-26,-7]),([-33,46,39],[60,71,21],[-9,3,5]),([-15,18,16],[-36,-50,-17],[-5,-8,-3]),([-33,46,39],[60,71,21],[21,4,-5]),([1],[],[]),([-15,18,16],[-36,-50,-17],[-18,-9,1]),([0,-5,-3],[0,-5,-3],[]),([54,165,79],[-3,47,29],[-21,-4,5])],[[],[-258,-473,-190],[21,211,118],[141,104,12],[],[-18,-9,1],[6,86,49],[21,31,11],[21,31,11],[],[-21,-211,-118],[]],1,[3,4,3,1]⟩
def D015 : Reduced := ⟨[([],[-2,-3,-2],[]),([],[],[]),([],[-2,-3,-2],[16,21,12]),([-37,-49,-28],[-37,-49,-28],[200,265,151]),([4410,5842,3329],[10252,13581,7739],[-41824,-55405,-31572]),([3329,4410,2513],[4410,5842,3329],[-17991,-23833,-13581]),([1432,1897,1081],[2513,3329,1897],[-13581,-17991,-10252]),([3329,4410,2513],[4410,5842,3329],[-21320,-28243,-16094]),([1],[],[]),([1432,1897,1081],[2513,3329,1897],[-12149,-16094,-9171]),([-37,-49,-28],[-37,-49,-28],[]),([4410,5842,3329],[10252,13581,7739],[-65657,-86977,-49563])],[[351,465,265],[],[1432,1897,1081],[],[1897,2513,1432],[2513,3329,1897],[-9,-12,-7],[2,2,1],[],[],[28,37,21],[4410,5842,3329]],1,[-1,0,1,1]⟩
def D016 : Reduced := ⟨[([],[1,2],[]),([],[],[]),([],[1,2],[1,1]),([1,2],[1,2],[-1,-1,-1]),([1,4,4],[0,3,7],[0,1,2]),([1,4,4],[4,11,4],[1,3,1]),([2,6,3],[-1,-1,3],[1,3,2]),([1,4,4],[4,11,4],[3,8,2]),([1],[],[]),([2,6,3],[-1,-1,3],[0,1,3]),([1,2],[1,2],[]),([1,4,4],[0,3,7],[1,4,3])],[[9,42,49],[],[-1,8,24],[7,18,4],[-1,8,24],[],[],[7,21,11],[-16,-23,33],[],[9,42,49],[3,7]],1,[1,3,2,1]⟩
def D017 : Reduced := ⟨[([],[0,0,0,-1],[]),([],[],[]),([],[0,0,0,-1],[1,2,1]),([1,2,3,2],[1,2,3,2],[2,4,3,1]),([13,21,42,21],[5,10,18,13],[-1,-1,-3]),([0,2,2,5],[3,5,10,5],[0,1,1,1]),([-3,-4,-9,-3],[0,-1,-1,-3],[0,1,1]),([0,2,2,5],[3,5,10,5],[1,2,4,1]),([1],[],[]),([-3,-4,-9,-3],[0,-1,-1,-3],[-1,-1,-3,-2]),([1,2,3,2],[1,2,3,2],[]),([13,21,42,21],[5,10,18,13],[1,2,3,3])],[[34,55,110,55],[],[13,21,42,21],[-34,-68,-123,-89],[13,21,42,21],[],[],[21,21,55],[0,8,8,21],[],[3,3,8],[5,8,16,8]],1,[1,2,4,3,1]⟩
def D018 : Reduced := ⟨[([],[0,0,0,1],[]),([],[],[]),([],[0,0,0,1],[1,1]),([0,0,0,1],[0,0,0,1],[0,-3,-3,-1]),([-13,-18,-39,-13],[-5,-5,-13],[1,2,4,3]),([-5,-7,-15,-5],[-2,-4,-7,-5],[-1,-2,-3,-1]),([-3,-4,-9,-3],[2,4,7,5],[1,2,2,1]),([-5,-7,-15,-5],[-2,-4,-7,-5],[0,-1,0,-1]),([1],[],[]),([-3,-4,-9,-3],[2,4,7,5],[0,1,0,1]),([0,0,0,1],[0,0,0,1],[]),([-13,-18,-39,-13],[-5,-5,-13],[-1,-1,-2,1])],[[34,47,102,34],[],[13,18,39,13],[21,29,63,21],[34,47,102,34],[],[],[8,16,29,21],[34,68,123,89],[],[0,2,2,5],[3,3,8]],1,[1,2,4,3,1]⟩
def D019 : Reduced := ⟨[([],[-5,-7,-4],[]),([],[],[]),([],[-5,-7,-4],[-21,-28,-16]),([-265,-351,-200],[-265,-351,-200],[1432,1897,1081]),([-2839729,-3761840,-2143648],[-696081,-922111,-525456],[8745217,11584946,6601569]),([55405,73396,41824],[23833,31572,17991],[-299426,-396655,-226030]),([226030,299426,170625],[128801,170625,97229],[-696081,-922111,-525456]),([55405,73396,41824],[23833,31572,17991],[-202197,-267854,-152634]),([1],[],[]),([226030,299426,170625],[128801,170625,97229],[-1092736,-1447567,-824882]),([-265,-351,-200],[-265,-351,-200],[]),([-2839729,-3761840,-2143648],[-696081,-922111,-525456],[24092003,31915109,18186515])],[[-31572,-41824,-23833],[],[97229,128801,73396],[396655,525456,299426],[-114,-151,-86],[],[],[1618192,2143648,1221537],[151,200,114],[],[12,16,9],[10252,13581,7739]],1,[-1,0,1,1]⟩
def D020 : Reduced := ⟨[([],[-2,-3,-1],[]),([],[],[]),([],[-2,-3,-1],[-1,-1,0,1]),([0,0,1,1],[0,0,1,1],[0,3,6,5]),([-10,-19,-15,1],[0,18,35,29],[-6,17,46,46]),([2,5,6,3],[4,12,15,7],[6,19,24,12]),([-10,-19,-15,1],[-2,3,10,11],[-6,17,46,46]),([2,5,6,3],[4,12,15,7],[12,34,40,17]),([1],[],[]),([-10,-19,-15,1],[-2,3,10,11],[0,18,35,29]),([0,0,1,1],[0,0,1,1],[]),([-10,-19,-15,1],[0,18,35,29],[-46,-57,-11,52])],[[],[],[-4,-6,-4,1],[-6,-7,0,8],[-16,-12,12,31],[-264,-534,-465,-34],[-114,-239,-217,-28],[-18,-31,-21,6],[14,67,100,64],[],[-184,-332,-246,41],[-184,-332,-246,41]],1,[2,5,6,3,1]⟩
def D021 : Reduced := ⟨[([],[2,5,3,1],[]),([],[],[]),([],[2,5,3,1],[-1,-1,-1]),([0,2,2,1],[0,2,2,1],[0,1,1,1]),([0,0,-2,-1],[-2,-5,-7,-4],[0,-2,-3,-3]),([-2,-5,-5,-1],[-2,-3,-4],[-4,-8,-9,-2]),([-2,-1,-1],[0,0,-2,-1],[-2,-5,-7,-3]),([-2,-5,-5,-1],[-2,-3,-4],[-6,-11,-13,-3]),([1],[],[]),([-2,-1,-1],[0,0,-2,-1],[-2,-3,-4,-2]),([0,2,2,1],[0,2,2,1],[]),([0,0,-2,-1],[-2,-5,-7,-4],[-2,-7,-10,-6])],[[],[],[4,6,6,1],[2,1,-1,-5],[12,26,30,11],[0,10,17,19],[24,46,55,12],[8,14,15,2],[18,41,51,21],[],[42,87,106,33],[14,39,51,28]],1,[2,5,7,4,1]⟩
def D022 : Reduced := ⟨[([],[-448,-272],[]),([],[],[]),([],[-448,-272],[-256,-192]),([-2880,-1456],[-2880,-1456],[-1408,-1440]),([276512,-57544],[46336,-506688],[23168,-253344]),([135360,2896],[394496,135360],[197248,67680]),([-61888,-64784],[-197248,-67680],[-160512,-98624]),([135360,2896],[394496,135360],[394496,135360]),([1],[],[]),([-61888,-64784],[-197248,-67680],[-197248,-67680]),([-2880,-1456],[-2880,-1456],[]),([276512,-57544],[46336,-506688],[553024,-115088])],[[],[],[364,93],[679320,728458],[334056,54742],[1148,-967],[115088,224572],[1456916,753027],[167028,27371],[],[-109484,84915],[6164,2115]],2,[4,3,1]⟩
def D023 : Reduced := ⟨[([],[-2,1],[]),([],[],[]),([],[-2,1],[-1,1]),([-2,-1],[-2,-1],[-2]),([2,3],[0,8],[0,4]),([2,3],[8,4],[4,2]),([2,3],[-4,2],[0,4]),([2,3],[8,4],[8,4]),([1],[],[]),([2,3],[-4,2],[-4,2]),([-2,-1],[-2,-1],[]),([2,3],[0,8],[4,6])],[[],[],[-2,5],[6,17],[12,34],[40,28],[-10,-7],[12,34],[40,28],[],[-14,3],[34,11]],1,[2,1,1]⟩
def D024 : Reduced := ⟨[([],[-2,3,5,2],[]),([],[],[]),([],[-2,3,5,2],[1,2,1]),([-10,-7,1,2],[-10,-7,1,2],[-4,-5,-2]),([322,547,340,75],[92,52,-23,-23],[-52,-6,40,23]),([12,-80,-103,-40],[-34,-11,18,12],[18,-5,-22,-11]),([-138,-213,-121,-23],[12,-80,-103,-40],[18,-5,-22,-11]),([12,-80,-103,-40],[-34,-11,18,12],[24,70,59,18]),([1],[],[]),([-138,-213,-121,-23],[12,-80,-103,-40],[-80,-132,-80,-17]),([-10,-7,1,2],[-10,-7,1,2],[]),([322,547,340,75],[92,52,-23,-23],[34,201,201,69])],[[],[],[8,12,6,1],[-80,-52,12,17],[4,28,29,10],[-80,-52,12,17],[208,174,13,-28],[-138,57,190,92],[12,20,13,3],[],[-322,-357,-121,6],[34,131,120,39]],1,[2,3,4,3,1]⟩
def D025 : Reduced := ⟨[([],[-6,-5,1,3],[]),([],[],[]),([],[-6,-5,1,3],[-1,-2,-1]),([-46,-77,-50,-8],[-46,-77,-50,-8],[-8,-13,-8,-1]),([-5870,-14463,-13074,-4520],[-3014,-4889,-3053,-408],[-448,322,1059,730]),([658,2895,3303,1467],[-882,-889,-112,289],[144,538,585,249]),([882,889,112,-289],[-672,-1362,-1073,-296],[-122,-237,-180,-46]),([658,2895,3303,1467],[-882,-889,-112,289],[-290,-673,-586,-192]),([1],[],[]),([882,889,112,-289],[-672,-1362,-1073,-296],[116,-86,-278,-191]),([-46,-77,-50,-8],[-46,-77,-50,-8],[]),([-5870,-14463,-13074,-4520],[-3014,-4889,-3053,-408],[-1554,-2251,-1185,-7])],[[],[],[20,46,40,13],[3512,5492,3262,321],[-94,5,132,106],[-3512,-5492,-3262,-321],[-12712,-15474,-5453,2159],[10342,15013,7933,71],[106,259,233,80],[],[24360,51764,42346,12533],[-2564,-1924,627,1338]],1,[2,3,3,2,1]⟩
def D026 : Reduced := ⟨[([],[0,0,1],[]),([],[],[]),([],[0,0,1],[-2,-2,-1]),([1,2,1],[1,2,1],[-2,-1,-1]),([1,1,-3],[2,5,1],[-1,-2]),([-1,-3,-1],[1,2],[-1,-1]),([1,2,-1],[-1,-3,-2],[0,-1]),([-1,-3,-1],[1,2],[0,2,1]),([1],[],[]),([1,2,-1],[-1,-3,-2],[1,1,-1]),([1,2,1],[1,2,1],[]),([1,1,-3],[2,5,1],[-2,-5,-2])],[[-8,-13,13],[],[-4,-8,3],[4,8,-3],[],[-3,-7],[-4,-5,10],[11,29,8],[0,3,7],[],[21,60,26],[]],1,[1,3,2,1]⟩
set_option maxRecDepth 4096 in
def coordinates : List Reduced := [D013,D013,D013,D013,D013,D013,D013,D013,D013,D013,D013,D013,D013,D013,D014,D015,D016,D017,D018,D019,D020,D021,D022,D023,D024,D025,D026]
def atIndex (n : Nat) := coordinates[n]?.getD D013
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

def base : Nat := 4562440617622195218641171605700291324893228507248559930579192517899275167208677386505912811317371399778642309573594407310688704721375437998252661319722214188251994674360264950082874192246603776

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
def sample0 : List Nat := [13, 14, 15, 16, 17, 18, 19, 20]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem sample0_ok : sample0.all quick = true := by decide +kernel
def sample8 : List Nat := [21, 22, 23, 24, 25, 26]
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
  (Sync.retained.filter (fun u => (atIndex u.1).fixed)).length == 102 &&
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
  private theorem z0 : tail (batches Sync.group0) 63 = true := by decide +kernel
  private theorem h0_62 : part (batches Sync.group0) 62 1 = true := by decide +kernel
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
  tail_zero (glue h0_0 (glue h0_2 (glue h0_4 (glue h0_6 (glue h0_8 (glue h0_10 (glue h0_12 (glue h0_14 (glue h0_16 (glue h0_18 (glue h0_20 (glue h0_22 (glue h0_24 (glue h0_26 (glue h0_28 (glue h0_30 (glue h0_32 (glue h0_34 (glue h0_36 (glue h0_38 (glue h0_40 (glue h0_42 (glue h0_44 (glue h0_46 (glue h0_48 (glue h0_50 (glue h0_52 (glue h0_54 (glue h0_56 (glue h0_58 (glue h0_60 (glue h0_62 z0))))))))))))))))))))))))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem z1 : tail (batches Sync.group1) 39 = true := by decide +kernel
  private theorem h1_38 : part (batches Sync.group1) 38 1 = true := by decide +kernel
  private theorem h1_36 : part (batches Sync.group1) 36 2 = true := by decide +kernel
  private theorem h1_34 : part (batches Sync.group1) 34 2 = true := by decide +kernel
  private theorem h1_32 : part (batches Sync.group1) 32 2 = true := by decide +kernel
  private theorem h1_30 : part (batches Sync.group1) 30 2 = true := by decide +kernel
  private theorem h1_28 : part (batches Sync.group1) 28 2 = true := by decide +kernel
  private theorem h1_26 : part (batches Sync.group1) 26 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem h1_24 : part (batches Sync.group1) 24 2 = true := by decide +kernel
  private theorem h1_22 : part (batches Sync.group1) 22 2 = true := by decide +kernel
  private theorem h1_20 : part (batches Sync.group1) 20 2 = true := by decide +kernel
  private theorem h1_18 : part (batches Sync.group1) 18 2 = true := by decide +kernel
  private theorem h1_16 : part (batches Sync.group1) 16 2 = true := by decide +kernel
  private theorem h1_14 : part (batches Sync.group1) 14 2 = true := by decide +kernel
  private theorem h1_12 : part (batches Sync.group1) 12 2 = true := by decide +kernel
  private theorem h1_10 : part (batches Sync.group1) 10 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem h1_8 : part (batches Sync.group1) 8 2 = true := by decide +kernel
  private theorem h1_6 : part (batches Sync.group1) 6 2 = true := by decide +kernel
  private theorem h1_4 : part (batches Sync.group1) 4 2 = true := by decide +kernel
  private theorem h1_2 : part (batches Sync.group1) 2 2 = true := by decide +kernel
  private theorem h1_0 : part (batches Sync.group1) 0 2 = true := by decide +kernel
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem chunk1 : (batches Sync.group1).all (fastCheck 51) = true :=
  tail_zero (glue h1_0 (glue h1_2 (glue h1_4 (glue h1_6 (glue h1_8 (glue h1_10 (glue h1_12 (glue h1_14 (glue h1_16 (glue h1_18 (glue h1_20 (glue h1_22 (glue h1_24 (glue h1_26 (glue h1_28 (glue h1_30 (glue h1_32 (glue h1_34 (glue h1_36 (glue h1_38 z1))))))))))))))))))))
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
    FinishedOn K 53 [0] [2] :=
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
  ∀ x y : Nat, x ≤ y → y < 17 → x ∈ ([0] : List Nat) → y ∈ ([2] : List Nat) →
    mark i ranked[x]! → mark j ranked[y]! → m ≤ 53

end Circles.Space.Retained.Projected

open Circles.Space.Retained.Projected in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H2_R1_H1_R1.H3 := by
  change realSlice @realCard
  rw [realCard_eq]
  exact fun _ _ _ hsplit hne _ _ hs sep full _ _ hxy hy hxA hyB hi hj =>
    slice_bound hsplit hne hs sep full hxy hy hi hj hxA hyB
      (Circles.FreeFree.complete (K:=ℝ)) (Circles.Space.Retained.ff_in_all) (Circles.Space.Retained.Sync.tail (K:=ℝ))
