/- SPDX-License-Identifier: MIT -/
import CirclesProof
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/- The projective consequence in the ordinary real projective space.
This standalone entry does not import any OMA statement or reduction. -/
namespace Circles.ProjectiveCoordinates
open Circles.Space

section
variable {K : Type} [Lean.Grind.Field K] {P : Fin 13 → Vec K}
    {m : Nat} {s : Fin 13 → Fin m → Prop}

def Support (P : Fin 13 → Vec K) (S : Fin 13 → Prop) :=
  count S = 4 ∧ ∃ n : Vec K, n ≠ (0,0,0,0) ∧ ∀ u, dot4 n (P u) = 0 ↔ S u

/-- Count supports satisfying any additional predicate.  There is one copy
per support, independently of the scaling of its nonzero normal vector. -/
theorem weighted (lines : noLines P)
    (good : ∀ t, Support P (fun u => s u t))
    (sep : ∀ a b, (∀ u, s u a ↔ s u b) → a = b)
    (full : ∀ S, Support P S → ∃ t, ∀ u, s u t ↔ S u)
    (w : (Fin 13 → Prop) → Prop) :
    count (fun j => w (fun i => s i j)) =
    count (fun r => w (fun i => member i (row r)) ∧
      Events.single near (fun t => zeroRow P (row t)) r) := by
  let R := fun j r => w (fun i => s i j) ∧ (fun i => s i j) = (fun i => member i (row r))
  have left (j : Fin m) : bit (w (fun i => s i j)) = count (R j) := by
    by_cases h : w (fun i => s i j)
    · obtain ⟨q,hq,eq⟩ := support_four (good j).1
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
      · rintro ⟨_,hk⟩
        exact sep k j fun u => Iff.of_eq (congrFun (hk.trans he.symm) u)
      · intro hk
        subst k
        exact ⟨he.symm ▸ h.1,he⟩
    · rw [bit_no h]
      apply count_empty
      rintro j ⟨hj,he⟩
      exact h ⟨Eq.mp (congrArg w he) hj, (Eq.mp (congrArg (Support P) he) (good j)).2⟩
  have step := sum_eq left
  rw [sum_count_swap R, sum_eq right] at step
  rw [← exact715 P lines]
  exact step

theorem scores (lines : noLines P)
    (good : ∀ t, Support P (fun u => s u t))
    (sep : ∀ a b, (∀ u, s u a ↔ s u b) → a = b)
    (full : ∀ S, Support P S → ∃ t, ∀ u, s u t ↔ S u) :
    m = planes P ∧ ∀ i, count (s i) = valence P i := by
  refine ⟨?_,fun i => weighted lines good sep full (fun u => u i)⟩
  have h := weighted lines good sep full fun _ => True
  rw [count_all _ (fun _ => trivial)] at h
  exact h.trans (count_eq fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩)

/-- If all thirteen points lie on one plane, every plane through three of
them contains all thirteen. In particular it cannot have support size four. -/
theorem coplanar (lines : noLines P)
    (flat : ∃ n : Vec K, n ≠ (0,0,0,0) ∧ ∀ u, dot4 n (P u) = 0) :
    planes P = 0 := by
  obtain ⟨n,hn,h⟩ := flat
  unfold planes
  rw [← count715 _ lines]
  apply count_empty
  rintro r ⟨v,hv,H⟩
  have ht := lines _ _ _ (row_census.valid r).1
  have e := plane_iff ht hv ((H _).mpr (Or.inl rfl))
    ((H _).mpr (Or.inr (Or.inl rfl))) ((H _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have f := plane_iff ht hn (h _) (h _) (h _)
  have all : ∀ u, member u (row r) := fun u =>
    (H u).mp ((e _).mpr ((f _).mp (h u)))
  have bad := count_all _ all
  rw [row_four] at bad
  contradiction

end

theorem card_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    Circles.count p = (Finset.univ.filter p).card := by
  have hsum : ∀ {k : ℕ} (f : Fin k → ℕ), Circles.sum f = ∑ i, f i := by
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

structure Saturated (P : Fin 13 → Vec ℝ) {m : ℕ} (s : Fin 13 → Fin m → Prop) : Prop where
  good : ∀ t, Support P (fun u => s u t)
  sep : ∀ a b, (∀ u, s u a ↔ s u b) → a = b
  full : ∀ S, Support P S → ∃ t, ∀ u, s u t ↔ S u

/-- The subtype of all qualifying rows indexes a full support family. -/
theorem enumerate (P : Fin 13 → Vec ℝ) :
    ∃ (m : ℕ) (s : Fin 13 → Fin m → Prop), Saturated P s := by
  classical
  let R := {r : Fin 715 // exactRow P (row r)}
  let f := (Fintype.equivFin R).symm
  let s (u : Fin 13) (t : Fin (Fintype.card R)) := member u (row (f t).val)
  refine ⟨_,s,?_,?_,?_⟩
  · intro t
    exact ⟨row_four _,(f t).property⟩
  · intro a b h
    exact f.injective (Subtype.ext (row_census.unique _ _ (fun u => (h u).mp)))
  · intro S h
    obtain ⟨q,hq,hs⟩ := support_four h.1
    obtain ⟨r,hr⟩ := row_census.complete q hq
    have he : ∀ u, member u (row r) ↔ S u := fun u => (hr u).trans (hs u).symm
    obtain ⟨n,hn,hn'⟩ := h.2
    have exactR : exactRow P (row r) :=
      ⟨n,hn,fun u => (hn' u).trans (he u).symm⟩
    let t : R := ⟨r,exactR⟩
    refine ⟨f.symm t,?_⟩
    intro u
    unfold s
    rw [f.apply_symm_apply]
    exact he u

theorem completeReal : Ellipse.Complete ℝ := by
  intro A h h'
  have b : BddAbove {x : ℝ | A x} := by
    obtain ⟨u,hu⟩ := h'
    exact ⟨u,fun x hx => hu x hx⟩
  have a : Set.Nonempty {x : ℝ | A x} := h
  have hsup := isLUB_csSup a b
  exact ⟨_,fun x hx => hsup.1 hx,fun u hu => hsup.2 (fun x hx => hu x hx)⟩

end Circles.ProjectiveCoordinates

namespace Circles.RealProjective
open Space ProjectiveCoordinates

abbrev Vector := Vec ℝ
abbrev Vector₀ := {v : Vector // v ≠ (0,0,0,0)}

theorem smul_mul (a b : ℝ) (v : Vector) :
    smul4 a (smul4 b v) = smul4 (a * b) v := by
  simp [smul4,mul_assoc]

theorem smul_one (v : Vector) : smul4 1 v = v := by simp [smul4]

def scalars : Setoid Vector₀ where
  r x y := ∃ c : ℝ, c ≠ 0 ∧ y.val = smul4 c x.val
  iseqv := by
    constructor
    · intro x
      exact ⟨1,one_ne_zero,(smul_one _).symm⟩
    · rintro x y ⟨c,h,e⟩
      refine ⟨c⁻¹,inv_ne_zero h,?_⟩
      rw [e,smul_mul,inv_mul_cancel₀ h,smul_one]
    · rintro x y z ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
      refine ⟨b*a,mul_ne_zero hb ha,?_⟩
      rw [eb,ea,smul_mul]

/-- Points and dual planes have separate roles in the same homogeneous model. -/
abbrev Point := Quotient scalars
abbrev Plane := Quotient scalars
def ray (v : Vector₀) : Point := Quotient.mk scalars v
noncomputable def rep (x : Point) : Vector₀ := x.out
theorem recover (x : Point) : ray (rep x) = x := Quotient.out_eq x

def incident (n : Plane) (x : Point) : Prop := dot4 (rep n).val (rep x).val = 0

/-- Point-plane incidence is independent of both chosen scales. -/
theorem incidence (n x : Vector₀) :
    incident (ray n) (ray x) ↔ dot4 n.val x.val = 0 := by
  have a : scalars (rep (ray n)) n := Quotient.mk_out n
  have b : scalars (rep (ray x)) x := Quotient.mk_out x
  obtain ⟨c,hc,ec⟩ := a
  obtain ⟨d,hd,ed⟩ := b
  have scale (u v : Vector) :
      dot4 (smul4 c u) (smul4 d v) = c*d*dot4 u v := by
    simp only [dot4,smul4]
    grind
  unfold incident
  conv_rhs => rw [ec,ed,scale]
  simp [hc,hd]

/-- For distinct x and y the line xy is the intersection of all planes
through x and y. This definition treats points at infinity uniformly. -/
def onLine (x y z : Point) := ∀ n : Plane, incident n x → incident n y → incident n z

def General (p : Fin 13 → Point) :=
  Function.Injective p ∧ ∀ i j k, distinct3 i j k → ¬onLine (p i) (p j) (p k)

private theorem swap_volume (x y z w : Vector) : d4 x y w z = -d4 x y z w := by
  simp only [d4,normal,d3,d2,dropX,dropY,dropB,dropA,dot4]
  grind

theorem off_line (x y z : Vector₀) (h : NoThree x.val y.val z.val) :
    ¬onLine (ray x) (ray y) (ray z) := by
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp h
  let n := normal x.val y.val w
  have nz : dot4 n z.val ≠ 0 := by
    change d4 x.val y.val w z.val ≠ 0
    rw [swap_volume]
    exact neg_ne_zero.mpr hw
  have non : n ≠ (0,0,0,0) := by
    intro e
    apply nz
    rw [e]
    simp [dot4]
  let q : Vector₀ := ⟨n,non⟩
  obtain ⟨a,b,_⟩ := normal_orthogonal x.val y.val w
  intro col
  exact nz ((incidence q z).mp (col (ray q) ((incidence q x).mpr a) ((incidence q y).mpr b)))

private theorem separate {x y z : Point} (h : ¬onLine x y z) :
    ∃ n : Vector, dot4 n (rep x).val = 0 ∧ dot4 n (rep y).val = 0 ∧
      dot4 n (rep z).val ≠ 0 := by
  by_contra he
  apply h
  intro n hx hy
  exact Classical.byContradiction (fun hz => he ⟨(rep n).val,hx,hy,hz⟩)

private noncomputable def applyThree (a b c x : Vector) :=
  (dot4 a x,dot4 b x,dot4 c x)

set_option maxHeartbeats 2000000 in
private theorem expansion (a b c x y z : Vector) :
    d3 (applyThree a b c x) (applyThree a b c y) (applyThree a b c z) =
    dot4 (normal a b c) (normal x y z) := by
  simp only [applyThree,normal,d3,d2,dropX,dropY,dropB,dropA,dot4]
  grind

theorem no_lines {p : Fin 13 → Point} (h : General p) :
    noLines (fun i => (rep (p i)).val) := by
  intro i j k ne
  obtain ⟨a,aj,ak,ai⟩ := separate (h.2 j k i ⟨ne.2.2,Ne.symm ne.1,Ne.symm ne.2.1⟩)
  obtain ⟨b,bk,bi,bj⟩ := separate (h.2 k i j ⟨Ne.symm ne.2.1,Ne.symm ne.2.2,ne.1⟩)
  obtain ⟨c,ci,cj,ck⟩ := separate (h.2 i j k ne)
  intro hz
  have e := expansion a b c (rep (p i)).val (rep (p j)).val (rep (p k)).val
  rw [hz] at e
  simp only [d3,d2,applyThree,aj,ak,bk,bi,ci,cj] at e
  have zero (u : Vector) : dot4 u (0,0,0,0) = 0 := by simp [dot4]
  rw [zero] at e
  simp [ai,bj,ck] at e

theorem another (i j : Fin 13) : ∃ k : Fin 13, i ≠ k ∧ j ≠ k := by
  by_cases h : i = 0 ∨ j = 0
  · by_cases g : i = 1 ∨ j = 1
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  · exact ⟨0,by omega⟩

theorem nonzero {P : Fin 13 → Vector} (h : noLines P) (i : Fin 13) :
    P i ≠ (0,0,0,0) := by
  obtain ⟨j,hi,_⟩ := another i i
  obtain ⟨k,hk,hjk⟩ := another i j
  intro e
  apply h i j k ⟨hi,hk,hjk⟩
  rw [e]
  simp [normal,dropX,dropY,dropB,dropA,d3,d2]

theorem general {x : Fin 13 → Vector₀} (h : noLines (fun i => (x i).val)) :
    General (fun i => ray (x i)) := by
  refine ⟨?_,fun i j k hn => off_line _ _ _ (h i j k hn)⟩
  intro i j e
  by_contra ne
  obtain ⟨k,hik,hjk⟩ := another i j
  apply off_line (x i) (x k) (x j) (h i k j ⟨hik,ne,Ne.symm hjk⟩)
  intro n hi _
  change ray (x i) = ray (x j) at e
  rw [← e]
  exact hi

end Circles.RealProjective


namespace Circles.RealProjective
open Space ProjectiveCoordinates

noncomputable def size (p : Fin 13 → Point) (a : Plane) : ℕ :=
  (@Finset.filter _ (fun i => incident a (p i))
    (fun i => Classical.propDecidable (incident a (p i))) Finset.univ).card

/-- An actual family of m distinct projective planes, each passing through
exactly four of thirteen distinct projective points with no three collinear. -/
def Attainable (m : ℕ) : Prop :=
  ∃ (p : Fin 13 → Point) (a : Fin m → Plane),
    Function.Injective p ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ onLine (p i) (p j) (p k)) ∧
    Function.Injective a ∧ ∀ t, size p (a t) = 4

theorem size_eq (p : Fin 13 → Point) (a : Plane) :
    count (fun i => incident a (p i)) = size p a :=
  @card_filter 13 (fun i => incident a (p i)) (fun i => Classical.propDecidable (incident a (p i)))

/-- A plane containing an independent triple is the class of its cofactor
normal. The equation is up to scale, not equality of representative vectors. -/
theorem normal_ray {x y z : Vector} (ht : NoThree x y z) (n : Vector₀)
    (a : dot4 n.val x = 0) (b : dot4 n.val y = 0) (c : dot4 n.val z = 0) :
    ray ⟨normal x y z,ht⟩ = ray n := by
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp ht
  have hn : dot4 n.val w ≠ 0 := fun e => hw ((plane_iff ht n.property a b c w).mp e)
  have eq : smul4 (d4 x y z w) n.val = smul4 (dot4 n.val w) (normal x y z) := by
    rw [cofactor_identity,a,b,c]
    simp [smul4,sub4]
  have scaled := congrArg (smul4 (d4 x y z w)⁻¹) eq
  rw [smul_mul,smul_mul,inv_mul_cancel₀ hw,smul_one] at scaled
  apply Quotient.sound
  exact ⟨_,mul_ne_zero (inv_ne_zero hw) hn,scaled⟩

theorem unique_plane {p : Fin 13 → Point} (g : General p) {a b : Plane}
    (ha : size p a = 4) (e : ∀ i, incident a (p i) ↔ incident b (p i)) :
    a = b := by
  obtain ⟨q,hq,mem⟩ := support_four ((size_eq _ _).trans ha)
  have ht := no_lines g _ _ _ hq.1
  have h1 := (mem q.1).mpr (Or.inl rfl)
  have h2 := (mem q.2.1).mpr (Or.inr (Or.inl rfl))
  have h3 := (mem q.2.2.1).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have A := normal_ray ht (rep a) h1 h2 h3
  have B := normal_ray ht (rep b) ((e _).mp h1) ((e _).mp h2) ((e _).mp h3)
  rw [recover] at A B
  exact A.symm.trans B

theorem upper_of_vectors (bound : SpatialMaximum ℝ 55) {m : ℕ}
    (h : Attainable m) : m ≤ 55 := by
  obtain ⟨p,a,hp,hl,ha,h4⟩ := h
  have g : General p := ⟨hp,fun i j k d => hl i j k d.1 d.2.1 d.2.2⟩
  let P := fun i => (rep (p i)).val
  have lines : noLines P := no_lines g
  obtain ⟨n,s,H⟩ := enumerate P
  have total : n = planes P := (scores lines H.good H.sep H.full).1
  have names (t : Fin m) : ∃ j, ∀ u, s u j ↔ incident (a t) (p u) :=
    H.full _ ⟨(size_eq _ _).trans (h4 t), (rep (a t)).val, (rep (a t)).property,fun _ => Iff.rfl⟩
  let f (t : Fin m) := Classical.choose (names t)
  have hf (t : Fin m) : ∀ u, s u (f t) ↔ incident (a t) (p u) :=
    Classical.choose_spec (names t)
  have inj : Function.Injective f := by
    intro t u he
    apply ha
    apply unique_plane g (h4 t)
    intro j
    rw [← hf,← hf,he]
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_fin,total] at le
  have hi := bound.1 P lines
  rw [count715 _ lines] at hi
  exact Nat.le_trans le hi

theorem attain_of_vectors (bound : SpatialMaximum ℝ 55) : Attainable 55 := by
  obtain ⟨P,lines,h⟩ := bound.2
  rw [count715 _ lines] at h
  obtain ⟨m,s,H⟩ := enumerate P
  have hm : m = 55 := (scores lines H.good H.sep H.full).1.trans h
  subst m
  let x (i : Fin 13) : Vector₀ := ⟨P i,nonzero lines i⟩
  let p (i : Fin 13) := ray (x i)
  have g : General p := general (x:=x) lines
  have choose (t : Fin 55) : ∃ n : Vector₀, ∀ i, dot4 n.val (P i) = 0 ↔ s i t := by
    obtain ⟨n,hn,hv⟩ := (H.good t).2
    exact ⟨⟨n,hn⟩,hv⟩
  let a (t : Fin 55) := ray (Classical.choose (choose t))
  have eq (t : Fin 55) (i : Fin 13) : incident (a t) (p i) ↔ s i t :=
    (incidence _ _).trans (Classical.choose_spec (choose t) i)
  refine ⟨p,a,g.1,fun i j k h₁ h₂ h₃ => g.2 i j k ⟨h₁,h₂,h₃⟩,?_,?_⟩
  · intro t u he
    apply H.sep
    intro i
    rw [← eq,← eq,he]
  · intro t
    exact (size_eq _ _).symm.trans ((count_eq (eq t)).trans (H.good t).1)

theorem sharp_of_vectors (bound : SpatialMaximum ℝ 55) :
    IsGreatest {m : ℕ | Attainable m} 55 :=
  ⟨attain_of_vectors bound,fun _ h => upper_of_vectors bound h⟩

/-- The real projective three-space maximum, with distinct projective
points and distinct planes represented by their homogeneous classes. -/
theorem answer : IsGreatest {m : ℕ | Attainable m} 55 :=
  sharp_of_vectors (Circles.Proof.space completeReal)

end Circles.RealProjective

#print axioms Circles.RealProjective.incidence
#print axioms Circles.RealProjective.no_lines
#print axioms Circles.RealProjective.unique_plane
#print axioms Circles.RealProjective.answer
