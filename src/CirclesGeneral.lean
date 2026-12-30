import CirclesOrientation

/- Include straight lines by counting supports of *all* proper planes
   meeting the lifted set in exactly four points. -/
namespace Circles.General
open Inversion Coord Lift
variable {K : Type} [Coord K] {n m : Nat}

theorem dot_zero (x : Point K) : dot x zero = 0 := by
  unfold dot zero; simp only [mul_zero, add_zero]

theorem zero_scale (x : Point K) : scale 0 x = zero :=
  Prod.ext (zero_mul _) (zero_mul _)

theorem Q_ne {x : Point K} (hx : x ≠ zero) : Q x ≠ 0 := by
  intro he
  have h := anisotropic he
  exact hx (Prod.ext h.1 h.2)

theorem plus_zero (x : Point K) : plus zero x = x := Prod.ext (zero_add _) (zero_add _)

theorem diff_translate (x y a b : Point K) :
    diff (plus (diff x a) b) (plus (diff y a) b) = diff x y := by
  have h (x y a b : K) : (x-a+b) - (y-a+b) = x-y := by
    rw [sub_eq_iff, ← add_assoc,sub_sub_chain]
  exact Prod.ext (h _ _ _ _) (h _ _ _ _)

theorem general_det_iff {a b N : Point K} {k : K} (h : a ≠ b) (hn : N ≠ zero)
    (ha : dot a N = k) (hb : dot b N = k) (z : Point K) :
    _root_.Orchard.det a b z = 0 ↔ dot z N = k := by
  let f (x : Point K) := plus (diff x a) N
  let M := scale (inv (Q N)) N
  have line (x : Point K) : dot (f x) M = 1 ↔ dot x N = k := by
    unfold f M
    rw [dot_scale_right, dot_plus, dot_sub, ha]
    have e := inv_mul (Q_ne hn)
    constructor
    · intro he
      have hz := cancel_left (inv_ne_zero (Q_ne hn)) (he.trans e.symm)
      exact (sub_eq_zero_iff _ _).mp (add_cancel_right (hz.trans (zero_add _).symm))
    · intro he
      rw [he,sub_self,zero_add]
      exact e
  have ne : f a ≠ f b := by
    intro he
    have ht := diff_translate a b a N
    change diff (f a) (f b) = diff a b at ht
    rw [he, (diff_eq_zero_iff _ _).mpr rfl] at ht
    exact h ((diff_eq_zero_iff a b).mp ht.symm)
  have e := Orientation.line_det_iff ne ((line a).mpr ha) ((line b).mpr hb) (f z)
  rw [line] at e
  unfold _root_.Orchard.det f at e
  rw [diff_translate, diff_translate] at e
  exact e

def Proper (f : Space4 K) : Prop := f.1.1 ≠ zero ∨ f.1.2 ≠ 0

def projectedNormal (a : Point K) (f : Space4 K) : Point K :=
  diff f.1.1 (scale f.1.2 (plus a a))

def planeFromLine (a N : Point K) (k : K) : Space4 K :=
  let v := plus N (scale k (plus a a))
  ((v,k), dot a v - Q a * k)

theorem Q_change (p a : Point K) :
    Q p = Q (diff p a) + dot (diff p a) (plus a a) + Q a := by
  let u := diff p a
  have h : Q (plus u a) = Q u + dot u (plus a a) + Q a := by
    unfold Q
    rw [dot_plus, dot_plus_right, dot_plus_right a, dot_plus_right, dot_comm a u]
    rw [← add_assoc, add_assoc (dot u u)]
  rw [show plus u a = p from diff_add p a] at h
  exact h

theorem projected_contains {a : Point K} {f : Space4 K} (ha : contains f (lift a))
    {p : Point K} (h : p ≠ a) :
    contains f (lift p) ↔ dot (image a p) (projectedNormal a f) = f.1.2 := by
  change Q a * f.1.2 + 1 * f.2 = dot a f.1.1 at ha
  change Q p * f.1.2 + 1 * f.2 = dot p f.1.1 ↔ _
  have e : dot (image a p) (projectedNormal a f) = f.1.2 ↔
      dot (diff p a) (projectedNormal a f) = Q (diff p a) * f.1.2 := by
    constructor
    · intro he
      rw [← he, ← dot_scale, unscale_image h]
    · intro he
      unfold image invPt
      rw [dot_scale, he, Q, ← mul_assoc,inv_mul (sq_ne h),one_mul]
  rw [e]
  unfold projectedNormal
  rw [dot_sub_right, dot_scale_right, Lift.sub_eq_iff, dot_sub, Lift.sub_eq_iff,
      Q_change p a, add_mul, add_mul, add_assoc, ha, mul_comm f.1.2]
  exact eq_comm

theorem plane_from_line_through (a N : Point K) (k : K) :
    contains (planeFromLine a N k) (lift a) := by
  let v := plus N (scale k (plus a a))
  change Q a * k + 1 * (dot a v - Q a * k) = dot a v
  rw [one_mul,add_comm,sub_add_cancel]

theorem plane_from_line_normal (a N : Point K) (k : K) :
    projectedNormal a (planeFromLine a N k) = N :=
  Prod.ext (add_sub _ _) (add_sub _ _)

theorem normal_nonzero {a p : Point K} {f : Space4 K} (hf : Proper f)
    (ha : contains f (lift a)) (hp : contains f (lift p)) (hne : p ≠ a) :
    projectedNormal a f ≠ zero := by
  intro e
  have hk := (projected_contains ha hne).mp hp
  rw [e,dot_zero] at hk
  unfold projectedNormal at e
  rw [← hk,zero_scale] at e
  exact hf.elim (fun h => h ((diff_eq_zero_iff _ _).mp e)) (fun h => h hk.symm)

theorem plane_from_line_proper (a : Point K) {N : Point K} (hn : N ≠ zero) (k : K) :
    Proper (planeFromLine a N k) := by
  by_cases h : k = 0
  · left
    change plus N (scale k (plus a a)) ≠ zero
    rw [h,zero_scale]
    exact fun he => hn ((Prod.ext (add_zero _) (add_zero _)).symm.trans he)
  · exact Or.inr h

theorem of_positive {p : Fin n → Prop} (h : 0 < count p) : ∃ i, p i := by
  apply Classical.byContradiction
  intro he
  have hz := count_empty p (fun i hi => he ⟨i,hi⟩)
  omega

theorem of_two {p : Fin n → Prop} (h : 2 ≤ count p) : ∃ i j, p i ∧ p j ∧ i ≠ j := by
  obtain ⟨i,hi⟩ := of_positive (p := p) (by omega)
  have hc := count_erase p i hi
  obtain ⟨j,hj⟩ := of_positive (p := fun j => j ≠ i ∧ p j) (by omega)
  exact ⟨i,j,hi,hj.2,Ne.symm hj.1⟩

def Support (x : Fin n → Point K) (u : Fin n → Prop) : Prop :=
  count u = 4 ∧ ∃ f : Space4 K, Proper f ∧ ∀ i, u i ↔ contains f (lift (x i))

structure Family (x : Fin n → Point K) (r : Fin n → Fin m → Prop) : Prop where
  distinct : Distinct x
  support : ∀ j, Support x (fun i => r i j)
  separate : ∀ j l, (∀ i, r i j ↔ r i l) → j = l

def Full (x : Fin n → Point K) (r : Fin n → Fin m → Prop) : Prop :=
  ∀ u : Fin n → Prop, Support x u → ∃ j, ∀ i, r i j ↔ u i

theorem from_circles {x : Fin n → Point K} {c : Fin m → Circle K} (h : Valid x c) :
    Family x (fun i j => On (x i) (c j)) := by
  refine ⟨h.1,fun j => ⟨(h.2.2 j).2,plane (c j),Or.inr (plane_nonzero _),
    fun i => Lift.on_iff (x i) (c j)⟩,?_⟩
  intro j l he
  obtain ⟨a,ha⟩ := of_positive (p := fun i => On (x i) (c j)) (by rw [(h.2.2 j).2]; decide)
  have hb := (he a).mp ha
  obtain ⟨hx,hn,ht⟩ := anchor_inversion h a
  let r (i : Fin n) := i ≠ a ∧ dot (image (x a) (x i)) (normal (x a) (c j)) = 1
  obtain ⟨i,k,hi,hk,heq⟩ := of_two (p := r) (by rw [show count r = 3 from ht j ha]; decide)
  have transfer (i : Fin n) (hi : r i) :
      dot (image (x a) (x i)) (normal (x a) (c l)) = 1 := by
    have ne : x i ≠ x a := fun e => hi.1 (h.1 _ _ e)
    exact (circle_to_line ne hb).mp ((he i).mp ((circle_to_line ne ha).mpr hi.2))
  exact hn j l ha hb (line_unique (fun e => heq (hx i k hi.1 hk.1 e))
    hi.2 hk.2 (transfer i hi) (transfer k hk))

#print axioms from_circles
#print axioms projected_contains
end Circles.General

namespace Circles.General
open Inversion Coord Lift Classify.Twelve
variable {K : Type} [Coord K] {n m : Nat}
variable {x : Fin n → Point K} {r : Fin n → Fin m → Prop}

def chart (x : Fin n → Point K) (a i : Fin n) := image (x a) (x i)
noncomputable def val (r : Fin n → Fin m → Prop) (a : Fin n) := count (r a)

theorem Family.chart_inj (h : Family x r) (a : Fin n) :
    UniqueOn (chart x a) (fun i => i ≠ a) := by
  intro i k hi hk e
  exact h.distinct i k (image_inj (fun he => hi (h.distinct i a he))
    (fun he => hk (h.distinct k a he)) e)

theorem Family.three (h : Family x r) (a : Fin n) (j : Fin m) (hj : r a j) :
    count (fun i => i ≠ a ∧ r i j) = 3 := by
  have ht := count_erase (fun i => r i j) a hj
  rw [(h.support j).1] at ht
  exact Nat.add_right_cancel (m := 1) ht

theorem Family.line (h : Family x r) (a : Fin n) (j : Fin m) (hj : r a j) :
    ∃ (N : Point K) (k : K), N ≠ zero ∧
      ∀ i, i ≠ a → (r i j ↔ dot (chart x a i) N = k) := by
  obtain ⟨_,f,hf,he⟩ := h.support j
  have h₁ := (he a).mp hj
  obtain ⟨b,hb⟩ := of_positive (p := fun i => i ≠ a ∧ r i j) (by rw [h.three a j hj]; decide)
  refine ⟨projectedNormal (x a) f,f.1.2,?_,?_⟩
  · exact normal_nonzero hf h₁ ((he b).mp hb.2) (fun e => hb.1 (h.distinct _ _ e))
  · intro i hi
    exact (he i).trans (projected_contains h₁ (fun e => hi (h.distinct _ _ e)))

theorem Family.det (h : Family x r) {a i k : Fin n} {j : Fin m}
    (hi : i ≠ a) (hk : k ≠ a) (hik : i ≠ k) (ha : r a j) (hij : r i j) (hkj : r k j)
    (b : Fin n) (hb : b ≠ a) :
    _root_.Orchard.det (chart x a i) (chart x a k) (chart x a b) = 0 ↔ r b j := by
  obtain ⟨N,t,hn,he⟩ := h.line a j ha
  exact (general_det_iff (fun e => hik (h.chart_inj a _ _ hi hk e)) hn
    ((he i hi).mp hij) ((he k hk).mp hkj) _).trans (he b hb).symm

theorem Family.system {x : Fin 13 → Point K} {r : Fin 13 → Fin m → Prop}
    (h : Family x r) (a : Fin 13) : TripleSystem (fun i => i ≠ a) (r a) r := by
  have hp := count_except a
  refine ⟨by omega, h.three a,?_⟩
  intro i k j l hi hk hik hj hl hij hkj hil hkl
  apply h.separate
  intro b
  by_cases hb : b = a
  · subst b; exact ⟨fun _ => hl,fun _ => hj⟩
  · exact (h.det hi hk hik hj hij hkj b hb).symm.trans (h.det hi hk hik hl hil hkl b hb)

/-- Every projected line with exactly three marked points, even a line through
    the origin of the inverted chart, is included in a full family. -/
theorem Full.contains_line (h : Full x r) (hd : Distinct x) (a : Fin n)
    (N : Point K) (k : K) (hn : N ≠ zero)
    (ht : count (fun i => i ≠ a ∧ dot (chart x a i) N = k) = 3) :
    ∃ j, r a j ∧ ∀ i, i ≠ a → (r i j ↔ dot (chart x a i) N = k) := by
  let f := planeFromLine (x a) N k
  let u (i : Fin n) := contains f (lift (x i))
  have ha : u a := plane_from_line_through _ _ _
  have he (i : Fin n) (hi : i ≠ a) : u i ↔ dot (chart x a i) N = k := by
    have hh := projected_contains (f := f) (a := x a) ha
      (p := x i) (fun e => hi (hd i a e))
    unfold f at hh
    rw [plane_from_line_normal] at hh
    exact hh
  have hc := count_erase u a ha
  have hi : count (fun i => i ≠ a ∧ u i) = 3 := by
    apply Eq.trans _ ht
    exact count_eq fun i => ⟨fun v => ⟨v.1,(he i v.1).mp v.2⟩,
      fun v => ⟨v.1,(he i v.1).mpr v.2⟩⟩
  rw [hi] at hc
  obtain ⟨j,hj⟩ := h u ⟨hc.symm,f,plane_from_line_proper _ hn _,fun _ => Iff.rfl⟩
  exact ⟨j,(hj a).mpr ha,fun i h => (hj i).trans (he i h)⟩

variable {X : Fin 13 → Point K} {R : Fin 13 → Fin m → Prop}

theorem Family.encoded (h : Family X R) (a : Fin 13) :
    ∃ (e : Orientation.Label (fun i => i ≠ a)) (T : List Triple),
      Packing T ∧ T.length = val R a ∧ Distinct (fun i => chart X a (e.index i)) ∧
      _root_.Orchard.Realizes (fun i => chart X a (e.index i)) T ∧
      (∀ j, R a j → ∃ t ∈ T, ∀ i, R (e.index i) j ↔ Orientation.marked t i) := by
  have sys := h.system a
  obtain ⟨e⟩ := Orientation.label_exists sys.size
  obtain ⟨T,hT,hl,hr,hs⟩ := Orientation.table sys e
  have hd : Distinct (fun i => chart X a (e.index i)) :=
    fun i j he => e.inj _ _ (h.chart_inj a _ _ (e.mem i) (e.mem j) he)
  refine ⟨e,T,hT,hl,hd,?_,hs⟩
  intro u v w huv i
  have helper (u v w : V) (hh : (u,v,w) ∈ T) :
      u ≠ v ∧ ∃ j, R a j ∧ ∀ i, R (e.index i) j ↔ i = u ∨ i = v ∨ i = w := by
    obtain ⟨j,hj,he⟩ := hr _ hh
    exact ⟨Fin.ne_of_lt ((mem_blocks _ _ _).mp (hT.1 hh)).1,j,hj,he⟩
  rcases huv with hu | hv
  · obtain ⟨hne,j,hj,he⟩ := helper u v w hu
    exact (h.det (e.mem u) (e.mem v) (fun he => hne (e.inj _ _ he))
      hj ((he u).mpr (Or.inl rfl)) ((he v).mpr (Or.inr (Or.inl rfl))) _ (e.mem i)).trans (he i)
  · obtain ⟨hne,j,hj,he⟩ := helper v u w hv
    apply (h.det (e.mem u) (e.mem v) (fun he => hne (e.inj _ _ he.symm))
      hj ((he u).mpr (Or.inr (Or.inl rfl))) ((he v).mpr (Or.inl rfl)) _ (e.mem i)).trans
    rw [he,or_left_comm]

theorem Family.bound20 (h : Family X R) (a : Fin 13) : val R a ≤ 20 :=
  (h.system a).lines_le_twenty

theorem Family.bound19 (h : Family X R) (sign : _root_.Orchard.Sign K)
    (cover : _root_.Orchard.Covers20) (a : Fin 13) : val R a ≤ 19 := by
  obtain ⟨e,T,hT,hl,hd,hr,_⟩ := h.encoded a
  have hn : T.length ≠ 20 := fun he => _root_.Orchard.classified cover T hT he K sign _ hd hr
  have hb := h.bound20 a
  omega

theorem Family.double_count (h : Family x r) : sum (val r) = 4 * m := by
  unfold val
  rw [sum_count_swap r]
  exact (sum_eq (g := fun _ => 4) (fun j => (h.support j).1)).trans (sum_const m 4)

theorem Family.bound65 (h : Family X R) : m ≤ 65 := by
  have hb := sum_mono (g := fun _ => 20) h.bound20
  rw [h.double_count,sum_const] at hb
  omega

theorem Family.bound61 (h : Family X R) (sign : _root_.Orchard.Sign K)
    (cover : _root_.Orchard.Covers20) : m ≤ 61 := by
  have hb := sum_mono (g := fun _ => 19) (h.bound19 sign cover)
  rw [h.double_count,sum_const] at hb
  omega

#print axioms Full.contains_line
#print axioms Family.encoded
#print axioms Family.bound65
#print axioms Family.bound61
end Circles.General
