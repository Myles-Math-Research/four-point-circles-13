import CirclesOrchard

/- Paraboloid lifting, projection along a lifted anchor,
   and the distinction between proper circles and ordinary lines. -/
namespace Circles.Lift
open Coord Inversion
variable {K : Type} [Coord K]

abbrev Plane3 (K : Type) := Point K × K
abbrev Space4 (K : Type) := Plane3 K × K

def Q (p : Point K) : K := dot p p
def lift (p : Point K) : Space4 K := ((p,Q p),1)
def plane (c : Circle K) : Space4 K :=
  ((plus c.center c.center,1),Q c.center - c.rsq)

def contains (f z : Space4 K) : Prop :=
  z.1.2 * f.1.2 + z.2 * f.2 = dot z.1.1 f.1.1

def inPlane (X : Point K → Prop) : Prop :=
  ∃ f : Space4 K, (f.1.1 ≠ zero ∨ f.1.2 ≠ 0 ∨ f.2 ≠ 0) ∧ ∀ p, X p → contains f (lift p)

def add3 (v w : Plane3 K) : Plane3 K := (plus v.1 w.1, v.2 + w.2)
def mul3 (t : K) (v : Plane3 K) : Plane3 K := (scale t v.1, t * v.2)
def add4 (v w : Space4 K) : Space4 K := (add3 v.1 w.1, v.2 + w.2)
def mul4 (t : K) (v : Space4 K) : Space4 K := (mul3 t v.1, t * v.2)

/-- Homogeneous coordinates for projection from lift a. -/
def project (a : Point K) (z : Space4 K) : Plane3 K :=
  (diff z.1.1 (scale z.2 a), z.1.2 + z.2 * Q a - dot z.1.1 (plus a a))

theorem sub_eq_iff (x y z : K) : x - y = z ↔ x = z + y := by
  constructor
  · intro e; rw [← e, sub_add_cancel]
  · intro e; rw [e, add_sub]

theorem add_sub_pair (a b c d : K) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_iff, add_assoc, add_comm c d, ← add_assoc (b-d), sub_add_cancel,
    add_comm b c, ← add_assoc, sub_add_cancel]

theorem add_shuffle (a b c d : K) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, add_assoc, ← add_assoc b, add_comm b c, add_assoc c]

theorem sum_sub (a b c : K) : a + (b - c) = a + b - c := by
  apply add_cancel_right (c := c)
  rw [add_assoc, sub_add_cancel, sub_add_cancel]

theorem scale_plus (t : K) (p q : Point K) :
    scale t (plus p q) = plus (scale t p) (scale t q) :=
  Prod.ext (mul_add t p.1 q.1) (mul_add t p.2 q.2)

theorem scale_sum (s t : K) (p : Point K) :
    scale (s + t) p = plus (scale s p) (scale t p) :=
  Prod.ext (add_mul s t p.1) (add_mul s t p.2)

theorem scale_diff (t : K) (p q : Point K) :
    scale t (diff p q) = diff (scale t p) (scale t q) :=
  Prod.ext (mul_sub t p.1 q.1) (mul_sub t p.2 q.2)

theorem diff_plus (p q r s : Point K) :
    diff (plus p q) (plus r s) = plus (diff p r) (diff q s) :=
  Prod.ext (add_sub_pair p.1 q.1 r.1 s.1) (add_sub_pair p.2 q.2 r.2 s.2)

theorem diff_eq_zero_iff (p q : Point K) : diff p q = zero ↔ p = q := by
  constructor
  · intro e
    exact Prod.ext ((sub_eq_zero_iff _ _).mp (congrArg Prod.fst e))
      ((sub_eq_zero_iff _ _).mp (congrArg Prod.snd e))
  · intro e; subst q; exact Prod.ext (sub_self p.1) (sub_self p.2)

theorem dot_sub (p q r : Point K) : dot (diff p q) r = dot p r - dot q r := by
  apply Eq.symm
  rw [sub_eq_iff, ← dot_plus, diff_add]

theorem dot_sub_right (p q r : Point K) : dot p (diff q r) = dot p q - dot p r := by
  rw [dot_comm, dot_sub, dot_comm q, dot_comm r]

theorem Q_diff (p a : Point K) : Q (diff p a) = Q p + Q a - dot p (plus a a) := by
  unfold Q
  rw [dot_sub, dot_sub_right, dot_sub_right, dot_comm a p, dot_plus_right]
  apply Eq.symm
  rw [sub_eq_iff]
  have h (x y z : K) : (x - y - (y - z)) + (y + y) = x + z := by
    rw [← add_assoc]
    have e : (x - y - (y - z)) + y = (x - y) + z := by
      apply add_cancel_right (c := y - z)
      rw [add_assoc, add_comm y, ← add_assoc, sub_add_cancel,
          add_assoc, add_comm z, sub_add_cancel, sub_add_cancel, sub_add_cancel]
    rw [e, add_assoc, add_comm z, ← add_assoc, sub_add_cancel]
  exact (h _ _ _).symm

theorem on_iff (p : Point K) (c : Circle K) : On p c ↔ contains (plane c) (lift p) := by
  change Q (diff p c.center) = c.rsq ↔
    Q p * 1 + 1 * (Q c.center - c.rsq) = dot p (plus c.center c.center)
  rw [Q_diff, mul_one, one_mul, sum_sub, sub_eq_iff, sub_eq_iff,
      add_comm c.rsq]

theorem plane_nonzero (c : Circle K) : (plane c).1.2 ≠ 0 := one_ne_zero

/-- Every four-point circle yields a hyperplane with coefficient of Q equal to one. -/
theorem circle_coplanar {c : Circle K} : inPlane (fun p => On p c) :=
  ⟨plane c, Or.inr (Or.inl (plane_nonzero c)), fun p hp => (on_iff p c).mp hp⟩

/-- The affine chart with nonzero quadratic coefficient recovers a unique center. -/
def circleOf (f : Space4 K) : Circle K :=
  let a := scale (inv (1+1)) (scale (inv f.1.2) f.1.1)
  ⟨a, Q a - inv f.1.2 * f.2⟩

theorem double_half (p : Point K) :
    plus (scale (inv (1+1)) p) (scale (inv (1+1)) p) = p := by
  rw [← scale_sum]
  have h : (inv (1+1) : K) + inv (1+1) = 1 := by
    have e := mul_inv (K := K) two_ne_zero
    rw [add_mul, one_mul] at e
    exact e
  rw [h, scale_one]

theorem sub_sub (a b : K) : a - (a - b) = b := by
  rw [sub_eq_iff, add_comm, sub_add_cancel]

theorem contains_iff {f : Space4 K} (h : f.1.2 ≠ 0) (p : Point K) :
    contains f (lift p) ↔ On p (circleOf f) := by
  rw [on_iff]
  unfold circleOf
  change Q p * f.1.2 + 1 * f.2 = dot p f.1.1 ↔
    Q p * 1 + 1 * (_ - (_ - inv f.1.2 * f.2)) =
      dot p (plus (scale (inv (1+1)) (scale (inv f.1.2) f.1.1))
        (scale (inv (1+1)) (scale (inv f.1.2) f.1.1)))
  rw [one_mul, mul_one, one_mul, sub_sub, double_half, dot_scale_right]
  have eq : inv f.1.2 * (Q p * f.1.2 + f.2) = Q p + inv f.1.2 * f.2 := by
    rw [mul_add, mul_comm (Q p), ← mul_assoc, inv_mul h, one_mul]
  rw [← eq]
  exact ⟨congrArg _,cancel_left (inv_ne_zero h)⟩

theorem two_points_positive {c : Circle K} {p q : Point K}
    (hp : On p c) (hq : On q c) (e : p ≠ q) : c.rsq ≠ 0 := by
  intro h
  have eq (u : Point K) (hu : On u c) : u = c.center :=
    Classical.byContradiction (fun hne => sq_ne hne (hu.trans h))
  exact e ((eq p hp).trans (eq q hq).symm)

/-- Vertical planes are exactly the exceptional straight-line case. -/
theorem line_case {f : Space4 K} (h : f.1.2 = 0) (p : Point K) :
    contains f (lift p) ↔ f.2 = dot p f.1.1 := by
  change Q p * f.1.2 + 1 * f.2 = dot p f.1.1 ↔ _
  rw [h, mul_zero, zero_add, one_mul]

theorem project_add (a : Point K) (z w : Space4 K) :
    project a (add4 z w) = add3 (project a z) (project a w) := by
  apply Prod.ext
  · exact (congrArg (diff (plus z.1.1 w.1.1)) (scale_sum z.2 w.2 a)).trans
      (diff_plus _ _ _ _)
  · change z.1.2 + w.1.2 + (z.2 + w.2) * Q a - dot (plus z.1.1 w.1.1) (plus a a) =
      (z.1.2 + z.2 * Q a - dot z.1.1 (plus a a)) + (w.1.2 + w.2 * Q a - dot w.1.1 (plus a a))
    rw [add_mul, dot_plus, add_shuffle, add_sub_pair]

theorem project_scale (a : Point K) (t : K) (z : Space4 K) :
    project a (mul4 t z) = mul3 t (project a z) := by
  apply Prod.ext
  · change diff (scale t z.1.1) (scale (t * z.2) a) =
      scale t (diff z.1.1 (scale z.2 a))
    rw [scale_diff, scale_scale]
  · change t * z.1.2 + t * z.2 * Q a - dot (scale t z.1.1) (plus a a) =
      t * (z.1.2 + z.2 * Q a - dot z.1.1 (plus a a))
    rw [dot_scale, mul_sub, mul_add, mul_assoc]

theorem project_lift (a p : Point K) : project a (lift p) = (diff p a, Q (diff p a)) := by
  change (diff p (scale 1 a), Q p + 1 * Q a - dot p (plus a a)) = _
  rw [scale_one, one_mul, Q_diff]

theorem project_center (a : Point K) : project a (lift a) = (zero,0) := by
  rw [project_lift, (diff_eq_zero_iff _ _).mpr rfl]
  unfold Q dot zero
  simp only [mul_zero, add_zero]

theorem project_kernel (a : Point K) (z : Space4 K) :
    project a z = (zero,0) ↔ z = mul4 z.2 (lift a) := by
  constructor
  · intro h
    have hv : z.1.1 = scale z.2 a :=
      (diff_eq_zero_iff _ _).mp (congrArg Prod.fst h)
    have he : z.1.2 + z.2 * Q a = dot z.1.1 (plus a a) :=
      (sub_eq_zero_iff _ _).mp (congrArg Prod.snd h)
    rw [hv, dot_scale, dot_plus_right, mul_add] at he
    exact Prod.ext (Prod.ext hv (add_cancel_right he)) (mul_one z.2).symm
  · intro h
    calc
      _ = project a (mul4 z.2 (lift a)) := congrArg (project a) h
      _ = (zero,0) := by
        rw [project_scale, project_center]
        unfold mul3 scale zero
        simp only [mul_zero]

theorem project_image {a p : Point K} (h : p ≠ a) :
    project a (lift p) = mul3 (Q (diff p a)) (image a p,1) := by
  rw [project_lift]
  apply Prod.ext
  · change diff p a = scale (dot (diff p a) (diff p a)) (scale _ (diff p a))
    rw [scale_scale, mul_inv (sq_ne h), scale_one]
  · exact (mul_one (Q (diff p a))).symm

#print axioms on_iff
#print axioms contains_iff
#print axioms project_kernel
#print axioms project_image
end Circles.Lift
