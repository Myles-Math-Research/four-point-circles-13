import CirclesModel

/- Algebraic circle inversion in coordinates. -/
namespace Circles.Inversion
open Coord
variable {K : Type} [Coord K]

theorem zero_add (a : K) : 0 + a = a := by rw [add_comm, add_zero]

theorem add_cancel_right {a b c : K} (h : a + c = b + c) : a = b := by
  have e := congrArg (fun x => x + (0 - c)) h
  change a + c + (0 - c) = b + c + (0 - c) at e
  rw [add_assoc, add_assoc, add_comm c, sub_add_cancel, add_zero, add_zero] at e
  exact e

theorem add_cancel_left {a b c : K} (h : c + a = c + b) : a = b := by
  rw [add_comm c, add_comm c] at h
  exact add_cancel_right h

theorem add_sub (a b : K) : (a + b) - b = a :=
  add_cancel_right (sub_add_cancel (a + b) b)

theorem sub_self (a : K) : a - a = 0 :=
  add_cancel_right ((sub_add_cancel a a).trans (zero_add a).symm)

theorem sub_eq_zero_iff (a b : K) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have e := sub_add_cancel a b
    rw [h, zero_add] at e
    exact e.symm
  · intro h; rw [h, sub_self]

theorem sub_sub_chain (a b c : K) : (a - b) + (b - c) = a - c := by
  apply add_cancel_right (c := c)
  rw [add_assoc, sub_add_cancel, sub_add_cancel, sub_add_cancel]

theorem one_mul (a : K) : 1 * a = a := by rw [mul_comm, mul_one]

theorem mul_zero (a : K) : a * 0 = 0 := by
  apply add_cancel_right (c := a * 0)
  rw [← mul_add, add_zero, zero_add]

theorem zero_mul (a : K) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem add_mul (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c, mul_comm c]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  apply add_cancel_right (c := a * c)
  rw [← mul_add, sub_add_cancel, sub_add_cancel]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c, mul_comm c]

theorem inv_mul {a : K} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv ha]

theorem cancel_left {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have e := congrArg (fun x => inv a * x) h
  change inv a * (a * b) = inv a * (a * c) at e
  rw [← mul_assoc, ← mul_assoc, inv_mul ha, one_mul, one_mul] at e
  exact e

theorem cancel_right {a b c : K} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  rw [mul_comm, mul_comm c] at h
  exact cancel_left ha h

theorem inv_ne_zero {a : K} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro e
  have h := mul_inv ha
  rw [e, mul_zero] at h
  exact one_ne_zero h.symm

theorem inv_inv {a : K} (ha : a ≠ 0) : inv (inv a) = a :=
  cancel_left (inv_ne_zero ha) ((mul_inv (inv_ne_zero ha)).trans (inv_mul ha).symm)

theorem two_ne_zero : (1 : K) + 1 ≠ 0 := by
  intro e
  have h : (1 : K) * 1 + 1 * 1 = 0 := by rw [mul_one, e]
  exact one_ne_zero (anisotropic h).1

theorem double_cancel {a b : K} (e : a + a = b + b) : a = b := by
  apply cancel_left two_ne_zero
  rw [add_mul, add_mul, one_mul, one_mul, e]

def zero : Point K := (0, 0)
def plus (v w : Point K) : Point K := (v.1 + w.1, v.2 + w.2)
def scale (a : K) (v : Point K) : Point K := (a * v.1, a * v.2)
def invPt (v : Point K) : Point K := scale (inv (dot v v)) v
def image (a p : Point K) : Point K := invPt (diff p a)
def normal (a : Point K) (c : Circle K) : Point K :=
  plus (diff c.center a) (diff c.center a)

theorem dot_comm (p q : Point K) : dot p q = dot q p := by
  unfold dot; rw [mul_comm p.1, mul_comm p.2]

theorem dot_plus (p q r : Point K) : dot (plus p q) r = dot p r + dot q r := by
  change (p.1 + q.1) * r.1 + (p.2 + q.2) * r.2 =
    p.1 * r.1 + p.2 * r.2 + (q.1 * r.1 + q.2 * r.2)
  rw [add_mul, add_mul, add_assoc, add_assoc, ← add_assoc (q.1 * r.1),
      add_comm (q.1 * r.1) (p.2 * r.2), add_assoc]

theorem dot_plus_right (p q r : Point K) : dot p (plus q r) = dot p q + dot p r := by
  rw [dot_comm, dot_plus, dot_comm q, dot_comm r]

theorem dot_scale (a : K) (p q : Point K) : dot (scale a p) q = a * dot p q := by
  change a * p.1 * q.1 + a * p.2 * q.2 = a * (p.1 * q.1 + p.2 * q.2)
  rw [mul_assoc, mul_assoc, mul_add]

theorem dot_scale_right (a : K) (p q : Point K) : dot p (scale a q) = a * dot p q := by
  rw [dot_comm, dot_scale, dot_comm q]

theorem scale_scale (a b : K) (p : Point K) : scale a (scale b p) = scale (a * b) p := by
  exact Prod.ext (mul_assoc a b p.1).symm (mul_assoc a b p.2).symm

theorem scale_one (p : Point K) : scale 1 p = p :=
  Prod.ext (one_mul p.1) (one_mul p.2)

theorem diff_chain (p q r : Point K) : plus (diff p q) (diff q r) = diff p r :=
  Prod.ext (sub_sub_chain p.1 q.1 r.1) (sub_sub_chain p.2 q.2 r.2)

theorem diff_add (p q : Point K) : plus (diff p q) q = p :=
  Prod.ext (sub_add_cancel p.1 q.1) (sub_add_cancel p.2 q.2)

theorem diff_inj {p q a : Point K} (e : diff p a = diff q a) : p = q := by
  rw [← diff_add p a, e, diff_add]

theorem sq_ne {p q : Point K} (e : p ≠ q) : dot (diff p q) (diff p q) ≠ 0 := by
  intro h
  have hs := anisotropic h
  exact e (Prod.ext ((sub_eq_zero_iff _ _).mp hs.1) ((sub_eq_zero_iff _ _).mp hs.2))

theorem invPt_invPt {v : Point K} (h : dot v v ≠ 0) : invPt (invPt v) = v := by
  unfold invPt
  rw [dot_scale, dot_scale_right, inv_mul h, mul_one, inv_inv h,
      scale_scale, mul_inv h, scale_one]

theorem image_inj {a p q : Point K} (hp : p ≠ a) (hq : q ≠ a)
    (e : image a p = image a q) : p = q := by
  have h := congrArg invPt e
  unfold image at h
  rw [invPt_invPt (sq_ne hp), invPt_invPt (sq_ne hq)] at h
  exact diff_inj h

theorem normal_inj {a : Point K} {c d : Circle K}
    (hc : On a c) (hd : On a d) (e : normal a c = normal a d) : c = d := by
  have eu : diff c.center a = diff d.center a :=
    Prod.ext (double_cancel (congrArg Prod.fst e)) (double_cancel (congrArg Prod.snd e))
  have ec := diff_inj eu
  unfold On at hc hd
  rw [ec] at hc
  have er := hc.symm.trans hd
  cases c
  cases d
  cases ec
  cases er
  rfl

theorem sq_rev (p q : Point K) : dot (diff p q) (diff p q) = dot (diff q p) (diff q p) := by
  have sq (a b : K) : (a - b) * (a - b) = (b - a) * (b - a) := by
    have t : (a - b) + (b - a) = 0 := (sub_sub_chain a b a).trans (sub_self a)
    have left := mul_add (a - b) (a - b) (b - a)
    have right := add_mul (a - b) (b - a) (b - a)
    rw [t, mul_zero] at left
    rw [t, zero_mul, add_comm] at right
    exact add_cancel_right (left.symm.trans right)
  unfold dot diff
  rw [sq p.1 q.1, sq p.2 q.2]

theorem polarization (p u : Point K) :
    dot p p = dot u u ↔ dot (plus p u) (plus p u) = dot (plus p u) (plus u u) := by
  rw [dot_plus_right, dot_plus_right, dot_plus p u p, dot_plus p u u,
      dot_comm u p]
  constructor
  · intro e; rw [e, add_comm (dot u u) (dot p u)]
  · intro e
    have t := add_cancel_right e
    rw [add_comm (dot p u)] at t
    exact add_cancel_right t

/-- Exact incidence in both directions, away from the inverted point.
    No assumption on collinearities or on other points of the circle is used. -/
theorem circle_to_line {p a : Point K} {c : Circle K} (hp : p ≠ a) (hc : On a c) :
    On p c ↔ dot (image a p) (normal a c) = 1 := by
  have h : dot (diff p a) (diff p a) ≠ 0 := sq_ne hp
  unfold On at hc ⊢
  unfold normal image invPt
  rw [← hc, sq_rev a, polarization, diff_chain, dot_scale]
  constructor
  · intro e; rw [← e, inv_mul h]
  · intro e
    exact cancel_left (inv_ne_zero h) ((inv_mul h).trans e.symm)

#print axioms circle_to_line
#print axioms normal_inj
#print axioms image_inj
end Circles.Inversion
