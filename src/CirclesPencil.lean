import CirclesLift

/- Direction pencils shared by two projections of the same lifted point set. -/
namespace Circles.Lift
open Coord Inversion
variable {K : Type} [Coord K]

theorem plane_injective {c d : Circle K} {t : K} (h : plane c = mul4 t (plane d)) : c = d := by
  have e : (1 : K) = t * 1 := congrArg (fun z : Space4 K => z.1.2) h
  rw [mul_one] at e
  subst t
  have hc : plus c.center c.center = scale 1 (plus d.center d.center) :=
    congrArg (fun z : Space4 K => z.1.1) h
  rw [scale_one] at hc
  have eq : c.center = d.center :=
    Prod.ext (double_cancel (congrArg Prod.fst hc)) (double_cancel (congrArg Prod.snd hc))
  have er : Q c.center - c.rsq = 1 * (Q d.center - d.rsq) := congrArg Prod.snd h
  rw [one_mul, eq] at er
  have r : c.rsq = d.rsq := by rw [← sub_sub (Q d.center) c.rsq, er, sub_sub]
  cases c; cases d; cases eq; cases r; rfl

theorem scale_zero (t : K) : scale t zero = zero :=
  Prod.ext (mul_zero t) (mul_zero t)

theorem scale_cancel {t : K} (ht : t ≠ 0) {p q : Point K} (h : scale t p = scale t q) : p = q :=
  Prod.ext (cancel_left ht (congrArg Prod.fst h)) (cancel_left ht (congrArg Prod.snd h))

theorem projective_image_inj {p q a : Point K} (hp : p ≠ a) (hq : q ≠ a) {t : K}
    (h : project a (lift p) = mul3 t (project a (lift q))) : p = q := by
  rw [project_image hp, project_image hq] at h
  have e : Q (diff p a) * 1 = t * (Q (diff q a) * 1) := congrArg Prod.snd h
  rw [mul_one, mul_one] at e
  have v : scale (Q (diff p a)) (image a p) =
      scale t (scale (Q (diff q a)) (image a q)) := congrArg Prod.fst h
  rw [scale_scale, ← e] at v
  exact image_inj hp hq (scale_cancel (sq_ne hp) v)

/-- No three distinct lifted points lie on a projective line. -/
theorem no_three {a b p : Point K} (hp : p ≠ a) (hb : b ≠ a) (e : p ≠ b)
    (s t : K) : lift p ≠ add4 (mul4 s (lift a)) (mul4 t (lift b)) := by
  intro h
  have v := congrArg (project a) h
  rw [project_add, project_scale, project_scale, project_center] at v
  have hz (y : Plane3 K) : add3 (mul3 s (zero,0)) y = y := by
    change (plus (scale s zero) y.1,s * 0 + y.2) = y
    rw [scale_zero, mul_zero, zero_add]
    exact Prod.ext (Prod.ext (zero_add _) (zero_add _)) rfl
  rw [hz] at v
  exact e (projective_image_inj hp hb v)

def cross (u v : Point K) : K := u.1 * v.2 - u.2 * v.1
def frame (d z : Point K) : Point K := (cross d z, dot d z)
def reverse (z : Point K) : Point K := (z.1,0 - z.2)
def undo (d v : Point K) : Point K :=
  (d.1 * v.2 - d.2 * v.1, d.2 * v.2 + d.1 * v.1)

theorem cross_self (d : Point K) : cross d d = 0 := by
  unfold cross; rw [mul_comm, sub_self]

theorem cross_plus (d v w : Point K) :
    cross d (plus v w) = cross d v + cross d w := by
  unfold cross plus
  simp only [mul_add, add_sub_pair]

theorem cross_scale (d v : Point K) (t : K) : cross d (scale t v) = t * cross d v := by
  change d.1 * (t * v.2) - d.2 * (t * v.1) = t * (d.1 * v.2 - d.2 * v.1)
  rw [mul_sub, ← mul_assoc, ← mul_assoc d.2, mul_comm d.1 t, mul_comm d.2 t,
    mul_assoc, mul_assoc]

theorem frame_add (d v w : Point K) :
    frame d (plus v w) = plus (frame d v) (frame d w) :=
  Prod.ext (cross_plus d v w) (dot_plus_right d v w)

theorem frame_scale (d v : Point K) (t : K) : frame d (scale t v) = scale t (frame d v) :=
  Prod.ext (cross_scale d v t) (dot_scale_right t d v)

theorem reverse_add (v w : Point K) :
    reverse (plus v w) = plus (reverse v) (reverse w) := by
  apply Prod.ext
  · rfl
  · exact (congrArg (fun x : K => x - (v.2 + w.2)) (add_zero 0).symm).trans
      (add_sub_pair 0 0 v.2 w.2)

theorem reverse_scale (v : Point K) (t : K) : reverse (scale t v) = scale t (reverse v) := by
  apply Prod.ext
  · rfl
  · change 0 - t * v.2 = t * (0 - v.2)
    rw [mul_sub, mul_zero]

theorem reverse_reverse (v : Point K) : reverse (reverse v) = v :=
  Prod.ext rfl (sub_sub 0 v.2)

theorem mul_left_comm (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem mix₁ (a b c : K) : (a + b) - (b - c) = a + c := by
  rw [sub_eq_iff, add_assoc, add_comm c, sub_add_cancel]

theorem mix₂ (a b c : K) : (a + b) + (c - b) = a + c := by
  rw [add_assoc, add_comm b, sub_add_cancel]

theorem undo_frame (d z : Point K) : undo d (frame d z) = scale (Q d) z := by
  apply Prod.ext
  · change d.1 * (d.1 * z.1 + d.2 * z.2) - d.2 * (d.1 * z.2 - d.2 * z.1) =
      (d.1 * d.1 + d.2 * d.2) * z.1
    rw [mul_add, mul_sub, mul_left_comm d.2 d.1, mix₁, add_mul, mul_assoc, mul_assoc]
  · change d.2 * (d.1 * z.1 + d.2 * z.2) + d.1 * (d.1 * z.2 - d.2 * z.1) =
      (d.1 * d.1 + d.2 * d.2) * z.2
    rw [mul_add, mul_sub, mul_left_comm d.2 d.1,
      add_comm (d.1 * (d.2 * z.1)), mix₂, add_comm, add_mul, mul_assoc, mul_assoc]

theorem frame_undo (d z : Point K) : frame d (undo d z) = scale (Q d) z := by
  apply Prod.ext
  · change d.1 * (d.2 * z.2 + d.1 * z.1) - d.2 * (d.1 * z.2 - d.2 * z.1) =
      (d.1 * d.1 + d.2 * d.2) * z.1
    rw [mul_add, mul_sub, add_comm (d.1 * (d.2 * z.2)),
      mul_left_comm d.2 d.1, mix₁, add_mul, mul_assoc, mul_assoc]
  · change d.1 * (d.1 * z.2 - d.2 * z.1) + d.2 * (d.2 * z.2 + d.1 * z.1) =
      (d.1 * d.1 + d.2 * d.2) * z.2
    rw [mul_add, mul_sub, mul_left_comm d.2 d.1, add_comm, mix₂,
      add_comm, add_mul, mul_assoc, mul_assoc]

theorem frame_inj {d v w : Point K} (h : Q d ≠ 0) (e : frame d v = frame d w) : v = w := by
  have hu := congrArg (undo d) e
  rw [undo_frame, undo_frame] at hu
  exact scale_cancel h hu

theorem frame_surj {d : Point K} (h : Q d ≠ 0) (v : Point K) : ∃ z, frame d z = v := by
  refine ⟨scale (inv (Q d)) (undo d v),?_⟩
  rw [frame_scale, frame_undo, scale_scale, inv_mul h, scale_one]

end Circles.Lift

namespace Circles.Lift
open Coord Inversion
variable {K : Type} [Coord K]

/-- A direction in the projected plane based at the image of the other anchor. -/
def ray (a b p : Point K) := diff (image a p) (image a b)

theorem ray_ne_zero {a b p : Point K} (hab : b ≠ a) (ha : p ≠ a) (hb : p ≠ b) :
    ray a b p ≠ zero :=
  fun h => hb (image_inj ha hab ((diff_eq_zero_iff _ _).mp h))

theorem frame_diff (d v w : Point K) : frame d (diff v w) = diff (frame d v) (frame d w) := by
  have h := frame_add d (diff v w) w
  rw [diff_add] at h
  have e (u v w : K) (h : u = v + w) : v = u - w := by rw [h, add_sub]
  exact Prod.ext (e _ _ _ (congrArg Prod.fst h)) (e _ _ _ (congrArg Prod.snd h))

theorem unscale_image {a p : Point K} (h : p ≠ a) :
    scale (Q (diff p a)) (image a p) = diff p a := by
  unfold image invPt Q
  rw [scale_scale, mul_inv (sq_ne h), scale_one]

theorem frame_anchor {a b : Point K} (h : b ≠ a) :
    frame (diff b a) (image a b) = (0,1) := by
  unfold image invPt
  rw [frame_scale]
  apply Prod.ext
  · exact (congrArg (fun x : K => inv (Q (diff b a)) * x) (cross_self _)).trans (mul_zero _)
  · exact inv_mul (sq_ne h)

theorem frame_ray {a b p : Point K} (hab : b ≠ a) (ha : p ≠ a) :
    scale (Q (diff p a)) (frame (diff b a) (ray a b p)) =
    (cross (diff b a) (diff p a), dot (diff b a) (diff p a) - Q (diff p a)) := by
  unfold ray
  rw [frame_diff, scale_diff, ← frame_scale, unscale_image ha, frame_anchor hab]
  apply Prod.ext
  · change cross _ _ - Q (diff p a) * 0 = _
    rw [mul_zero, sub_eq_iff, add_zero]
  · change dot _ _ - Q (diff p a) * 1 = _
    rw [mul_one]

theorem frame_neg (u v w : Point K) (h : plus u v = zero) :
    frame u w = diff zero (frame v w) := by
  have z : frame zero w = zero := by
    unfold frame cross dot zero
    simp only [zero_mul, sub_self, add_zero]
  have ht : plus (frame u w) (frame v w) = zero := by
    rw [← z, ← h]
    apply Prod.ext
    · change (u.1 * w.2 - u.2 * w.1) + (v.1 * w.2 - v.2 * w.1) =
        (u.1 + v.1) * w.2 - (u.2 + v.2) * w.1
      rw [add_mul, add_mul, add_sub_pair]
    · exact (dot_plus u v w).symm
  have hv (x y z : K) (e : x + y = z) : x = z - y := by rw [← e, add_sub]
  exact Prod.ext (hv _ _ _ (congrArg Prod.fst ht)) (hv _ _ _ (congrArg Prod.snd ht))

theorem cross_anchor (a b p : Point K) :
    cross (diff b a) (diff p a) = cross (diff b a) (diff p b) := by
  rw [← diff_chain p b a, cross_plus, cross_self, add_zero]

theorem dot_anchor (a b p : Point K) :
    dot (diff b a) (diff p a) - Q (diff p a) =
      dot (diff a b) (diff p b) - Q (diff p b) := by
  have simple (u v w : Point K) (h : plus u v = w) :
      dot v w - Q w = 0 - dot u w := by
    have he : dot u w + dot v w = Q w := by rw [← dot_plus, h]; rfl
    rw [sub_eq_iff, ← he, ← add_assoc, sub_add_cancel, zero_add]
  rw [simple _ _ _ (diff_chain p b a), simple _ _ _ (diff_chain p a b), dot_comm]

/-- The two lists of eleven direction vectors coincide projectively, after an
    invertible linear change of coordinates and an individual nonzero scaling. -/
theorem common_direction {a b p : Point K} (hab : b ≠ a) (ha : p ≠ a) (hb : p ≠ b) :
    scale (Q (diff p a)) (frame (diff b a) (ray a b p)) =
    scale (Q (diff p b)) (reverse (frame (diff b a) (ray b a p))) := by
  have hn : plus (diff b a) (diff a b) = zero := by
    rw [diff_chain, (diff_eq_zero_iff _ _).mpr rfl]
  rw [frame_ray hab ha, frame_neg _ _ _ hn, ← reverse_scale, scale_diff, scale_zero,
      frame_ray (Ne.symm hab) hb]
  apply Prod.ext
  · have he : cross (diff b a) (diff p b) = 0 - cross (diff a b) (diff p b) :=
      congrArg Prod.fst (frame_neg _ _ (diff p b) hn)
    exact (cross_anchor a b p).trans he
  · exact (dot_anchor a b p).trans (sub_sub 0 _).symm

#print axioms plane_injective
#print axioms no_three
#print axioms frame_inj
#print axioms common_direction
end Circles.Lift
