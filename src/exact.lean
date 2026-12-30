import EllipseCount
import Lean

namespace Circles.Ellipse

open Lean.Grind

variable {K : Type} [Field K] [IsCharP K 0]

/-- The minimal polynomial of cos(2π/13) with integer coefficients. -/
def cyc (x : K) : K :=
  64 * x^6 + 32 * x^5 - 80 * x^4 - 32 * x^3 + 24 * x^2 + 6 * x - 1

/-- A primitive 13th root of unity encoded by its real and imaginary parts. -/
structure Seed (K : Type) [Field K] where
  c : K
  s : K
  norm : c*c + s*s = 1
  root : cyc c = 0

def cmul (z w : Point K) : Point K :=
  (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)

def pw (r : Seed K) : Nat → Point K
  | 0 => (1,0)
  | n+1 => cmul (pw r n) (r.c,r.s)

omit [IsCharP K 0] in
theorem cmul_assoc (z w t : Point K) : cmul (cmul z w) t = cmul z (cmul w t) := by
  apply Prod.ext <;> simp only [cmul] <;> grind

omit [IsCharP K 0] in
theorem pw_add (r : Seed K) (m n : Nat) :
    pw r (m+n) = cmul (pw r m) (pw r n) := by
  induction n with
  | zero => apply Prod.ext <;> simp only [Nat.add_zero, pw, cmul] <;> grind
  | succ n ih => rw [Nat.add_succ, pw, ih, pw, cmul_assoc]

theorem pw_unit (r : Seed K) (n : Nat) :
    (pw r n).1 * (pw r n).1 + (pw r n).2 * (pw r n).2 = 1 := by
  induction n with
  | zero => simp only [pw]; grind
  | succ n ih =>
    have hs := r.norm
    simp only [pw, cmul]
    grind

theorem pw_13 (r : Seed K) : pw r 13 = (1,0) := by
  have h : pw r 7 = ((pw r 6).1, -(pw r 6).2) := by
    have hs := r.norm
    have hc := r.root
    unfold cyc at hc
    apply Prod.ext <;> simp only [pw, cmul] <;> grind
  rw [show 13 = 6+7 from rfl, pw_add, h]
  have h6 := pw_unit r 6
  apply Prod.ext <;> simp only [cmul] <;> grind

def axis (r : Seed K) (i : Fin 13) := pw r i.val

omit [IsCharP K 0] in
theorem axis_zero (r : Seed K) : axis r 0 = (1,0) := rfl

theorem axis_add (r : Seed K) (i j : Fin 13) :
    axis r (i+j) = cmul (axis r i) (axis r j) := by
  unfold axis
  rw [Fin.val_add, ← pw_add]
  by_cases lt : i.val + j.val < 13
  · rw [Nat.mod_eq_of_lt lt]
  · have hm : i.val + j.val = (i.val + j.val) % 13 + 13 := by omega
    exact (show pw r (i.val + j.val) = pw r ((i.val + j.val) % 13) from by
      conv => lhs; rw [hm, pw_add, pw_13]
      apply Prod.ext <;> simp only [cmul] <;> grind).symm

theorem no_one (r : Seed K) : axis r 1 ≠ (1,0) := by
  intro h
  have hc := r.root
  unfold cyc at hc
  have he := congrArg Prod.fst h
  change (cmul (1,0) (r.c,r.s)).1 = 1 at he
  simp only [cmul] at he
  grind

theorem axis_ker (r : Seed K) (i : Fin 13) (h : axis r i = (1,0)) : i = 0 := by
  apply Classical.byContradiction
  intro hi
  have hh : ∀ (i : Fin 13), i ≠ 0 → ∃ j : Fin 13, i*j = 1 := by decide
  obtain ⟨j,hj⟩ := hh i hi
  have it : ∀ n : Nat, axis r (i*(Fin.ofNat 13 n)) = (1,0) := by
    intro n
    induction n with
    | zero =>
      change axis r (i * 0) = _
      rw [(show ∀ a : Fin 13, a * 0 = 0 by decide) i, axis_zero]
    | succ n ih =>
      have hn : i * (Fin.ofNat 13 n.succ) = i*(Fin.ofNat 13 n) + i := by
        have he : Fin.ofNat 13 n.succ = Fin.ofNat 13 n + 1 := by
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_ofNat]
          omega
        rw [he]
        exact (show ∀ a b : Fin 13, a * (b+1) = a*b+a by decide) i _
      rw [hn, axis_add, h, ih]
      apply Prod.ext <;> simp only [cmul] <;> grind
  have hfj : Fin.ofNat 13 j.val = j := by
    apply Fin.ext
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt j.isLt]
  apply no_one r
  rw [← hj, ← hfj]
  exact it j.val

theorem axis_inj (r : Seed K) (i j : Fin 13) (h : axis r i = axis r j) : i = j := by
  have hin : axis r (i + -j) = (1,0) := by
    rw [axis_add, h, ← axis_add, show j + -j = 0 by grind, axis_zero]
  have := axis_ker r _ hin
  grind

/-- The ellipse has semiaxes 2 and 4. Doubling the angle lets us avoid fractions. -/
def stretch (z : Point K) : Point K :=
  (2*(z.1*z.1-z.2*z.2), 8*z.1*z.2)

def p (r : Seed K) (i : Fin 13) := stretch (axis r i)

def det (z w : Point K) := w.1*z.2 - w.2*z.1

theorem p_inj (r : Seed K) : Distinct (p r) := by
  intro i j h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [p,stretch] at hx hy
  have h2 : axis r (i+i) = axis r (j+j) := by
    rw [axis_add, axis_add]
    apply Prod.ext <;> simp only [cmul] <;> grind
  have hij := axis_inj r _ _ h2
  omega

theorem det_zero (r : Seed K) (i j : Fin 13) :
    det (axis r i) (axis r j) = 0 ↔ i = j := by
  constructor
  · intro h
    have hi : (axis r i).1 * (axis r i).1 + (axis r i).2 * (axis r i).2 = 1 :=
      pw_unit r _
    have hj : (axis r j).1 * (axis r j).1 + (axis r j).2 * (axis r j).2 = 1 :=
      pw_unit r _
    unfold det at h
    have h2 : axis r (i+i) = axis r (j+j) := by
      rw [axis_add, axis_add]
      apply Prod.ext <;> simp only [cmul] <;> grind
    have hij := axis_inj r _ _ h2
    omega
  · intro h; rw [h]; unfold det; grind

/-- For an ordered quadruple, the circle polynomial is -48 times the
    product of the four linear factors det (u,v) (c_i,s_i). -/
def through (a b c d : Point K) : Circle K :=
  let A := a.1*b.1*c.1*d.1
  let D := a.2*b.2*c.2*d.2
  let B := a.2*b.1*c.1*d.1 + a.1*b.2*c.1*d.1 + a.1*b.1*c.2*d.1 + a.1*b.1*c.1*d.2
  let x := 6*(D-A)
  let y := -3*B
  ⟨(x,y), (2-x)*(2-x)+y*y+48*D⟩

def quadCircle (r : Seed K) (q : Quad) :=
  through (axis r q.a) (axis r q.b) (axis r q.c) (axis r q.d)

def residual (p : Point K) (c : Circle K) :=
  (p.1-c.center.1)*(p.1-c.center.1) + (p.2-c.center.2)*(p.2-c.center.2) - c.rsq

theorem factor (a b c d z : Point K)
    (hs : cmul (cmul (cmul a b) c) d = (1,0))
    (hz : z.1*z.1 + z.2*z.2 = 1) :
    residual (stretch z) (through a b c d) =
      -48 * det z a * det z b * det z c * det z d := by
  have hr := congrArg Prod.fst hs
  have hi := congrArg Prod.snd hs
  simp only [cmul] at hr hi
  simp only [residual, stretch, through, det]
  grind

theorem factorQuad (r : Seed K) (q : Quad) (h : q.good) (i : Fin 13) :
    residual (p r i) (quadCircle r q) =
      -48 * det (axis r i) (axis r q.a) * det (axis r i) (axis r q.b) *
        det (axis r i) (axis r q.c) * det (axis r i) (axis r q.d) := by
  apply factor
  · rw [← axis_add, ← axis_add, ← axis_add, h.1, axis_zero]
  · exact pw_unit r _

def Aniso (K : Type) [Field K] : Prop :=
  ∀ a b : K, a*a+b*b=0 → a=0 ∧ b=0

@[instance_reducible] def coord (an : Aniso K) : Coord K where
  add := (·+·)
  sub := (·-·)
  mul := (·*·)
  zero := 0
  one := 1
  inv := Inv.inv
  one_ne_zero := by grind
  add_zero := by grind
  add_comm := by grind
  add_assoc := by grind
  sub_add_cancel := by grind
  mul_comm := by grind
  mul_assoc := by grind
  mul_one := by grind
  mul_add := by grind
  mul_inv := by intro a h; exact Field.mul_inv_cancel h
  anisotropic := by intro a b h; exact an _ _ h

theorem on_iff (an : Aniso K) (r : Seed K) (q : Quad) (hq : q.good) (i : Fin 13) :
    @On K (coord an) (p r i) (quadCircle r q) ↔ q.has i := by
  have hzero : ∀ p : Point K, ∀ c : Circle K, @On K (coord an) p c ↔ residual p c = 0 := by
    intro p c
    exact (show ∀ x y : K, x = y ↔ x-y = 0 by grind)
      ((p.1-c.center.1)*(p.1-c.center.1) + (p.2-c.center.2)*(p.2-c.center.2)) c.rsq
  rw [hzero, factorQuad r q hq]
  unfold Quad.has
  rw [← det_zero r i q.a, ← det_zero r i q.b, ← det_zero r i q.c, ← det_zero r i q.d]
  grind

theorem rsq_ne_zero (an : Aniso K) (r : Seed K) (q : Quad) (hq : q.good) :
    (quadCircle r q).rsq ≠ 0 := by
  intro hz
  have heq : ∀ i, q.has i → p r i = (quadCircle r q).center := by
    intro i hi
    have hon := (on_iff an r q hq i).mpr hi
    simp only [On, dot, diff, hz] at hon
    have hd := an _ _ hon
    have eq : ∀ x y : K, x-y = 0 → x=y := by grind
    exact Prod.ext (eq _ _ hd.1) (eq _ _ hd.2)
  have hab := (p_inj r q.a q.b)
    ((heq q.a (Or.inl rfl)).trans (heq q.b (Or.inr (Or.inl rfl))).symm)
  have lt := hq.2.1
  omega

theorem lower (an : Aniso K) (r : Seed K) : @Lower K (coord an) 55 :=
  @ellipse_lower K (coord an) (p r) (quadCircle r) (p_inj r)
    (rsq_ne_zero an r) (on_iff an r)

#print axioms factor
#print axioms lower
end Circles.Ellipse

