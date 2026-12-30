import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1

/-!
An explicit ellipse witness for fifty-five four-point circles.

This construction is due to Lin, Makhul, Nassajian Mojarrad, Schicho,
Swanepoel and de Zeeuw, On sets defining few ordinary circles,
https://arxiv.org/abs/1607.06597, Proposition 3.3 and Section 4.1.

The proof uses a primitive thirteenth root encoded by two real coordinates.
Doubling the angles turns the incidence identity into a product of four
determinants, one for each prescribed point.
-/

namespace ThirteenEllipse

abbrev Point (K : Type) := K × K

structure Circle (K : Type) where
  center : Point K
  rsq : K

def Distinct {n : Nat} {A : Type} (x : Fin n → A) : Prop :=
  ∀ i j, x i = x j → i = j

structure Quad where
  a : Fin 13
  b : Fin 13
  c : Fin 13
  d : Fin 13

def Quad.good (q : Quad) : Prop :=
  q.a + q.b + q.c + q.d = 0 ∧ q.a < q.b ∧ q.b < q.c ∧ q.c < q.d

def Quad.has (q : Quad) (i : Fin 13) : Prop :=
  i = q.a ∨ i = q.b ∨ i = q.c ∨ i = q.d

instance (q : Quad) : Decidable q.good := by
  unfold Quad.good
  infer_instance

instance (q : Quad) (i : Fin 13) : Decidable (q.has i) := by
  unfold Quad.has
  infer_instance

/-- The following concrete list was obtained by enumerating increasing
    quadruples of residues with zero sum. Only its checked properties below
    are used, including distinctness. No claim of exhaustiveness is needed. -/
def zeroQuads : List Quad := [
  ⟨0, 1, 2, 10⟩,
  ⟨0, 1, 3, 9⟩,
  ⟨0, 1, 4, 8⟩,
  ⟨0, 1, 5, 7⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 4, 7⟩,
  ⟨0, 2, 5, 6⟩,
  ⟨0, 3, 4, 6⟩,
  ⟨0, 3, 11, 12⟩,
  ⟨0, 4, 10, 12⟩,
  ⟨0, 5, 9, 12⟩,
  ⟨0, 5, 10, 11⟩,
  ⟨0, 6, 8, 12⟩,
  ⟨0, 6, 9, 11⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 9, 10⟩,
  ⟨1, 2, 3, 7⟩,
  ⟨1, 2, 4, 6⟩,
  ⟨1, 2, 11, 12⟩,
  ⟨1, 3, 4, 5⟩,
  ⟨1, 3, 10, 12⟩,
  ⟨1, 4, 9, 12⟩,
  ⟨1, 4, 10, 11⟩,
  ⟨1, 5, 8, 12⟩,
  ⟨1, 5, 9, 11⟩,
  ⟨1, 6, 7, 12⟩,
  ⟨1, 6, 8, 11⟩,
  ⟨1, 6, 9, 10⟩,
  ⟨1, 7, 8, 10⟩,
  ⟨2, 3, 9, 12⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 4, 8, 12⟩,
  ⟨2, 4, 9, 11⟩,
  ⟨2, 5, 7, 12⟩,
  ⟨2, 5, 8, 11⟩,
  ⟨2, 5, 9, 10⟩,
  ⟨2, 6, 7, 11⟩,
  ⟨2, 6, 8, 10⟩,
  ⟨2, 7, 8, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 8, 11⟩,
  ⟨3, 4, 9, 10⟩,
  ⟨3, 5, 6, 12⟩,
  ⟨3, 5, 7, 11⟩,
  ⟨3, 5, 8, 10⟩,
  ⟨3, 6, 7, 10⟩,
  ⟨3, 6, 8, 9⟩,
  ⟨4, 5, 6, 11⟩,
  ⟨4, 5, 7, 10⟩,
  ⟨4, 5, 8, 9⟩,
  ⟨4, 6, 7, 9⟩,
  ⟨5, 6, 7, 8⟩,
  ⟨6, 10, 11, 12⟩,
  ⟨7, 9, 11, 12⟩,
  ⟨8, 9, 10, 12⟩]

def witness (j : Fin 55) : Quad := zeroQuads.get ⟨j.val, j.isLt⟩

theorem witness_good : ∀ j, (witness j).good := by decide +kernel

def Quad.key (q : Quad) : Nat := ((q.a.val * 13 + q.b.val) * 13 + q.c.val) * 13 + q.d.val

theorem witness_step : ∀ j : Fin 54, (witness j.castSucc).key < (witness j.succ).key := by
  decide +kernel

theorem witness_lt (i j : Fin 55) (h : i < j) : (witness i).key < (witness j).key := by
  obtain ⟨n, hn⟩ := j
  change i.val < n at h
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep := witness_step ⟨n, by omega⟩
    change (witness ⟨n, by omega⟩).key < (witness ⟨n+1, hn⟩).key at hstep
    by_cases eq : i = ⟨n, by omega⟩
    · rw [eq]
      exact hstep
    · have he : i.val ≠ n := fun e => eq (Fin.ext e)
      exact Nat.lt_trans (ih (by omega) (by omega)) hstep

theorem witness_distinct : Distinct witness := by
  intro i j h
  have hn : ¬ i < j := fun e => (Nat.ne_of_lt (witness_lt i j e)) (congrArg Quad.key h)
  have hm : ¬ j < i := fun e => (Nat.ne_of_lt (witness_lt j i e)) (congrArg Quad.key h.symm)
  omega

set_option maxHeartbeats 1600000 in
theorem Quad.ext_has {q r : Quad} (gq : q.good) (gr : r.good)
    (h : ∀ i, q.has i ↔ r.has i) : q = r := by
  obtain ⟨-,ab,bc,cd⟩ := gq
  obtain ⟨-,ef,fg,gh⟩ := gr
  have ha := (h q.a).mp (Or.inl rfl)
  have hb := (h q.b).mp (Or.inr (Or.inl rfl))
  have hc := (h q.c).mp (Or.inr (Or.inr (Or.inl rfl)))
  have hd := (h q.d).mp (Or.inr (Or.inr (Or.inr rfl)))
  have he := (h r.a).mpr (Or.inl rfl)
  have hf := (h r.b).mpr (Or.inr (Or.inl rfl))
  have hg := (h r.c).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hh := (h r.d).mpr (Or.inr (Or.inr (Or.inr rfl)))
  unfold Quad.has at ha hb hc hd he hf hg hh
  have a : q.a = r.a := by clear hb hc hd hf hg hh; omega
  have b : q.b = r.b := by clear ha hc hd he hg hh; omega
  have c : q.c = r.c := by clear ha hb hd he hf hh; omega
  have d : q.d = r.d := by clear ha hb hc he hf hg; omega
  cases q; cases r; simp_all only

theorem Quad.card {q : Quad} (g : q.good) :
    ({q.a,q.b,q.c,q.d} : Finset (Fin 13)).card = 4 := by
  obtain ⟨-,ab,bc,cd⟩ := g
  have a : q.a ∉ ({q.b,q.c,q.d} : Finset (Fin 13)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have b : q.b ∉ ({q.c,q.d} : Finset (Fin 13)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have c : q.c ∉ ({q.d} : Finset (Fin 13)) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.card_insert_of_notMem a, Finset.card_insert_of_notMem b,
    Finset.card_insert_of_notMem c, Finset.card_singleton]

section Algebra

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

/-- A polynomial vanishing at the real parts of primitive thirteenth roots. -/
def cyc (x : K) : K :=
  64 * x^6 + 32 * x^5 - 80 * x^4 - 32 * x^3 + 24 * x^2 + 6 * x - 1

/-- A primitive 13th root of unity encoded by its real and imaginary parts. -/
structure Seed (K : Type) [Lean.Grind.Field K] where
  c : K
  s : K
  norm : c*c + s*s = 1
  root : cyc c = 0

def cmul (z w : Point K) : Point K :=
  (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)

def pw (r : Seed K) : Nat → Point K
  | 0 => (1,0)
  | n+1 => cmul (pw r n) (r.c,r.s)

omit [Lean.Grind.IsCharP K 0] in
theorem cmul_assoc (z w t : Point K) : cmul (cmul z w) t = cmul z (cmul w t) := by
  apply Prod.ext <;> simp only [cmul] <;> grind

omit [Lean.Grind.IsCharP K 0] in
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

set_option maxHeartbeats 1600000 in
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

omit [Lean.Grind.IsCharP K 0] in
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

set_option maxHeartbeats 1600000 in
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

set_option maxHeartbeats 1600000 in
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

def onCircle (v : Point K) (c : Circle K) : Prop :=
  (v.1-c.center.1)^2 + (v.2-c.center.2)^2 = c.rsq

theorem on_iff (r : Seed K) (q : Quad) (hq : q.good) (i : Fin 13) :
    onCircle (p r i) (quadCircle r q) ↔ q.has i := by
  have hzero : ∀ x : Point K, ∀ c : Circle K, onCircle x c ↔ residual x c = 0 := by
    intro x c
    unfold onCircle residual
    grind
  rw [hzero, factorQuad r q hq]
  unfold Quad.has
  rw [← det_zero r i q.a, ← det_zero r i q.b, ← det_zero r i q.c, ← det_zero r i q.d]
  grind

end Algebra

section Existence

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

inductive IsPoly (K : Type) [Lean.Grind.Field K] : (K → K) → Prop
  | ident : IsPoly K (fun x => x)
  | const (c : K) : IsPoly K (fun _ => c)
  | sum {f g} : IsPoly K f → IsPoly K g → IsPoly K (fun x => f x + g x)
  | sub {f g} : IsPoly K f → IsPoly K g → IsPoly K (fun x => f x - g x)
  | mul {f g} : IsPoly K f → IsPoly K g → IsPoly K (fun x => f x * g x)
  | pow {f} (n : Nat) : IsPoly K f → IsPoly K (fun x => f x ^ n)

/-- The only analytic hypothesis used here. It holds in any real closed field. -/
def PolyIVT (K : Type) [Lean.Grind.Field K] [LT K] : Prop :=
  ∀ f : K → K, IsPoly K f → f 0 < 0 → 0 < f 1 →
    ∃ x : K, 0 < x ∧ x < 1 ∧ f x = 0

omit [Lean.Grind.IsCharP K 0] in
theorem hasSeed (ivt : PolyIVT K) : Nonempty (Seed K) := by
  have hp : IsPoly K cyc := by
    unfold cyc
    repeat' first | apply IsPoly.ident | apply IsPoly.const | apply IsPoly.sum
                  | apply IsPoly.sub | apply IsPoly.mul | apply IsPoly.pow
  obtain ⟨c,hc,hc1,hc0⟩ := ivt cyc hp (by unfold cyc; grind) (by unfold cyc; grind)
  have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hc1 hc
  have h2 := Lean.Grind.OrderedRing.mul_pos hc hc
  have hq : IsPoly K (fun s => c*c+s*s-1) := by
    exact .sub (.sum (.const (c*c)) (.mul .ident .ident)) (.const 1)
  obtain ⟨s,_,_,hs⟩ := ivt _ hq (by grind) (by grind)
  exact ⟨⟨c,s,by grind,hc0⟩⟩

set_option maxHeartbeats 1600000 in
theorem radius_pos (r : Seed K) (q : Quad) (hq : q.good) :
    0 < (quadCircle r q).rsq := by
  apply Classical.byContradiction
  intro hz
  have heq : ∀ i, q.has i → p r i = (quadCircle r q).center := by
    intro i hi
    have hon := (on_iff r q hq i).mpr hi
    unfold onCircle at hon
    have h1 := Lean.Grind.OrderedRing.sq_nonneg (a:=(p r i).1 - (quadCircle r q).center.1)
    have h2 := Lean.Grind.OrderedRing.sq_nonneg (a:=(p r i).2 - (quadCircle r q).center.2)
    have h3 : ((p r i).1 - (quadCircle r q).center.1)^2 = 0 := by grind
    have h4 : ((p r i).2 - (quadCircle r q).center.2)^2 = 0 := by grind
    have cancel : ∀ a b : K, (a-b)^2 = 0 → a = b := by
      intro a b e
      by_cases h : a-b = 0
      · grind
      have t := Lean.Grind.Field.mul_inv_cancel h
      grind
    exact Prod.ext (cancel _ _ h3) (cancel _ _ h4)
  have hab := (p_inj r q.a q.b)
    ((heq q.a (Or.inl rfl)).trans (heq q.b (Or.inr (Or.inl rfl))).symm)
  have lt := hq.2.1
  omega

end Existence

section Completeness

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

/-- Dedekind completeness with the least upper bound written explicitly. -/
def Complete (K : Type) [LE K] : Prop :=
  ∀ A : K → Prop, (∃ x, A x) → (∃ u, ∀ x, A x → x ≤ u) →
    ∃ m, (∀ x, A x → x ≤ m) ∧ (∀ u, (∀ x, A x → x ≤ u) → m ≤ u)

def box (x M : K) := -M ≤ x ∧ x ≤ M
def unit (x : K) := 0 ≤ x ∧ x ≤ 1

def Lipschitz (f : K → K) : Prop :=
  ∃ M : K, 0 < M ∧ (∀ x, unit x → box (f x) M) ∧
    (∀ x y d, unit x → unit y → 0 < d → box (y-x) d → box (f y-f x) (M*d))

theorem box_mul {x y a b : K} (h : box x a) (k : box y b) : box (x*y) (a*b) := by
  unfold box at *
  have hm : 0 ≤ a-x := by grind
  have hp : 0 ≤ a+x := by grind
  have km : 0 ≤ b-y := by grind
  have kp : 0 ≤ b+y := by grind
  have h1 := Lean.Grind.OrderedRing.mul_nonneg hm km
  have h2 := Lean.Grind.OrderedRing.mul_nonneg hp kp
  have h3 := Lean.Grind.OrderedRing.mul_nonneg hm kp
  have h4 := Lean.Grind.OrderedRing.mul_nonneg hp km
  grind

theorem lip_ident : Lipschitz (fun x : K => x) := by
  refine ⟨1,Lean.Grind.OrderedRing.zero_lt_one,?_,?_⟩
  · unfold unit box; grind
  · unfold box; grind

theorem lip_const (c : K) : Lipschitz (fun _ => c) := by
  obtain ⟨m,hm,hc⟩ : ∃ m : K, 0 < m ∧ box c m := by
    by_cases h : 0 < c
    · exact ⟨c,h,by unfold box; grind⟩
    · exact ⟨1-c,by grind,by unfold box; grind⟩
  refine ⟨m,hm,fun _ _ => hc,?_⟩
  intro x y d _ _ hd _
  have := Lean.Grind.OrderedRing.mul_pos hm hd
  unfold box; grind

theorem lip_mul {f g : K → K} (hf : Lipschitz f) (hg : Lipschitz g) :
    Lipschitz (fun x => f x * g x) := by
  obtain ⟨a,ha,fa,hfa⟩ := hf
  obtain ⟨b,hb,gb,hgb⟩ := hg
  have hp := Lean.Grind.OrderedRing.mul_pos ha hb
  refine ⟨2*a*b,by grind,?_,?_⟩
  · intro x hx
    have h := box_mul (fa x hx) (gb x hx)
    unfold box at *; grind
  · intro x y d hx hy hd hxy
    have h1 := box_mul (fa y hy) (hgb x y d hx hy hd hxy)
    have h2 := box_mul (gb x hx) (hfa x y d hx hy hd hxy)
    unfold box at *; grind

theorem lip_sum {f g : K → K} (hf : Lipschitz f) (hg : Lipschitz g) :
    Lipschitz (fun x => f x + g x) := by
  obtain ⟨a,ha,fa,hfa⟩ := hf
  obtain ⟨b,hb,gb,hgb⟩ := hg
  refine ⟨a+b,by grind,?_,?_⟩
  · intro x hx
    have h1 := fa x hx
    have h2 := gb x hx
    unfold box at *; grind
  · intro x y d hx hy hd hxy
    have h1 := hgb x y d hx hy hd hxy
    have h2 := hfa x y d hx hy hd hxy
    unfold box at *; grind

theorem lip_sub {f g : K → K} (hf : Lipschitz f) (hg : Lipschitz g) :
    Lipschitz (fun x => f x - g x) := by
  have h : (fun x => f x - g x) = (fun x => f x + (-1)*g x) := by funext x; grind
  rw [h]
  exact lip_sum hf (lip_mul (lip_const (-1)) hg)

theorem lip_pow {f : K → K} (hf : Lipschitz f) (n : Nat) :
    Lipschitz (fun x => f x ^ n) := by
  induction n with
  | zero =>
    rw [show (fun x => f x ^ 0) = (fun _ => (1 : K)) by funext x; grind]
    exact lip_const 1
  | succ n ih =>
    rw [show (fun x => f x ^ n.succ) = (fun x => (f x ^ n)*f x) by
      funext x; exact Lean.Grind.Semiring.pow_succ _ _]
    exact lip_mul ih hf

theorem poly_lip (f : K → K) (h : IsPoly K f) : Lipschitz f := by
  induction h with
  | ident => exact lip_ident
  | const c => exact lip_const c
  | sum _ _ h1 h2 => exact lip_sum h1 h2
  | sub _ _ h1 h2 => exact lip_sub h1 h2
  | mul _ _ h1 h2 => exact lip_mul h1 h2
  | pow n _ h1 => exact lip_pow h1 n

theorem small_d {M b : K} (hm : 0 < M) (hb : 0 < b) : ∃ d : K, 0 < d ∧ M*d < b := by
  let d := b / (2*M)
  have hv : d*(2*M) = b := Lean.Grind.Field.div_mul_cancel (by grind)
  refine ⟨d,?_,by grind⟩
  apply Classical.byContradiction
  intro h
  have hn : 0 ≤ -d := by grind
  have hz : 0 ≤ 2*M := by grind
  have := Lean.Grind.OrderedRing.mul_nonneg hn hz
  grind

/-- The polynomial IVT follows from the least upper bound property.
    Neither a root, a square root operation, nor trigonometry is assumed. -/
theorem poly_ivt (hcomp : Complete K) : PolyIVT K := by
  intro f hf h0 h1
  obtain ⟨M,hm,_,hl⟩ := poly_lip f hf
  let A : K → Prop := fun x => unit x ∧ f x ≤ 0
  have ha : A 0 := ⟨⟨by grind,by grind⟩,by grind⟩
  obtain ⟨s,hupper,hleast⟩ := hcomp A ⟨0,ha⟩ ⟨1, fun _ hx => hx.1.2⟩
  have hs : unit s := ⟨hupper 0 ha, hleast 1 (fun _ hx => hx.1.2)⟩
  have hpos : ¬ 0 < f s := by
    intro hp
    obtain ⟨d,hd,hsmall⟩ := small_d hm hp
    have hor : ∀ x, A x → x ≤ s-d := by
      intro x hx
      have hxs := hupper x hx
      apply Classical.byContradiction
      intro h
      have hdif := hl s x d hs hx.1 hd (by unfold box; grind)
      have hx0 := hx.2
      unfold box at hdif
      grind
    have := hleast _ hor
    grind
  have hneg : ¬ f s < 0 := by
    intro hn
    have hs1 : s < 1 := by
      have := hs.2
      grind
    obtain ⟨t,ht,hsmall⟩ := small_d hm (show 0 < - f s by grind)
    obtain ⟨d,hd,hd1,hdt⟩ : ∃ d, 0 < d ∧ s+d ≤ 1 ∧ d ≤ t := by
      by_cases h : s+t ≤ 1
      · exact ⟨t,ht,h,by grind⟩
      · exact ⟨1-s,by grind,by grind,by grind⟩
    have hdt' := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hdt (show 0 ≤ M by grind)
    have hs' : unit (s+d) := ⟨by have := hs.1; grind,hd1⟩
    have hdif := hl s (s+d) d hs hs' hd (by unfold box; grind)
    have hx : A (s+d) := ⟨hs', by unfold box at hdif; grind⟩
    have := hupper _ hx
    grind
  have hroot : f s = 0 := by grind
  unfold unit at hs
  exact ⟨s,by grind,by grind,hroot⟩

end Completeness

theorem complete_real : Complete ℝ := by
  intro A ha hu
  have h : BddAbove {x : ℝ | A x} := by
    obtain ⟨x,hx⟩ := hu
    exact ⟨x,fun y hy => hx y hy⟩
  have hn : Set.Nonempty {x : ℝ | A x} := ha
  have lub := isLUB_csSup hn h
  exact ⟨_, fun _ hx => lub.1 hx, fun _ hx => lub.2 (fun y hy => hx y hy)⟩

end ThirteenEllipse

open ThirteenEllipse

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1.H3 := by
  obtain ⟨r⟩ := hasSeed (poly_ivt complete_real)
  let c := fun j => quadCircle r (witness j)
  refine ⟨p r, fun j => (c j).center, fun j => (c j).rsq, ?_, ?_, ?_⟩
  · exact fun {i j} h => p_inj r i j h
  · intro j k e
    have eq : c j = c k := by
      have eqv : Function.Injective (fun z : ThirteenEllipse.Circle ℝ => (z.center,z.rsq)) := by
        intro a b h
        cases a
        cases b
        simp only [Prod.mk.injEq] at h
        cases h.1
        cases h.2
        rfl
      exact eqv e
    apply witness_distinct
    apply Quad.ext_has (witness_good j) (witness_good k)
    intro i
    rw [← on_iff r _ (witness_good j), ← on_iff r _ (witness_good k)]
    change onCircle (p r i) (c j) ↔ onCircle (p r i) (c k)
    rw [eq]
  · intro j
    refine ⟨radius_pos r _ (witness_good j), ?_⟩
    let q := witness j
    have hs : Finset.univ.filter (fun i : Fin 13 =>
        ((p r i).1 - (c j).center.1)^2 + ((p r i).2 - (c j).center.2)^2 = (c j).rsq) =
        {q.a,q.b,q.c,q.d} := by
      apply Finset.ext
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact on_iff r q (witness_good j) i
    exact (congrArg Finset.card hs).trans (Quad.card (witness_good j))
