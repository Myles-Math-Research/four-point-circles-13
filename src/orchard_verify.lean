/- SPDX-License-Identifier: MIT -/
import orchard
namespace Orchard
open Circles Circles.Coord Circles.Inversion

variable {K : Type} [Coord K]

/-- Alternating determinant sign in terms of one bit per sorted triple. -/
def atom (a b c : V) : Nat :=
  if a < b then
    if b < c then basis (idx a b c)
    else if a < c then basis 0 ^^^ basis (idx a c b)
    else basis (idx c a b)
  else
    if a < c then basis 0 ^^^ basis (idx b a c)
    else if b < c then basis (idx b c a)
    else basis 0 ^^^ basis (idx c b a)

def orient (s : Sign K) (p : V → Point K) (a b c : V) :=
  s.bit (det (p a) (p b) (p c))

theorem opposite (s : Sign K) {x y : K} (nz : x ≠ 0) (e : x+y=0) :
    y ≠ 0 ∧ s.bit y = !(s.bit x) := by
  refine ⟨?_, s.neg _ _ nz e⟩
  intro h
  rw [h, add_zero] at e
  exact nz e

theorem atom_sound (s : Sign K) (p : V → Point K) (a b c : V)
    (hn : det (p a) (p b) (p c) ≠ 0) :
    eval (orient s p) (atom a b c) = orient s p a b c := by
  obtain ⟨h1,e1⟩ := opposite s hn (det_rev _ _ _)
  obtain ⟨h2,e2⟩ := opposite s hn (det_rev2 _ _ _)
  obtain ⟨h3,e3⟩ := opposite s h1 (det_rev2 _ _ _)
  obtain ⟨_,e4⟩ := opposite s h2 (det_rev _ _ _)
  obtain ⟨_,e5⟩ := opposite s h3 (det_rev _ _ _)
  unfold atom
  split <;> split <;> try split
  all_goals simp only [eval_xor, eval_basis, eval_one, orient, e1,e2,e3,e4,e5,
    Bool.true_xor, Bool.not_not]

def validRow (T : List Triple) (r : Row) : Prop :=
  let (a,b,c,i,j) := r
  ((a,b,c) ∈ T ∨ (b,a,c) ∈ T) ∧ a≠c ∧
    ¬(i=a ∨ i=b ∨ i=c) ∧ ¬(j=a ∨ j=b ∨ j=c)

instance (T : List Triple) (r : Row) : Decidable (validRow T r) := by
  change Decidable (((r.1,r.2.1,r.2.2.1) ∈ T ∨ (r.2.1,r.1,r.2.2.1) ∈ T) ∧ r.1≠r.2.2.1 ∧
    ¬(r.2.2.2.1=r.1 ∨ r.2.2.2.1=r.2.1 ∨ r.2.2.2.1=r.2.2.1) ∧ ¬(r.2.2.2.2=r.1 ∨ r.2.2.2.2=r.2.1 ∨ r.2.2.2.2=r.2.2.1))
  infer_instance

def row (r : Row) : Nat :=
  let (a,b,c,i,j) := r
  (atom a b i ^^^ atom a c j) ^^^ (atom a b j ^^^ atom a c i)

theorem row_sound (s : Sign K) {p : V → Point K} {T : List Triple}
    (hd : Distinct p) (h : Realizes p T) (r : Row) (hr : validRow T r) :
    eval (orient s p) (row r) = false := by
  obtain ⟨a,b,c,i,j⟩ := r
  obtain ⟨ht,hac,hi,hj⟩ := hr
  have habc := (h a b c ht c).mpr (Or.inr (Or.inr rfl))
  have hai := mt (h a b c ht i).mp hi
  have haj := mt (h a b c ht j).mp hj
  have prod := det_product _ _ _ _ (p j) habc hai
  have ac_nz (u : V) (hu : det (p a) (p b) (p u) ≠ 0) :
      det (p a) (p c) (p u) ≠ 0 := by
    have h2 : det (p a) (p c) (p b) = 0 := by
      have e := det_rev2 (p a) (p b) (p c)
      rw [habc, zero_add] at e
      exact e
    intro e
    have fac := cross_factor (diff (p c) (p a)) (diff (p b) (p a)) h2
      (diff (p u) (p a))
    unfold det at e hu
    rw [e, mul_zero, mul_zero] at fac
    have h1 := cancel_right hu (fac.1.trans (zero_mul _).symm)
    have h2' := cancel_right hu (fac.2.trans (zero_mul _).symm)
    have he : p c = p a := Prod.ext ((sub_eq_zero_iff _ _).mp h1)
      ((sub_eq_zero_iff _ _).mp h2')
    exact hac (hd _ _ he).symm
  have hci := ac_nz i hai
  have hcj := ac_nz j haj
  change eval _ ((atom a b i ^^^ atom a c j) ^^^ (atom a b j ^^^ atom a c i)) = false
  rw [eval_xor, eval_xor, eval_xor, atom_sound _ _ _ _ _ hai, atom_sound _ _ _ _ _ hcj,
      atom_sound _ _ _ _ _ haj, atom_sound _ _ _ _ _ hci]
  unfold orient
  rw [← s.mul _ _ hai hcj, ← s.mul _ _ haj hci, prod, Bool.xor_self]

def total : List Row → Nat
  | [] => 0
  | r :: rs => row r ^^^ total rs

def check (T : List Triple) (rs : List Row) : Bool :=
  rs.all (fun r => decide (validRow T r)) && (total rs == basis 0)

theorem impossible (T : List Triple) (rs : List Row) (good : check T rs = true) :
    Claim T := by
  intro K _ s p hd h
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq] at good
  obtain ⟨ok,z⟩ := good
  have sound (u : List Row) (hu : ∀ r ∈ u, decide (validRow T r) = true) :
      eval (orient s p) (total u) = false := by
    induction u with
    | nil => exact parity_zero _ _
    | cons r t ih =>
      have hr := of_decide_eq_true (hu r (List.mem_cons.mpr (Or.inl rfl)))
      rw [total, eval_xor, row_sound s hd h r hr,
        ih (fun y hy => hu y (List.mem_cons.mpr (Or.inr hy)))]
      rfl
  have bad := sound rs (List.all_eq_true.mp ok)
  rw [z, eval_one] at bad
  contradiction

#print axioms impossible
end Orchard

