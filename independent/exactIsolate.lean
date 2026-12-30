import exactComplete
namespace Circles.Ellipse
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- 4096 times the original polynomial at x/8. -/
def Q (x : K) : K :=
  x^6 + 4*x^5 - 80*x^4 - 256*x^3 + 1536*x^2 + 3072*x - 4096

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Q_identity (x : K) : Q (8*x) = 4096*cyc x := by unfold Q cyc; grind

theorem pow_unit {x : K} (hx : unit x) (n : Nat) : unit (x^n) := by
  unfold unit at *
  induction n with
  | zero => grind
  | succ n ih =>
    have ha := OrderedRing.mul_nonneg ih.1 hx.1
    have hb := OrderedRing.mul_le_mul_of_nonneg_right ih.2 hx.1
    rw [Semiring.pow_succ]
    grind

theorem pow_slope {x y : K} (hx : unit x) (hy : unit y) (h : x < y) (n : Nat) :
    0 ≤ y^n-x^n ∧ y^n-x^n ≤ (OfNat.ofNat n : K)*(y-x) := by
  induction n with
  | zero => grind
  | succ n ih =>
    have hp := pow_unit hy n
    have hz : 0 ≤ y-x := by grind
    have h1 := OrderedRing.mul_nonneg hp.1 hz
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right hp.2 hz
    have h3 := OrderedRing.mul_nonneg ih.1 hx.1
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left hx.2 ih.1
    have hc : (OfNat.ofNat n.succ : K) = OfNat.ofNat n + 1 := Semiring.ofNat_succ n
    rw [Semiring.pow_succ, Semiring.pow_succ, hc]
    grind

theorem Q_increasing {x y : K} (hx : unit x) (hy : unit y) (h : x < y) :
    Q x < Q y := by
  have h2 := (pow_slope hx hy h 2).1
  have h3 := (pow_slope hx hy h 3).2
  have h4 := (pow_slope hx hy h 4).2
  have h5 := (pow_slope hx hy h 5).1
  have h6 := (pow_slope hx hy h 6).1
  unfold Q
  grind

def Isolated (r : Seed K) : Prop := 0 < r.c ∧ 8*r.c < 1 ∧ 0 < r.s

theorem isolate (hc : Complete K) : ∃ r : Seed K, Isolated r := by
  have hq : IsPoly K Q := by
    unfold Q
    repeat' first | apply IsPoly.ident | apply IsPoly.const | apply IsPoly.sum
                  | apply IsPoly.sub | apply IsPoly.mul | apply IsPoly.pow
  obtain ⟨x,hx,hx1,hx0⟩ :=
    poly_ivt hc _ hq (by unfold Q; grind) (by unfold Q; grind)
  let c := x/8
  have he : 8*c=x := by
    have ht : c*8=x := Field.div_mul_cancel (by grind)
    grind
  have hp : cyc c = 0 := by
    have := Q_identity c
    rw [he,hx0] at this
    grind
  have hp0 : 0 < c := by grind
  have hp1 : c < 1 := by grind
  have h1 := OrderedRing.mul_lt_mul_of_pos_right hp1 hp0
  have h2 := OrderedRing.mul_pos hp0 hp0
  have hpoly : IsPoly K (fun s => c*c+s*s-1) :=
    .sub (.sum (.const (c*c)) (.mul .ident .ident)) (.const 1)
  obtain ⟨s,hs,_,h⟩ := poly_ivt hc _ hpoly (by grind) (by grind)
  refine ⟨⟨c,s,by grind,hp⟩, hp0, ?_, hs⟩
  exact (show 8*c<1 by grind)

theorem isolated_unique {r t : Seed K} (hr : Isolated r) (ht : Isolated t) : r = t := by
  have hx : unit (8*r.c) := by unfold unit; unfold Isolated at hr; grind
  have hy : unit (8*t.c) := by unfold unit; unfold Isolated at ht; grind
  have he : Q (8*r.c) = Q (8*t.c) := by rw [Q_identity,Q_identity,r.root,t.root]
  have hn : ¬ 8*r.c < 8*t.c := by
    intro h
    have := Q_increasing hx hy h
    grind
  have hm : ¬ 8*t.c < 8*r.c := by
    intro h
    have := Q_increasing hy hx h
    grind
  have heq : r.c = t.c := by grind
  have hsq : r.s*r.s = t.s*t.s := by
    have h1 := r.norm
    have h2 := t.norm
    rw [heq] at h1
    grind
  have hs : r.s = t.s := by
    have h1 := hr.2.2
    have h2 := ht.2.2
    have hc : r.s + t.s ≠ 0 := by grind
    have hm : (r.s-t.s)*(r.s+t.s) = 0 := by grind
    grind
  cases r; cases t; simp_all only

theorem isolated_witness [IsCharP K 0] (hc : Complete K) :
    ∃ r : Seed K, Isolated r ∧ (∀ s : Seed K, Isolated s → r = s) ∧
      @Valid K (coord aniso) 13 55 (p r) (fun j => quadCircle r (witness j)) := by
  obtain ⟨r,hr⟩ := isolate hc
  refine ⟨r,hr,fun _ hs => isolated_unique hr hs,p_inj r,?_,?_⟩
  · intro j k hjk
    apply witness_distinct
    apply Quad.ext_has (witness_good j) (witness_good k)
    intro i
    change quadCircle r (witness j) = quadCircle r (witness k) at hjk
    rw [← on_iff aniso r _ (witness_good j), ← on_iff aniso r _ (witness_good k), hjk]
  · intro j
    exact ⟨rsq_ne_zero aniso r _ (witness_good j),
      (count_eq (on_iff aniso r _ (witness_good j))).trans (Quad.four (witness_good j))⟩

#print axioms isolated_witness
end Circles.Ellipse
