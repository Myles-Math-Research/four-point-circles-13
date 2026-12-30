import exactIVT
namespace Circles.Ellipse
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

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
  have h1 := OrderedRing.mul_nonneg hm km
  have h2 := OrderedRing.mul_nonneg hp kp
  have h3 := OrderedRing.mul_nonneg hm kp
  have h4 := OrderedRing.mul_nonneg hp km
  grind

theorem lip_ident : Lipschitz (fun x : K => x) := by
  refine ⟨1,OrderedRing.zero_lt_one,?_,?_⟩
  · unfold unit box; grind
  · unfold box; grind

theorem lip_const (c : K) : Lipschitz (fun _ => c) := by
  obtain ⟨m,hm,hc⟩ : ∃ m : K, 0 < m ∧ box c m := by
    by_cases h : 0 < c
    · exact ⟨c,h,by unfold box; grind⟩
    · exact ⟨1-c,by grind,by unfold box; grind⟩
  refine ⟨m,hm,fun _ _ => hc,?_⟩
  intro x y d _ _ hd _
  have := OrderedRing.mul_pos hm hd
  unfold box; grind

theorem lip_mul {f g : K → K} (hf : Lipschitz f) (hg : Lipschitz g) :
    Lipschitz (fun x => f x * g x) := by
  obtain ⟨a,ha,fa,hfa⟩ := hf
  obtain ⟨b,hb,gb,hgb⟩ := hg
  have hp := OrderedRing.mul_pos ha hb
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
      funext x; exact Semiring.pow_succ _ _]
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
  have hv : d*(2*M) = b := Field.div_mul_cancel (by grind)
  refine ⟨d,?_,by grind⟩
  apply Classical.byContradiction
  intro h
  have hn : 0 ≤ -d := by grind
  have hz : 0 ≤ 2*M := by grind
  have := OrderedRing.mul_nonneg hn hz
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
    have hdt' := OrderedRing.mul_le_mul_of_nonneg_left hdt (show 0 ≤ M by grind)
    have hs' : unit (s+d) := ⟨by have := hs.1; grind,hd1⟩
    have hdif := hl s (s+d) d hs hs' hd (by unfold box; grind)
    have hx : A (s+d) := ⟨hs', by unfold box at hdif; grind⟩
    have := hupper _ hx
    grind
  have hroot : f s = 0 := by grind
  unfold unit at hs
  exact ⟨s,by grind,by grind,hroot⟩

theorem lower_complete [IsCharP K 0] (hcomp : Complete K) :
    @Lower K (coord aniso) 55 :=
  lower_ivt (poly_ivt hcomp)

#print axioms poly_ivt
#print axioms lower_complete
end Circles.Ellipse

