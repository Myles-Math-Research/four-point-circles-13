import CirclesCharts
import exactCheck
import searchFull

/- Endpoints over arbitrary complete linearly ordered fields, in coordinates.
   Explicitly use positive squared radii, so no choice of square root is required. -/
namespace Circles.Main
open Lean.Grind Ellipse

def AtMost (K : Type) [Field K] [LT K] (b : Nat) : Prop :=
  ∀ (m : Nat) (p : Fin 13 → K × K) (o : Fin m → K × K) (r2 : Fin m → K),
    (∀ i k, p i = p k → i = k) →
    (∀ j k, o j = o k → r2 j = r2 k → j = k) →
    (∀ j, 0 < r2 j ∧ count (fun i =>
      ((p i).1 - (o j).1)^2 + ((p i).2 - (o j).2)^2 = r2 j) = 4) → m ≤ b

def Solution (K : Type) [Field K] [LT K] (b : Nat) : Prop :=
  Ellipse.Audit.Statement K b ∧ AtMost K b

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

theorem converts {m : Nat} (p : Fin 13 → K × K) (o : Fin m → K × K) (r2 : Fin m → K)
    (hp : ∀ i k, p i = p k → i = k)
    (ho : ∀ j k, o j = o k → r2 j = r2 k → j = k)
    (he : ∀ j, 0 < r2 j ∧ count (fun i =>
      ((p i).1 - (o j).1)^2 + ((p i).2 - (o j).2)^2 = r2 j) = 4) :
    @Valid K (coord aniso) 13 m p (fun j => ⟨o j,r2 j⟩) := by
  refine ⟨hp,?_,?_⟩
  · intro i j eq
    exact ho _ _ (congrArg Circle.center eq) (congrArg Circle.rsq eq)
  · intro j
    refine ⟨?_,?_⟩
    · have := (he j).1
      change r2 j ≠ (0 : K)
      grind
    · refine (count_eq ?_).trans (he j).2
      intro i
      exact (show ∀ x y t : K, x*x+y*y=t ↔ x^2+y^2=t by grind)
        ((p i).1 - (o j).1) ((p i).2 - (o j).2) (r2 j)

theorem upper_bridge {b : Nat} (h : @Upper K (coord aniso) b) : AtMost K b :=
  fun _ p o r2 hp ho he => h _ _ _ (converts p o r2 hp ho he)

noncomputable def negBit (x : K) : Bool := Orientation.test (x < 0)

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem negBit_iff (x : K) : negBit x = true ↔ x < 0 := Orientation.test_iff _

omit [IsCharP K 0] in
theorem negBit_pos (x : K) (h : 0 < x) : negBit x = false := by
  have he := negBit_iff x
  grind

omit [IsCharP K 0] in
theorem negBit_mul (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    negBit (x*y) = xor (negBit x) (negBit y) := by
  by_cases hx' : 0 < x
  · rw [negBit_pos _ hx']
    by_cases hy' : 0 < y
    · rw [negBit_pos _ hy',negBit_pos _ (OrderedRing.mul_pos hx' hy')]; rfl
    · have h := OrderedRing.mul_pos hx' (show 0 < -y by grind)
      rw [(negBit_iff _).mpr (show y < 0 by grind),
        (negBit_iff _).mpr (show x*y < 0 by grind)]
      rfl
  · rw [(negBit_iff _).mpr (show x < 0 by grind)]
    by_cases hy' : 0 < y
    · have h := OrderedRing.mul_pos (show 0 < -x by grind) hy'
      rw [negBit_pos _ hy',(negBit_iff _).mpr (show x*y < 0 by grind)]
      rfl
    · have h := OrderedRing.mul_pos (show 0 < -x by grind) (show 0 < -y by grind)
      rw [(negBit_iff _).mpr (show y < 0 by grind),
        negBit_pos _ (show 0 < x*y by grind)]
      rfl

noncomputable def sign : @_root_.Orchard.Sign K (coord aniso) :=
  @_root_.Orchard.Sign.mk K (coord aniso) negBit (by
    intro x y hx he
    change x ≠ (0 : K) at hx
    change x + y = (0 : K) at he
    have h₁ := negBit_iff x
    have h₂ := negBit_iff y
    grind) negBit_mul

theorem interval65 (hc : Complete K) : Ellipse.Audit.Statement K 55 ∧ AtMost K 65 :=
  ⟨Ellipse.Audit.accepted hc,upper_bridge (@upper65 K (coord aniso))⟩

theorem upper61_of_cover (cover : _root_.Orchard.Covers20) : AtMost K 61 := by
  fail_if_success exact upper_bridge (@upper65 K (coord aniso))
  exact upper_bridge (@Orientation.upper_of_cover K (coord aniso) sign cover)

theorem interval61_of_cover (hc : Complete K) (cover : _root_.Orchard.Covers20) :
    Ellipse.Audit.Statement K 55 ∧ AtMost K 61 :=
  ⟨Ellipse.Audit.accepted hc,upper61_of_cover cover⟩

/-- The remaining geometric bound in projective three-space.  The target
    53 is stronger than needed for the circle problem. -/
def PairBound (K : Type) [Field K] (b : Nat) : Prop :=
  ∀ (P : Fin 13 → Space.Vec K) (i j : Fin 13), Space.noLines P → i ≠ j →
      Space.High P i → Space.High P j → Space.planes P ≤ b

theorem solution_of_pair (hc : Complete K) (cover : _root_.Orchard.Covers20)
    (hp : PairBound K 55) : Solution K 55 := by
  refine ⟨Ellipse.Audit.accepted hc,upper_bridge ?_⟩
  intro m x c h
  by_cases hm : 56 ≤ m
  · obtain ⟨hl,he,_,i,j,ne,hi,hj⟩ := Space.score_pair (an := aniso) sign cover h hm
    exact Nat.le_trans he (hp _ i j hl ne hi hj)
  · omega

theorem solution_of_strong_pair (hc : Complete K) (cover : _root_.Orchard.Covers20)
    (hp : PairBound K 53) : Solution K 55 := by
  fail_if_success exact interval61_of_cover hc cover
  exact ⟨Ellipse.Audit.accepted hc,
    upper_bridge (Space.upper_of_high (an := aniso) sign cover hp)⟩

#print axioms solution_of_pair
#print axioms solution_of_strong_pair
#print axioms interval65
#print axioms sign
#print axioms interval61_of_cover
end Circles.Main
