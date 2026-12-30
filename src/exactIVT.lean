import exact
namespace Circles.Ellipse
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

inductive IsPoly (K : Type) [Field K] : (K → K) → Prop
  | ident : IsPoly K (fun x => x)
  | const (c : K) : IsPoly K (fun _ => c)
  | sum {f g} : IsPoly K f → IsPoly K g → IsPoly K (fun x => f x + g x)
  | sub {f g} : IsPoly K f → IsPoly K g → IsPoly K (fun x => f x - g x)
  | mul {f g} : IsPoly K f → IsPoly K g → IsPoly K (fun x => f x * g x)
  | pow {f} (n : Nat) : IsPoly K f → IsPoly K (fun x => f x ^ n)

/-- The only analytic hypothesis used here. It holds in any real closed field. -/
def PolyIVT (K : Type) [Field K] [LT K] : Prop :=
  ∀ f : K → K, IsPoly K f → f 0 < 0 → 0 < f 1 →
    ∃ x : K, 0 < x ∧ x < 1 ∧ f x = 0

theorem aniso : Aniso K := by
  intro x y h
  have h1 := OrderedRing.sq_nonneg (a:=x)
  have h2 := OrderedRing.sq_nonneg (a:=y)
  have hxx : x*x=0 := by grind
  have hyy : y*y=0 := by grind
  grind

omit [IsCharP K 0] in
theorem hasSeed (ivt : PolyIVT K) : Nonempty (Seed K) := by
  have hp : IsPoly K cyc := by
    unfold cyc
    repeat' first | apply IsPoly.ident | apply IsPoly.const | apply IsPoly.sum
                  | apply IsPoly.sub | apply IsPoly.mul | apply IsPoly.pow
  obtain ⟨c,hc,hc1,hc0⟩ := ivt cyc hp (by unfold cyc; grind) (by unfold cyc; grind)
  have h1 := OrderedRing.mul_lt_mul_of_pos_right hc1 hc
  have h2 := OrderedRing.mul_pos hc hc
  have hq : IsPoly K (fun s => c*c+s*s-1) := by
    exact .sub (.sum (.const (c*c)) (.mul .ident .ident)) (.const 1)
  obtain ⟨s,_,_,hs⟩ := ivt _ hq (by grind) (by grind)
  exact ⟨⟨c,s,by grind,hc0⟩⟩

theorem lower_ivt (ivt : PolyIVT K) : @Lower K (coord aniso) 55 := by
  obtain ⟨r⟩ := hasSeed ivt
  exact lower aniso r

#print axioms lower_ivt
end Circles.Ellipse

