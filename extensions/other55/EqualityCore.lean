/- SPDX-License-Identifier: MIT
   Local obstructions and the integer equality argument.
   All incidence and additive counting hypotheses are explicit. -/
import Std

namespace Other55
open Lean.Grind

abbrev Vec (K : Type) := K × K × K × K
section
variable {K : Type} [Field K]

def d3 (x y z : K × K × K) : K :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) -
  x.2.1*(y.1*z.2.2-y.2.2*z.1) +
  x.2.2*(y.1*z.2.1-y.2.1*z.1)

def d4 (x y z w : Vec K) : K :=
    x.1*d3 y.2 z.2 w.2 - y.1*d3 x.2 z.2 w.2 +
    z.1*d3 x.2 y.2 w.2 - w.1*d3 x.2 y.2 z.2
end

/-- The last four incidence equations in the putative dual Fano configuration.
    The other three planes fix the displayed zero coordinates. -/
theorem dualFano {K : Type} [Field K] [IsCharP K 0]
    (a b c u v w : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1357 : d4 (1,0,0,0) (0,0,1,0) (0,b,c,1) (u,v,0,1) = 0)
    (h1256 : d4 (1,0,0,0) (0,1,0,0) (0,b,c,1) (a,0,w,1) = 0)
    (h2367 : d4 (0,1,0,0) (0,0,1,0) (a,0,w,1) (u,v,0,1) = 0) :
    d4 (0,0,0,1) (0,b,c,1) (a,0,w,1) (u,v,0,1) ≠ 0 := by
  simp only [d4,d3] at *
  have h : a=u ∧ b=v ∧ c=w := by grind
  obtain ⟨rfl,rfl,rfl⟩ := h
  have hab : a*b ≠ 0 := by grind
  have habc : a*b*c ≠ 0 := by grind
  grind

def pairs (n : Nat) := n*(n-1)/2
def triples (n : Nat) := n*(n-1)*(n-2)/6

/-- Counting pairs in a family of triples with no repeated pair. -/
def T (n : Nat) := n*((n-1)/2)/3

/-- Counting incidence at pairs in a partial quadruple system.
    The separate bounds for 6, 7, 8 are explained in ADDITIVE.md. -/
def F (n : Nat) : Nat :=
  match n with
  | 6 => 3
  | 7 => 6
  | 8 => 13
  | _ => min (pairs n * ((n-2)/2) / 6) ((17*n+2)/4)

def evenBound (k l : Nat) : Nat :=
  F k + F l + min (pairs k * (l/2)) (pairs l * (k/2))

def aOnly (k l : Nat) := min (triples k) (l*T k)
def oddBound (k l : Nat) : Nat := aOnly k l + aOnly l k

/-- If 55 odd blocks would fit, the large color class violates its
    degree-sum bound even after allowing one vertex of degree 19. -/
theorem parityTable : ∀ j : Fin 6,
    let k := j.val+1
    let l := 13-k
    evenBound k l < 55 ∧ (oddBound k l < 55 ∨ 17*l+2+2*aOnly k l < 165) := by
  decide +kernel

/-- The variables count the blocks of each shape. In the odd case r
    counts blocks with three vertices from the smaller color class. -/
theorem parityImpossible (k l r s : Nat) (hk : 1 ≤ k) (hx : k ≤ l) (hn : k+l=13)
    (h : 55 ≤ evenBound k l ∨
      (55 ≤ r+s ∧ r ≤ aOnly k l ∧ s ≤ aOnly l k ∧ r+3*s ≤ 17*l+2)) : False := by
  have e := parityTable ⟨k-1,by omega⟩
  change evenBound (k-1+1) (13-(k-1+1)) < 55 ∧
      (oddBound (k-1+1) (13-(k-1+1)) < 55 ∨
        17*(13-(k-1+1))+2+2*aOnly (k-1+1) (13-(k-1+1)) < 165) at e
  rw [show k-1+1=k by omega,show 13-k=l by omega] at e
  unfold oddBound at e
  omega

/-- A convenient pointwise form of inclusion-exclusion on the six
    collisions of four entries. All coefficients are integral. -/
private def eqBit {α : Type} [DecidableEq α] (x y : α) : Nat := if x = y then 1 else 0

theorem collision {α : Type} [DecidableEq α] (a b c d : α) :
    (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then 1 else 0)
    + (eqBit a b + eqBit a c + eqBit a d + eqBit b c + eqBit b d + eqBit c d)
    + 6*(eqBit a b*eqBit a c*eqBit a d) =
    1 + (eqBit a b*eqBit c d + eqBit a c*eqBit b d + eqBit a d*eqBit b c)
    + 2*(eqBit a b*eqBit a c + eqBit a b*eqBit a d +
        eqBit a c*eqBit a d + eqBit b c*eqBit b d) := by
  unfold eqBit
  grind

/-- E is the reflected pair deficit, H its diagonal sum, D the sum
    of translation deficits, J the number of two-pair completions,
    U the number of triple completions, W the all-equal solutions. -/
theorem smallDeficit (Q E H D J U W : Nat)
    (hq : 55 ≤ Q) (hj : J ≤ 13) (hu : U ≤ 13)
    (inc : 24*Q + E + 6*(13*13) + 6*W = 13*13*13 + 6*H + 3*J + 8*U)
    (tri : 13*H ≤ E+D) (energy : D ≤ E) : E ≤ 78 ∧ D ≤ 78 := by
  omega

theorem periodNeeded (Q E H D J U W : Nat)
    (hq : 55 ≤ Q) (hj : J ≤ 13) (hu : U ≤ 13)
    (inc : 24*Q + E + 6*(13*13) + 6*W = 13*13*13 + 6*H + 3*J + 8*U)
    (tri : 13*H ≤ E+D) (energy : D ≤ E) (aperiodic : 13*12 ≤ D) : False := by
  have h := smallDeficit Q E H D J U W hq hj hu inc tri energy
  omega

#print axioms dualFano
#print axioms parityTable
#print axioms parityImpossible
#print axioms collision
#print axioms smallDeficit
#print axioms periodNeeded
end Other55
