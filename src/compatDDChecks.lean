/- SPDX-License-Identifier: MIT -/
import compatDDData
import globalSound

namespace Circles.Space.Retained.DD
open Lean.Grind Classify.Twelve P5
attribute [local instance] Lean.Grind.Ring.intCast

def atFour (A : Mark) (a b c d : Nat) : Z × Z :=
  let f := A.1.polyBr A.2
  let p := mul A.1.modulus
  (p (f d a) (f c b),p (f d b) (f c a))

def ix (s : List Nat) (i : Nat) := s[i]?.getD 0

def permFour (B : Mark) (s : List Nat) (a b c d : Nat) :=
  atFour B (ix s a) (ix s b) (ix s c) (ix s d)

def ordered (A : Mark) (u : Z × Z) (p : Tag) : Z :=
  testRoot A.1.modulus p.1 (scale p.2 u.1) u.2

def reject (A B : Mark) (s : List Nat) (a b c d : Nat) (p : Tag) :=
  decide (a < b ∧ b < c ∧ c < d ∧ d < (A.1.blocks A.2).length) &&
  vanish A.1.modulus (ordered A (atFour A a b c d) p) &&
  nonzero B.1.modulus (ordered B (permFour B s a b c d) p)

/-- The common scale is L to the length of the coefficient list, with
    L the leading coefficient of the original univariate constraint. -/
def weight (L : Int) : List Int → Int
  | [] => 1
  | _::l => L * weight L l

def rewritePoly (B : Mark) : List Int → Z
  | [] => zero
  | a::l => add (scale (a * weight B.1.unit (a::l)) one)
                  (shift B.1.modulus (rewritePoly B l))

def evaluate (A : Mark) (uv ab : Z × Z) : Z × Z :=
  let w := FD.quartic A.1.modulus uv.1 uv.2
  (FD.combine ab.1 w, FD.combine ab.2 w)

def leftOK (A : Mark) (u : Z × Z) :=
  vanish A.1.modulus (sub (scale A.1.unit u.1) (shift A.1.modulus u.2))

def rightOK (B : Mark) (v : Z × Z) (e : MatchRow) :=
  let m := B.1.modulus
  let U := scale (weight B.1.unit e.V) (rewritePoly B e.U)
  let V := scale (weight B.1.unit e.U) (rewritePoly B e.V)
  nonzero m v.2 && nonzero m V && vanish m (rewritePoly B e.g) &&
    vanish m (P5.det2 m v.1 v.2 U V)

def accept (A B : Mark) (s : List Nat) (ab : Z × Z) :=
  let u := evaluate A (atFour A 0 1 2 3) ab
  let v := evaluate B (permFour B s 0 1 2 3) ab
  leftOK A u && dd.any fun e =>
    decide (e.a = A ∧ e.b = B ∧ e.sigma = s) && rightOK B v e

def check (k : Case) : Witness → Bool
  | .inl (a,b,c,d,p) => reject k.1 k.2.1 k.2.2 a b c d p
  | .inr ab => accept k.1 k.2.1 k.2.2 ab

def allChecked : List Case → List Witness → Bool
  | [], [] => true
  | a::as', b::bs => check a b && allChecked as' bs
  | _, _ => false

theorem obtain_witness {L : List Case} {W : List Witness} {k : Case}
    (h : allChecked L W = true) (hk : k ∈ L) : ∃ w, check k w = true := by
  induction L generalizing W with
  | nil => cases hk
  | cons a L ih =>
    cases W with
    | nil => contradiction
    | cons b W =>
      rw [allChecked,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hk with e|e
      · subst k; exact ⟨b,h.1⟩
      · exact ih h.2 e

theorem replay : allChecked candidates instructions = true := by native_decide
#print axioms replay
end Circles.Space.Retained.DD

