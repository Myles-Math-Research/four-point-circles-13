/- SPDX-License-Identifier: MIT
Finite mixed (free on left, discrete on right) test. All quantities
are scaled integers or remainders modulo a monic quintic.
-/
import globalTransfer
import compatOps
import globalEuclid

namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve P5
attribute [local instance] Lean.Grind.Ring.intCast

abbrev Mat := List (List Z)

def matrix (B : Mark) : Mat :=
  let ix := List.range (B.1.blocks B.2).length
  ix.map fun i => ix.map fun j => B.1.polyBr B.2 i j

def entry (M : Mat) (s : List Nat) (i j : Nat) : Z :=
  let u := (s[i]?).getD 0
  let v := (s[j]?).getD 0
  ((((M[u]?).getD [])[v]?).getD zero)

def pair (M : Mat) (c : Z) (s : List Nat) (k : Nat) : Z × Z :=
  let D := entry M s
  (mul c (D k 0) (D 2 1),mul c (D k 1) (D 2 0))

def quartic (c n d : Z) : Z × Z × Z × Z × Z :=
  let x := mul c n n
  let y := mul c n d
  let z := mul c d d
  (mul c z z,mul c z y,mul c x z,mul c x y,mul c x x)

def combine (p : Z) (a : Z × Z × Z × Z × Z) : Z :=
  add (scale p.1 a.1) (add (scale p.2.1 a.2.1) (add (scale p.2.2.1 a.2.2.1)
    (add (scale p.2.2.2.1 a.2.2.2.1) (scale p.2.2.2.2 a.2.2.2.2))))

def obstruction (c : Z) (p q : Z × Z) (r : Rule) :=
  let a := quartic c p.1 p.2
  P5.det2 c (combine r.2.1 a) (combine r.2.2 a) q.1 q.2

def blocked (M : Mat) (c : Z) (s : List Nat) (rs : List Rule) : Bool :=
  let p := pair M c s 3
  rs.any fun r => nonzero c (obstruction c p (pair M c s r.1) r)

def poly (c : Z) : List Int → Z
  | [] => zero
  | a::l => add (scale a one) (shift c (poly c l))

def sameMark (a b : Mark) := a.1.rank == b.1.rank && a.2 == b.2

def inverseOK (c : Z) (f : Four) (p : Z × Z) (e : MatchRow) : Bool :=
  let u := add (scale f.1 p.2) (scale f.2.1 p.1)
  let v := add (scale f.2.2.1 p.2) (scale f.2.2.2 p.1)
  nonzero c (poly c e.V) && vanish c (poly c e.g) &&
    vanish c (P5.det2 c u v (poly c e.U) (poly c e.V))

def approve (A B : Mark) (s : List Nat) (p : Z × Z) (e : MatchRow) : Bool :=
  sameMark e.a A && sameMark e.b B && e.sigma == s && B.1.unit == 1 &&
    inverseOK B.1.modulus (coeffs A) p e

def runPair (A : Mark × List Rule) (B : Mark) : Bool :=
  let M := matrix B
  let c := B.1.modulus
  (orders (A.1.1.sizes A.1.2) (B.1.sizes B.2)).all fun s =>
    blocked M c s A.2 || fd.any (approve A.1 B s (pair M c s 3))

def mixedCheck := profiles.all fun A => (marks false).all (runPair A)

end Circles.Space.Retained.FD

