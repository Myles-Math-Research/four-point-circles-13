/- SPDX-License-Identifier: MIT
   Coordinates for checking determinants away from both centers.
   Polynomials are stored in increasing order, including the empty zero. -/
import CirclesTable
import compatRing

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained Classify.Twelve
attribute [local instance] Lean.Grind.Ring.intCast

abbrev Poly := List Int

structure Reduced where
  L : List (Triple Poly)
  W : List Poly
  k : Int
  modulus : Poly

namespace Reduced
variable (D : Reduced)

def point (u v : V) : Vec Poly :=
  let p := D.L[u.val]?.getD ([],[],[])
  (p.1,p.2.1,p.2.2,D.W[v.val]?.getD [])

def rows (f : V → V) (u : Idx) : Vec Poly :=
  if h : u.val < 12 then
    let v : V := ⟨u.val,h⟩
    D.point v (f v)
  else ([],[],[],[])

def vect {A B : Type} (g : A → B) (p : Vec A) : Vec B :=
  (g p.1,g p.2.1,g p.2.2.1,g p.2.2.2)

def take5 (p : Poly) : P5.Z :=
  (p[0]?.getD 0,p[1]?.getD 0,p[2]?.getD 0,p[3]?.getD 0,p[4]?.getD 0)

def fixed : Bool := !D.modulus.isEmpty
def red : P5.Z := take5 (List.replicate (6 - D.modulus.length) 0 ++ D.modulus.map (fun n => -n))
def five (f : V → V) (u : Idx) : Vec P5.Z := vect take5 (D.rows f u)

variable {K : Type} [Field K]

def arg (y : K) : K := (D.k : K) * y
def out (y : K) (f : V → V) (u : Idx) : Vec K :=
  vect (fun p => ev p (D.arg y)) (D.rows f u)

end Reduced
end Circles.TwoCenters
