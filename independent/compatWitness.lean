/- SPDX-License-Identifier: MIT
   Sharpness examples for the separate high-degree plane bound in RP^3.
   Every rank and count below is an exact integer computation. -/
namespace Circles.HighPair

abbrev Row := Int × Int × Int × Int
abbrev PointTable := Fin 13 → Row
abbrev Index := Fin 13

/-- Two anchors of degree 19. Coordinates are homogeneous. -/
def example19 : PointTable :=
  fun i => ([(1,0,0,0), (1,0,1,-2), (-1,-1,-2,8), (-5,1,0,4),
    (5,1,10,-8), (0,1,0,0), (5,1,2,8), (0,1,1,-2), (0,0,1,0),
    (-1,2,5,2), (0,0,0,1), (-5,1,-2,8), (-1,-1,2,0)] : List Row)[i.val]'(by
      exact i.isLt)

/-- Two anchors of degree 18. -/
def example18 : PointTable :=
  fun i => ([(-1,0,0,0), (-4,1,1,-1), (-1,-1,-1,-4), (-2,-1,0,4),
    (-4,0,-1,2), (0,-1,0,0), (0,0,-1,0), (-4,-4,1,4), (4,2,1,1),
    (-4,1,-4,4), (2,-2,-1,0), (0,-1,-2,-2), (0,0,0,-1)] : List Row)[i.val]'(by
      exact i.isLt)

/-- Smaller coordinates with the same extremal degree conditions. -/
def small19 : PointTable :=
  fun i => ([(0,1,0,-1), (0,0,0,1), (1,0,2,2), (1,2,0,-2), (1,2,-2,2),
    (2,-1,2,2), (1,-2,-2,2), (1,0,1,1), (0,2,-2,-1), (2,2,-1,0), (0,0,2,1),
    (1,1,0,-2), (1,-2,2,2)] : List Row)[i.val]'(by exact i.isLt)

def small18 : PointTable :=
  fun i => ([(1,0,0,1), (0,1,-1,0), (1,0,0,-1), (2,0,1,0), (0,0,1,0),
    (1,1,0,1), (2,2,1,-1), (0,2,-1,1), (0,1,1,-1), (1,-1,-2,-2),
    (2,-1,1,-1), (2,1,1,0), (1,1,0,-1)] : List Row)[i.val]'(by exact i.isLt)

def minor (x y z : Int × Int × Int) : Int :=
   x.1 * (y.2.1 * z.2.2 - z.2.1 * y.2.2)
 - y.1 * (x.2.1 * z.2.2 - z.2.1 * x.2.2)
 + z.1 * (x.2.1 * y.2.2 - y.2.1 * x.2.2)

def det (x y z t : Row) : Int :=
   x.1 * minor y.2 z.2 t.2 - y.1 * minor x.2 z.2 t.2
 + z.1 * minor x.2 y.2 t.2 - t.1 * minor x.2 y.2 z.2

def triples : List (Index × Index × Index) :=
  (List.finRange 13).flatMap fun i =>
    ((List.finRange 13).filter fun j => i < j).flatMap fun j =>
      ((List.finRange 13).filter fun k => j < k).map fun k => (i,j,k)

/-- The number of additional labels extending a triple to a dependent quadruple. -/
def extensions (P : PointTable) (i j k : Index) : Nat :=
  ((List.finRange 13).filter (fun l =>
    l != i && l != j && l != k && det (P i) (P j) (P k) (P l) == 0)).length

/-- For every sorted triple, fewer than 10 extensions exhibits an independent
    fourth row. One extension marks precisely the triples on a four-point plane. -/
def tally (P : PointTable) : Bool × Nat × Nat × Nat :=
  triples.foldl (fun (ok,s,d,e) (i,j,k) =>
    let count := extensions P i j k
    let hit := count == 1
    (ok && count < 10, s + hit.toNat,
      d + (hit && (i == 1 || j == 1 || k == 1)).toNat,
      e + (hit && (i == 12 || j == 12 || k == 12)).toNat))
    (true,0,0,0)

def Witness (P : PointTable) (degree : Nat) : Prop :=
  tally P = (true,4*53,3*degree,3*degree)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem all_triples : triples.length = 286 := by decide
theorem tally19 : Witness example19 19 := by unfold Witness; decide
theorem tally18 : Witness example18 18 := by unfold Witness; decide

theorem tallySmall19 : Witness small19 19 := by unfold Witness; decide +kernel
theorem tallySmall18 : Witness small18 18 := by unfold Witness; decide +kernel

#print axioms tallySmall19
#print axioms tallySmall18
#print axioms all_triples
#print axioms tally19
#print axioms tally18
end Circles.HighPair
