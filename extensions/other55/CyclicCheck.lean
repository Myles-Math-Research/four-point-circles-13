/- SPDX-License-Identifier: MIT
   A check using only reduction of closed terms for 13 cyclic labels.
   The rows list four-element subsets in decreasing label order. -/
import Std

namespace Other55.Cyclic
abbrev Block := Nat × Nat × Nat × Nat
def V := List.range 13
def pairs : List (Nat × Nat) := V.flatMap fun i => (List.range i).map fun j => (i,j)
def allFour : List Block := V.flatMap fun i => (List.range i).flatMap fun j =>
  (List.range j).flatMap fun k => (List.range k).map fun l => (i,j,k,l)
def blocks : List Block :=
  allFour.filter fun b => (b.1+b.2.1+b.2.2.1+b.2.2.2)%13 == 0

def has (q : Block) (i : Nat) : Bool :=
  i == q.1 || i == q.2.1 || i == q.2.2.1 || i == q.2.2.2
def deg (i : Nat) : Nat := (blocks.filter fun q => has q i).length
def codeg (i j : Nat) : Nat := (blocks.filter fun q => has q i && has q j).length

theorem sizes : allFour.length = 715 ∧ blocks.length = 55 := by decide +kernel
theorem degrees : V.map deg = 16 :: List.replicate 12 17 := by decide +kernel

def heavy (i j : Nat) : Bool := (i+j)%13 == 0 || (3*i+j)%13 == 0 || (i+3*j)%13 == 0
theorem codegrees :
    (pairs.all fun p => codeg p.1 p.2 == if heavy p.1 p.2 then 5 else 4) = true ∧
    (pairs.filter fun p => heavy p.1 p.2).length = 18 := by decide +kernel

def unused (i j : Nat) : Bool :=
  ((j+13-i)%13) >= 4
def common (i : Nat) := pairs.filter fun p =>
  unused i p.1 && unused i p.2 && ((2*i+3+p.1+p.2)%13 == 0)
theorem common_complements : (V.all fun i => (common i).length >= 2) = true := by
  decide +kernel

#print axioms sizes
#print axioms degrees
#print axioms codegrees
#print axioms common_complements
end Other55.Cyclic
