/- SPDX-License-Identifier: MIT -/
import searchOrbit
namespace Circles.Space.Retained
open Classify.Twelve

def hits (r : V) (q : Tri) : Bool := r == q.1 || r == q.2.1 || r == q.2.2

/-- Number of exact projected triples on the opposite root. -/
def Model.joint (m : Model) (r : V) : Nat := (m.table.filter (hits r)).length

def Model.occupied (m : Model) (u v w : V) : Bool :=
  m.table.contains (sort3 u v w) ||
  (m.extra.contains u && m.extra.contains v && m.extra.contains w)

def forbidden (m n : Model) (sync : V → V) (u v w : V) : Bool :=
  m.occupied u v w || n.occupied (sync u) (sync v) (sync w)

def down (x : Idx) : V := Fin.ofNat 12 x.val

def avoid (z : Idx) (q : Block Idx) : Bool :=
  z != q.1 && z != q.2.1 && z != q.2.2.1 && z != q.2.2.2

/-- Labels 0 through 11 are the first model's labels. The first center
    is 12 and the second center is the label r. -/
def remain (m n : Model) (r : V) (sync : V → V) (q : Block Idx) : Bool :=
  let a := down q.1
  let b := down q.2.1
  let c := down q.2.2.1
  let d := down q.2.2.2
  avoid 12 q && avoid r.castSucc q &&
    !(forbidden m n sync a b c) && !(forbidden m n sync a b d) &&
    !(forbidden m n sync a c d) && !(forbidden m n sync b c d)

end Circles.Space.Retained

