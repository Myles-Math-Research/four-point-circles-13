/- SPDX-License-Identifier: MIT
  A large-integer check of a low-coefficient pseudo-division.
  The mass bound follows the approach of searchPacked.lean. -/
import TwoCentersSafe
namespace Circles.TwoCenters.Kernel
open Space Space.Retained Classify.Twelve FreeFree

def base : Nat := 2^2304

def val : Z → Int
  | [] => 0
  | a::p => a + (base:Int)*val p

def mass : Z → Nat
  | [] => 0
  | a::p => a.natAbs + mass p

abbrev P := Int × Nat × Nat

def pack (p : Z) : P := (val p,mass p,p.length)
def plus (a b : P) : P := (a.1+b.1,a.2.1+b.2.1,max a.2.2 b.2.2)
def minus (a b : P) : P := (a.1-b.1,a.2.1+b.2.1,max a.2.2 b.2.2)
def times (a b : P) : P := (a.1*b.1,a.2.1*b.2.1,a.2.2+b.2.2)
def factor (a : Int) (p : P) : P := (a*p.1,a.natAbs*p.2.1,p.2.2)
def power (p : P) : Nat → P
  | 0 => pack [1]
  | n+1 => times (power p n) p
def homogeneous (u v : P) : Z → P
  | [] => pack []
  | a::p => plus (factor a (power v p.length)) (times u (homogeneous u v p))

def acceptsCode (g : Z) (p : P) : Bool :=
  match g with
  | [] => p.1 == 0 && decide (p.2.1 < base)
  | b::bs =>
    let bound := (mass g * b.natAbs)^p.2.2 * p.2.1
    b != 0 && decide (bound < base) &&
      decide (bound * base^(bs.length-1) < (val g).natAbs) &&
      p.1 % val g == 0

def asPoint (m : Model) (U V' : Z) (u : V) : Triple P :=
  let f (z : P5.Z) := homogeneous (factor m.unit (pack U)) (pack V') (Witness.coeff z)
  let p := m.polys u
  (f p.1,f p.2.1,f p.2.2)

def det (p q r : Triple P) : P :=
  let minor (s t : P × P) := minus (times s.1 t.2) (times s.2 t.1)
  plus (minus (times p.1 (minor q.2 r.2)) (times q.1 (minor p.2 r.2))) (times r.1 (minor p.2 q.2))

def normalize (r a b c p : Triple P) : Triple P :=
  (times (det r p b) (det r a c), times (det r a p) (det r c b),
   times (det a b p) (det r a b))

def raw (m : Model) (r : V) (U V' : Poly) (i j k : Nat) (u : V) : Triple P :=
  let p := asPoint m U V'
  normalize (p r) (p (m.pivot r i)) (p (m.pivot r j)) (p (m.pivot r k)) (p u)

def X (e : MatchRow) (u : V) : Triple P :=
  raw e.a.1 e.a.2 e.U e.V 0 1 2 u

def Y (e : MatchRow) (v : V) : Triple P :=
  raw e.b.1 e.b.2 [0,1] [1] (e.sigma[0]?.getD 0) (e.sigma[1]?.getD 0)
    (e.sigma[2]?.getD 0) v

def expanded (D : Reduced) (u v : V) :=
  Reduced.vect (homogeneous (pack [0,D.k]) (pack [1])) (D.point u v)

def align (g : Poly) (s : Bool) (p : Vec P) (L R : Triple P) : Bool :=
  let a := Reduced.pick s (p.1,p.2.1,p.2.2.1)
  let test (h z t : P) := acceptsCode g (minus (times h t) (times a z))
  let l := Reduced.pick s L
  let r := Reduced.pick s R
  test p.1 L.1 l && test p.2.1 L.2.1 l && test p.2.2.1 L.2.2 l && test p.2.2.2 R.2.2 r

def agree (D : Reduced) (e : MatchRow) : Bool :=
  let blocks := e.a.1.blocks e.a.2
  (List.finRange blocks.length).all (fun s =>
    let atB := e.sigma[s.val]?.getD 0
    blocks[s.val].all (fun u =>
      let L := X e u
      ((e.b.1.blocks e.b.2)[atB]?.getD []).all (fun v =>
        align e.g (select e.a.1 e.a.2 u) (expanded D u v) L (Y e v))))

def quick (i : Nat) := agree (atIndex i) (atPair i) &&
  (!(atIndex i).fixed || (atIndex i).bounded (atPair i))

theorem appendAll {xs ys : List Nat} (hx : xs.all quick = true) (hy : ys.all quick = true) :
    (xs ++ ys).all quick = true := by
  rw [List.all_append,hx,hy]; rfl

end Circles.TwoCenters.Kernel
