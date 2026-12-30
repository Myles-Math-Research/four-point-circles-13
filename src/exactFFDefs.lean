/- SPDX-License-Identifier: MIT
  Standalone integer checker. No geometric modules are needed to replay its finite inputs. -/
namespace Circles.FreeFree
abbrev Z := List Int
def add : Z → Z → Z
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q
def scale (a : Int) (p : Z) : Z := p.map (fun b => a*b)
def sub (p q : Z) := add p (scale (-1) q)
def mul : Z → Z → Z
  | [],_ => []
  | a::p,q => add (scale a q) (0::mul p q)
def pow (p : Z) : Nat → Z
  | 0 => [1]
  | n+1 => mul (pow p n) p

def hom (u v : Z) : Z → Z
  | [] => []
  | a::p => add (scale a (pow v p.length)) (mul u (hom u v p))

def same (p q : Z) := (sub p q).all (· == 0)

abbrev Mark := Nat
abbrev Ratio := Z × Z

structure Data where
  mark : Mark
  bad : Z
  rays : List (List Z)
  coords : List Ratio

def Data.br (B : Data) (i j : Nat) := ((B.rays[i]?).getD [])[j]?.getD []
def Data.cr (A : Data) (i : Nat) := A.coords[i]?.getD ([],[])

def sample (B : Data) (s : List Nat) (i : Nat) : Ratio :=
  let j := fun k : Nat => s[k]?.getD 0
  (mul (B.br (j i) (j 0)) (B.br (j 2) (j 1)),
   mul (B.br (j i) (j 1)) (B.br (j 2) (j 0)))

structure Guess where
  r : Ratio
  factor : Z

def Guess.ok (q : Guess) (R : Ratio) :=
  same (mul q.factor q.r.1) R.1 && same (mul q.factor q.r.2) R.2

/-- The pivot constraint is linear in the first parameter. -/
def checkPivot (L : Ratio) (q : Ratio) (c : Int) (U V : Z) : Bool :=
  match L with
  | ([a,b],[d,e]) =>
    c != 0 && a*e != b*d &&
    same (scale c U) (sub (scale d q.1) (scale a q.2)) &&
    same (scale c V) (sub (scale b q.2) (scale e q.1))
  | _ => false

structure Term where
  i : Nat
  data : Guess
  weight : Z

def Term.ok (A B : Data) (s : List Nat) (p : Term) : Bool :=
  3 ≤ p.i && p.i < s.length && p.data.ok (sample B s p.i) &&
    (A.cr p.i).1.length == (A.cr p.i).2.length

def Term.test (A : Data) (U V : Z) (p : Term) : Z :=
  let r := A.cr p.i
  sub (mul (hom U V r.1) p.data.r.2) (mul (hom U V r.2) p.data.r.1)

def combination (A : Data) (U V : Z) : List Term → Z
  | [] => []
  | p::ps => add (mul p.weight (p.test A U V)) (combination A U V ps)

structure Cert where
  U : Z
  V : Z
  g : Z
  pivot : Guess
  c : Int
  scalar : Int
  leftPow : Nat
  rightPow : Nat
  terms : List Term

def Cert.goal (e : Cert) (A B : Data) : Z :=
  mul (scale e.scalar e.g) (mul (pow B.bad e.rightPow)
    (pow (hom e.U e.V A.bad) e.leftPow))

def Cert.ok (A B : Data) (s : List Nat) (e : Cert) : Bool :=
  3 < s.length && e.pivot.ok (sample B s 3) &&
    checkPivot (A.cr 3) e.pivot.r e.c e.U e.V &&
    e.scalar != 0 && e.terms.all (Term.ok A B s) &&
    same (e.goal A B) (combination A e.U e.V e.terms)

end Circles.FreeFree
