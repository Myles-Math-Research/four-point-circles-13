/- SPDX-License-Identifier: MIT
Exact arithmetic for the optional two-anchor circle result.
A pair (u,v) denotes u+v*sqrt(3). Columns are X,Y,H,Z. -/
namespace Sources.Pair51
abbrev Num := Int × Int
abbrev Row := Num × Num × Num × Num
abbrev Index := Fin 13
abbrev Block := Index × Index × Index × Index

def add (x y : Num) : Num := (x.1 + y.1, x.2 + y.2)
def sub (x y : Num) : Num := (x.1 - y.1, x.2 - y.2)
def mul (x y : Num) : Num :=
  (x.1*y.1 + 3*x.2*y.2, x.1*y.2 + x.2*y.1)
local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul

def pts : List Row :=
  [
    ((5,-8),(-3,0),(2,-16),(-4,0)),
    ((2,3),(7,4),(31,1),(9,5)),
    ((3,-3),(-1,0),(-11,2),(-1,0)),
    ((6,-3),(0,1),(-6,6),(2,0)),
    ((7,-1),(-1,0),(2,9),(0,1)),
    ((0,0),(2,1),(-2,7),(2,1)),
    ((2,2),(2,1),(6,7),(2,1)),
    ((9,-4),(0,1),(-9,15),(-1,1)),
    ((19,-8),(-1,2),(2,6),(0,2)),
    ((24,-5),(8,7),(16,26),(8,8)),
    ((2,5),(6,3),(20,6),(8,4)),
    ((0,0),(0,0),(1,0),(0,0)),
    ((2,-1),(3,2),(-1,7),(5,3))]

def pt (i : Index) : Row := pts[i.val]'(by exact i.isLt)
def normCheck (x : Row) : Bool :=
  let (a,b,h,z) := x
  h != (0,0) && a ⊠ a ⊞ (-25,16) ⊠ b ⊠ b == h ⊠ z

def minor (a b c d e f g h i : Num) : Num :=
  a ⊠ (e ⊠ i ⊟ f ⊠ h) ⊟ b ⊠ (d ⊠ i ⊟ f ⊠ g) ⊞ c ⊠ (d ⊠ h ⊟ e ⊠ g)

def triple (a b c : Row) : Num :=
  minor a.1 a.2.1 a.2.2.1 b.1 b.2.1 b.2.2.1 c.1 c.2.1 c.2.2.1

def quad (a b c d : Row) : Num :=
  triple a b c ⊠ d.2.2.2 ⊟ triple a b d ⊠ c.2.2.2
  ⊞ triple a c d ⊠ b.2.2.2 ⊟ triple b c d ⊠ a.2.2.2

def indices := List.finRange 13

def triples : List (Index × Index × Index) :=
  indices.flatMap fun i => (indices.filter (i < ·)).flatMap fun j =>
    (indices.filter (j < ·)).map fun k => (i,j,k)

def blocks : List Block :=
  triples.flatMap fun (i,j,k) => (indices.filter (k < ·)).map fun l => (i,j,k,l)

def zeros : List Block :=
  blocks.filter fun (i,j,k,l) => quad (pt i) (pt j) (pt k) (pt l) == (0,0)

def labels (b : Block) : List Index := [b.1,b.2.1,b.2.2.1,b.2.2.2]

def check (L : List Block) : Bool :=
  (L.length == 51) && (L.countP fun b => (labels b).contains 5) == 18 &&
   (L.countP fun b => (labels b).contains 12) == 18 &&
   L.all fun b => L.all fun c =>
     b == c || (labels b).countP (labels c).contains <= 2

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem onQuadric : pts.all normCheck = true := by decide
theorem count : (triples.length,blocks.length) = (286,715) := by decide
theorem noLine : (triples.all fun (i,j,k) =>
    triple (pt i) (pt j) (pt k) != (0,0)) = true := by decide
theorem sharp : check zeros = true := by decide

#print axioms onQuadric
#print axioms count
#print axioms noLine
#print axioms sharp
end Sources.Pair51

namespace Sources.Pair51
open Lean.Grind
variable {K : Type} [Field K]
attribute [local instance] Lean.Grind.Ring.intCast
def value (r : K) (p : Num) : K := (Int.cast p.1:K) + (Int.cast p.2:K)*r

theorem eval_mul [IsCharP K 0] (r : K) (h : r^2 = 3) (x y : Num) :
    value r (mul x y) = value r x * value r y := by
  unfold value mul
  grind

theorem eval_add (r : K) (x y : Num) :
    value r (add x y) = value r x + value r y := by
  unfold value add
  grind

theorem eval_sub (r : K) (x y : Num) :
    value r (sub x y) = value r x - value r y := by
  unfold value sub
  grind

theorem reduceSq (a : Int) (h : a^2 % 3 = 0) : a % 3 = 0 := by
  have ha : (a%3)^2 % 3 = 0 := by
    simp [Int.pow_succ] at h ⊢
    rw [Int.mul_emod] at h
    exact h
  have hb : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  rcases hb with w|w|w
  · exact w
  · rw [w] at ha; contradiction
  · rw [w] at ha; contradiction

theorem cancelSq (a b : Int) (h : a^2 = 3*b^2) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · simp [hb, Int.pow_succ, Int.mul_eq_zero] at h
    exact ⟨h,hb⟩
  have h1 : a % 3 = 0 := reduceSq a (by rw [h,Int.mul_emod]; simp)
  have hx : a=3*(a/3) := by omega
  have h2 : b^2 = 3*(a/3)^2 := by grind
  have h3 : b % 3 = 0 := reduceSq b (by rw [h2,Int.mul_emod]; simp)
  have hy : b=3*(b/3) := by omega
  have h4 : (a/3)^2 = 3*(b/3)^2 := by grind
  have e := cancelSq (a/3) (b/3) h4
  omega
termination_by b.natAbs
decreasing_by omega

theorem evalZero [IsCharP K 0] (r : K) (h : r^2=3) (x : Num) (e : value r x=0) : x=(0,0) := by
  unfold value at e
  have g : ((Int.cast x.1:K)^2) = 3*((Int.cast x.2:K)^2) := by grind
  have q : x.1^2=3*x.2^2 := by
    have hz : (Int.cast (x.1^2 - 3*x.2^2):K)=0 := by grind
    rw [IsCharP.intCast_eq_zero_iff 0] at hz
    simp at hz
    omega
  have eq := cancelSq _ _ q
  exact Prod.ext eq.1 eq.2

#print axioms eval_add
#print axioms eval_sub
#print axioms eval_mul
#print axioms evalZero
end Sources.Pair51

namespace Sources.Pair51
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0]
  [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

omit [IsCharP K 0] in
theorem leftPos (a b : K) (h : 0 < a*b) (w : 0 ≤ b) : 0 < a := by
  by_cases h0 : a ≤ 0
  · have h1 := OrderedRing.mul_le_mul_of_nonneg_right h0 w
    grind
  · grind

theorem metric (r : K) (hr : 0 < r) (h : r^2=3) : 0 < 16*r-25 := by
  have he : (16*r-25)*(16*r+25)=143 := by grind
  apply leftPos _ (16*r+25)
  · rw [he]
    grind
  · grind

theorem at57 (x d : K) (q : x^2+3*x+1=0) (v : 4*d=4935*x+12920) :
    0 < d := by
  have eq : 16*d^2-44140*d+25=0 := by grind
  have h := OrderedRing.sq_nonneg (a:=d)
  grind

theorem at58 (x : K) (q : x^3+4*x^2+4*x+2=0) :
    0 < 62*x^2+219*x+122 := by
  let y := 62*x^2+219*x+122
  have eq : y*((y+7)^2+7947)=98 := by
    unfold y
    grind
  apply leftPos y ((y+7)^2+7947)
  · rw [eq]
    grind
  · have h := OrderedRing.sq_nonneg (a:=y+7)
    grind

theorem at140 (x d : K) (q : x^2+x-1=0) (v : 20*d=5-8*x) :
    0 < d := by
  have eq : 400*d^2-360*d+1=0 := by grind
  have h := OrderedRing.sq_nonneg (a:=d)
  grind

theorem at141 (x d : K) (q : x^2+3*x+1=0) (v : 20*d=3*x+8) :
    0 < d := by
  have eq : 400*d^2-140*d+1=0 := by grind
  have h := OrderedRing.sq_nonneg (a:=d)
  grind

theorem at153 (x d : K) (q : x^2+3*x+1=0) (v : 20*d= -8*x-3) :
    0 < d := by
  have eq : 400*d^2-360*d+1=0 := by grind
  have h := OrderedRing.sq_nonneg (a:=d)
  grind

theorem at154 (x d : K) (q : x^2+x-1=0) (v : 20*d=3*x+5) :
    0 < d := by
  have eq : 400*d^2-140*d+1=0 := by grind
  have h := OrderedRing.sq_nonneg (a:=d)
  grind

#print axioms leftPos
#print axioms metric
#print axioms at57
#print axioms at58
#print axioms at140
#print axioms at141
#print axioms at153
#print axioms at154
end Sources.Pair51
