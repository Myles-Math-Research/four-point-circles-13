/- SPDX-License-Identifier: MIT -/
import compatFrame
import searchRealized
import CirclesRatios

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

structure Formula (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K

variable {K : Type} [Field K]

def Formula.good (p : Formula K) : Prop :=
  (p.f ≠ 0 ∧ p.g = 0) ∨ (p.c = 0 ∧ p.d = 0 ∧ p.e = 0 ∧ p.a*p.g ≠ p.b*p.f)

def Formula.top (p : Formula K) (x : K) : K :=
  p.a + x * (p.b + x * (p.c + x * (p.d + x*p.e)))

def Formula.bottom (p : Formula K) (x : K) : K := p.f + x*p.g

def Formula.get (p : Formula K) (x : K) : K := p.top x / p.bottom x

def Formula.ident (p : Formula K) (n u t : K) : Prop :=
  p.a*u^4 + p.b*n*u^3 + p.c*n^2*u^2 + p.d*n^3*u + p.e*n^4 =
  (p.f*u^4 + p.g*n*u^3)*t

theorem Formula.extract {p : Formula K} {n u t : K}
    (h : p.good) (e : p.ident n u t) (hu : u ≠ 0) :
    p.bottom (n/u) ≠ 0 ∧ p.get (n/u) = t := by
  have hz : n/u*u = n := Field.div_mul_cancel hu
  generalize hx : n/u = x at *
  have id : p.top x = p.bottom x * t := by
    have ee : p.top x*u^4 = p.bottom x*t*u^4 := by
      rw [← hz] at e
      unfold Formula.ident at e
      unfold Formula.top Formula.bottom
      grind
    grind
  have hn : p.bottom x ≠ 0 := by
    unfold Formula.good at h
    unfold Formula.top Formula.bottom at id
    unfold Formula.bottom
    grind
  refine ⟨hn, ?_⟩
  have hq : p.get x*p.bottom x = p.top x := Field.div_mul_cancel hn
  grind

def Model.br (m : Model) (r : V) (t : K) (i j : Nat) : K :=
  d3 (m.points t r) (m.points t (m.pivot r i)) (m.points t (m.pivot r j))

def Model.num (m : Model) (r : V) (t : K) (i : Nat) : K :=
  m.br r t i 0 * m.br r t 2 1

def Model.den (m : Model) (r : V) (t : K) (i : Nat) : K :=
  m.br r t i 1 * m.br r t 2 0

def Model.ratio (m : Model) (r : V) (t : K) (i : Nat) : K :=
  m.num r t i / m.den r t i

end Circles.Space.Retained

