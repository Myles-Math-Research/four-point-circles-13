/- SPDX-License-Identifier: MIT
   Specialization of a polynomial determinant certificate.
   The raw chart parameter in the second projection is y. -/
import TwoCentersGlue
import exactFFPoly
import compatOps

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained Classify.Twelve
open FreeFree
attribute [local instance] Lean.Grind.Ring.intCast

namespace Witness
variable {K : Type} [Field K]

/-- Eliminate the constant coefficient using g(y) = 0. No square-free or
    irreducibility hypotheses on g are needed. -/
def step (b : Int) (bs : Poly) : Nat → Poly → Bool
  | 0, p => p.all (· == 0)
  | _+1, [] => true
  | n+1, a::p =>
    if a == 0 then step b bs n p
    else step b bs n (sub (scale b p) (scale a bs))

def zero (g p : Poly) : Bool :=
  match g with
  | [] => p.all (· == 0)
  | b::bs => b != 0 && step b bs p.length p

theorem step_sound {y : K} {b : Int} {bs : Poly} (he : ev (b::bs) y = 0)
    (hb : (b:K) ≠ 0) {n : Nat} {p : Poly} (ht : step b bs n p = true) :
    ev p y = 0 := by
  induction n generalizing p with
  | zero => exact eval_zero ht y
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      rw [step] at ht
      split at ht
      · rename_i h
        have eq := beq_iff_eq.mp h
        rw [ev,eq,ih ht]
        grind
      · have e := ih ht
        rw [eval_sub,eval_scale,eval_scale] at e
        rw [ev] at he ⊢
        grind

theorem zero_sound [IsCharP K 0] {g p : Poly} {y : K}
    (he : ev g y = 0) (ht : zero g p = true) : ev p y = 0 := by
  cases g with
  | nil => exact eval_zero ht y
  | cons b bs =>
    simp only [zero,Bool.and_eq_true,bne_iff_ne] at ht
    exact step_sound he (by simpa [IsCharP.intCast_eq_zero_iff 0] using ht.1) ht.2

def coeff (p : P5.Z) : Poly := [p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2]
theorem ev_coeff (x : K) (p : P5.Z) : ev (coeff p) x = P5.eval x p := by
  simp only [coeff,ev,P5.eval]
  grind

def chart (m : Model) (U V' : Poly) (u : V) : Triple Poly :=
  let f (z : P5.Z) := hom (scale m.unit U) V' (coeff z)
  let p := m.polys u
  (f p.1,f p.2.1,f p.2.2)

theorem at_chart {U V' : Poly} {x y : K} (hne : ev V' y ≠ 0) (he : x * ev V' y = ev U y)
    (m : Model) (u : V) :
    let p := chart m U V' u
    (ev p.1 y,ev p.2.1 y,ev p.2.2 y) =
      ExactNormalize.scalar ((ev V' y)^4 * m.factor) (m.points x u) := by
  have eq : m.arg x * ev V' y = ev (scale m.unit U) y := by
    rw [eval_scale,Model.arg]
    grind
  have h (z : P5.Z) : ev (hom (scale m.unit U) V' (coeff z)) y =
      (ev V' y)^4 * P5.eval (m.arg x) z := by
    have a := eval_hom eq (coeff z)
    rw [ev_coeff] at a
    change ev V' y * _ = (ev V' y)^5 * _ at a
    rw [show (5:Nat) = 4+1 from rfl,Semiring.pow_succ] at a
    grind
  have f := m.poly_rep x u
  simp only [chart,h,Model.represents,ExactNormalize.scalar,Prod.mk.injEq] at f ⊢
  grind

def det (p q r : Triple Poly) : Poly :=
  let minor (s t : Poly × Poly) := sub (mul s.1 t.2) (mul s.2 t.1)
  add (sub (mul p.1 (minor q.2 r.2)) (mul q.1 (minor p.2 r.2))) (mul r.1 (minor p.2 q.2))

def value (y : K) (p : Triple Poly) : Triple K := (ev p.1 y,ev p.2.1 y,ev p.2.2 y)

theorem at_det (p q r : Triple Poly) (y : K) :
    ev (det p q r) y = ExactNormalize.vol (value y p) (value y q) (value y r) := by
  simp only [det,value,eval_add,eval_sub,eval_mul,ExactNormalize.vol]
  grind

def normalize (r a b c p : Triple Poly) : Triple Poly :=
  (mul (det r p b) (det r a c), mul (det r a p) (det r c b),
   mul (det a b p) (det r a b))

theorem at_normalize (r a b c p : Triple Poly) (y : K) :
    value y (normalize r a b c p) =
      MarkFormula.raw (value y r) (value y a) (value y b) (value y c) (value y p) := by
  simp only [value,normalize,eval_mul,at_det,MarkFormula.raw]

theorem vol_scaled (u : K) (a b c : Triple K) :
    ExactNormalize.vol (ExactNormalize.scalar u a) (ExactNormalize.scalar u b)
      (ExactNormalize.scalar u c) = u^3 * ExactNormalize.vol a b c := by
  simp only [ExactNormalize.scalar,ExactNormalize.vol]
  grind

def rawPoly (m : Model) (r : V) (U V' : Poly) (i j k : Nat) (u : V) : Triple Poly :=
  let p := chart m U V'
  normalize (p r) (p (m.pivot r i)) (p (m.pivot r j)) (p (m.pivot r k)) (p u)

theorem at_raw [IsCharP K 0] {U V' : Poly} {x y : K}
    (hne : ev V' y ≠ 0) (he : x * ev V' y = ev U y)
    (m : Model) (r : V) (i j k : Nat) (u : V) :
    ∃ s : K, s ≠ 0 ∧ value y (rawPoly m r U V' i j k u) =
      ExactNormalize.scalar s (raw m r x i j k u) := by
  have a (p : V) : value y (chart m U V' p) =
      ExactNormalize.scalar ((ev V' y)^4 * m.factor) (m.points x p) := at_chart hne he _ _
  let z := (ev V' y)^4 * m.factor
  refine ⟨z^3 * z^3,?_,?_⟩
  · have hz : (m.factor : K) ≠ 0 := m.factor_ne
    have h4 := pow_ne hne 4
    have hz' : z ≠ 0 := by unfold z; grind
    have := pow_ne hz' 3
    grind
  · simp only [rawPoly,at_normalize,a,raw,MarkFormula.raw,vol_scaled]
    unfold z
    generalize ((ev V' y)^4 * m.factor : K) = w
    simp only [ExactNormalize.scalar,Prod.mk.injEq]
    grind

end Witness

namespace Reduced
open Witness
variable {K : Type} [Field K]
variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing} {e : MatchRow}
    {D : Reduced}

def pick {α : Type} (s : Bool) (p : Triple α) : α := if s then p.1 else p.2.1

def resize (D : Reduced) (p : Poly) := hom [0,D.k] [1] p

theorem at_resize (D : Reduced) (p : Poly) (y : K) :
    ev (D.resize p) y = ev p (D.arg y) := by
  have h : D.arg y * ev [1] y = ev [0,D.k] y := by simp only [arg,ev]; grind
  have g := eval_hom h p
  have hn : ev [1] y = 1 := by simp only [ev]; grind
  rw [hn,Semiring.one_pow] at g
  unfold resize
  grind

def expanded (D : Reduced) (u v : V) := vect D.resize (D.point u v)

def X (e : MatchRow) (u : V) : Triple Poly :=
  rawPoly e.a.1 e.a.2 e.U e.V 0 1 2 u

def Y (e : MatchRow) (v : V) : Triple Poly :=
  rawPoly e.b.1 e.b.2 [0,1] [1] (e.sigma[0]?.getD 0) (e.sigma[1]?.getD 0)
    (e.sigma[2]?.getD 0) v

def align (g : Poly) (s : Bool) (p : Vec Poly) (L R : Triple Poly) : Bool :=
  let a := pick s (p.1,p.2.1,p.2.2.1)
  let test (h z t : Poly) := zero g (sub (mul h t) (mul a z))
  let l := pick s L
  let r := pick s R
  test p.1 L.1 l && test p.2.1 L.2.1 l && test p.2.2.1 L.2.2 l && test p.2.2.2 R.2.2 r

def agree (D : Reduced) (e : MatchRow) : Bool :=
  let blocks := e.a.1.blocks e.a.2
  (List.finRange blocks.length).all (fun s =>
    let atB := e.sigma[s.val]?.getD 0
    blocks[s.val].all (fun u =>
      let L := X e u
      ((e.b.1.blocks e.b.2)[atB]?.getD []).all (fun v =>
        align e.g (select e.a.1 e.a.2 u) (D.expanded u v) L (Y e v))))

theorem slot (ha : D.agree e = true) (hv : e.Valid H) {u : V} (h : u ≠ T.left.root) :
    align e.g (select e.a.1 e.a.2 u) (D.expanded u (T.sync u)) (X e u) (Y e (T.sync u)) = true := by
  obtain ⟨s,hs⟩ := T.left.has h
  have ht := (H.maps s u).mp hs
  have hl : s.val < (e.a.1.blocks e.a.2).length := by rw [hv.1]; exact s.isLt
  have hm : u ∈ (e.a.1.blocks e.a.2)[s.val] := by
    simp only [hv.1]
    exact hs
  have hn : T.sync u ∈ ((e.b.1.blocks e.b.2)[e.sigma[s.val]?.getD 0]?.getD []) := by
    rw [hv.2.1,hv.2.2.1]
    simp only [Option.getD_some,List.getElem?_eq_getElem (H.perm s).isLt]
    exact ht
  have t := List.all_eq_true.mp ha ⟨s.val,hl⟩ (List.mem_finRange _)
  have z := List.all_eq_true.mp t u hm
  exact List.all_eq_true.mp z _ hn

theorem at_pick (s : Bool) (p : Triple Poly) (y : K) :
    ev (pick s p) y = ExactNormalize.pivot s (value y p) := by
  cases s <;> rfl

theorem pivot_scale (s : Bool) (k : K) (p : Triple K) :
    ExactNormalize.pivot s (ExactNormalize.scalar k p) = k * ExactNormalize.pivot s p := by
  cases s <;> rfl

open ExactNormalize (pivot scalar)
theorem align_sound [IsCharP K 0] {g : Poly} {y : K}
    {s : Bool} {p : Vec Poly} {L R : Triple Poly} {A B : Triple K} {k l : K}
    (h : align g s p L R = true) (hg : ev g y = 0)
    (hl : value y L = scalar k A) (hr : value y R = scalar l B)
    (hk : k ≠ 0) (hm : l ≠ 0)
    (hne : pivot s (dropA (join s A B)) ≠ 0) :
    ∃ c : K, vect (fun f => ev f y) p = smul4 c (join s A B) := by
  let z := ev (pick s (p.1,p.2.1,p.2.2.1)) y
  have base : pivot s (dropA (join s A B)) = pivot s A * pivot s B := by
    cases s <;> rfl
  rw [base] at hne
  let a := pivot s A
  let b := pivot s B
  have ct : a*b ≠ 0 := hne
  have eq : z/(a*b) * (a*b) = z := Field.div_mul_cancel ct
  have use {w t r : Poly} (q :
      zero g (sub (mul w r) (mul (pick s (p.1,p.2.1,p.2.2.1)) t)) = true) :
      ev w y * ev r y = z * ev t y := by
    have e := zero_sound hg q
    rw [eval_sub,eval_mul,eval_mul] at e
    unfold z
    grind
  simp only [align,Bool.and_eq_true] at h
  have e1 := use h.1.1.1
  have e2 := use h.1.1.2
  have e3 := use h.1.2
  have e4 := use h.2
  rw [at_pick,hl,pivot_scale] at e1 e2 e3
  rw [at_pick,hr,pivot_scale] at e4
  simp only [value,scalar,Prod.mk.injEq] at hl hr
  refine ⟨z/(a*b),?_⟩
  simp only [vect,smul4,join,Prod.mk.injEq]
  unfold a b at eq ct ⊢
  grind

theorem out_hit [IsCharP K 0] (ha : D.agree e = true) (hv : e.Valid H)
    (hr : Realizes e T) {u : V} (h : u ≠ T.left.root) :
    ∃ c : K, D.out T.right.param T.sync u.castSucc = smul4 c (inferred e T u.castSucc) := by
  have hn : u ≠ e.a.2 := by rw [hv.1]; exact h
  obtain ⟨k,hk,left⟩ := at_raw hv.2.2.2.1 hv.2.2.2.2.1 e.a.1 e.a.2 0 1 2 u
  have one : ev [1] T.right.param ≠ 0 := by simp only [ev]; grind
  have py : T.right.param * ev [1] T.right.param = ev [0,1] T.right.param := by
    simp only [ev]; grind
  obtain ⟨l,hl,right⟩ := at_raw one py e.b.1 e.b.2 (e.sigma[0]?.getD 0) (e.sigma[1]?.getD 0)
    (e.sigma[2]?.getD 0) (T.sync u)
  have hp := hr.piv u hn
  unfold inferred at hp ⊢
  rw [external hn] at hp ⊢
  obtain ⟨c,hc⟩ := align_sound (slot ha hv h) hv.2.2.2.2.2 left right hk hl hp
  refine ⟨c,?_⟩
  unfold leftRaw rightRaw
  rw [← hc]
  simp only [out,expanded,vect,at_resize,rows,Fin.val_castSucc,dite_eq_left u.isLt]

end Reduced

end Circles.TwoCenters
