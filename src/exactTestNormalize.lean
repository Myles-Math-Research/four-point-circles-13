/- SPDX-License-Identifier: MIT
   Mark.normalize and pack_points from recheck_pairs.py. -/
import exactNormalize

namespace Circles.MarkFormula
open Lean.Grind Circles.Space Circles.ExactNormalize

variable {K : Type} [Field K]

def raw (r a b c p : V3 K) : V3 K :=
  (vol r p b * vol r a c, vol r a p * vol r c b, vol a b p * vol r a b)

def mark (F : Frame K) (k : K) (p : V3 K) : V3 K :=
  raw (rep F.mat F.kr (0,0,1)) (rep F.mat F.ka (1,0,F.za))
      (rep F.mat F.kb (0,1,F.zb)) (rep F.mat F.kc (1,1,F.zc))
      (rep F.mat k p)

/-- Encode the new global height scale in the already verified shear. -/
def recode (F : Frame K) : Frame K :=
  ⟨((1,0,0),(0,1,0),(0,0,1)),1,1,1,-(F.kr*F.kc)/(F.ka*F.kb),F.za,F.zb,F.zc⟩

theorem scale (F : Frame K) (h : F.valid) :
    (recode F).scale * (F.ka*F.kb) = F.kr*F.kc := by
  have hn : F.ka*F.kb ≠ 0 := by unfold Frame.valid at h; grind
  have hv : -(F.kr*F.kc)/(F.ka*F.kb)*(F.ka*F.kb) = -(F.kr*F.kc) := Field.div_mul_cancel hn
  simp only [Frame.scale,recode,det3,vol]
  grind

theorem valid {F : Frame K} (h : F.valid) : (recode F).valid := by
  have hn : F.ka*F.kb ≠ 0 := by unfold Frame.valid at h; grind
  have hv : -(F.kr*F.kc)/(F.ka*F.kb)*(F.ka*F.kb) = -(F.kr*F.kc) := Field.div_mul_cancel hn
  unfold Frame.valid at h
  simp only [Frame.valid,recode,det3,vol]
  grind

/-- The first two entries differ by one scalar from the shared quotient
    coordinates. The third is the same scalar times the sheared height. -/
theorem formula (F : Frame K) (h : F.valid) (k : K) (p : V3 K) :
    mark F k p = scalar (-F.common k) (p.1,p.2.1,(recode F).height p) := by
  have hh : (recode F).height p * (recode F).scale = p.2.2-F.za*p.1-F.zb*p.2.1 :=
    Field.div_mul_cancel (Frame.scale_ne (valid h))
  have hv : (recode F).height p * (F.kr*F.kc) =
      (p.2.2-F.za*p.1-F.zb*p.2.1)*(F.ka*F.kb) := by
    rw [← scale F h]
    grind
  simp only [mark, raw, rep_vol, scalar, Frame.common, Frame.scale]
  simp only [vol]
  apply Prod.ext
  · grind
  apply Prod.ext
  · grind
  · grind

theorem pivot_ne {F : Frame K} (h : F.valid) {k : K} (hk : k ≠ 0)
    (first : Bool) (p : V3 K) (hp : pivot first p = 1) :
    pivot first (mark F k p) ≠ 0 := by
  rw [formula F h]
  have hne : -F.common k ≠ 0 := by have := Frame.common_ne h hk; grind
  exact (normalized_scalar first (p.1,p.2.1,(recode F).height p) hp hne).1

theorem aligned {F : Frame K} (h : F.valid) {k : K} (hk : k ≠ 0)
    (first : Bool) (p q : V3 K) (hp : pivot first p = 1)
    (u : K) (he : q = scalar u (mark F k p)) :
    q = scalar (pivot first q) (normalize first ((recode F).rawAt k p)) := by
  rw [(normalized _ (valid h) k hk first p hp).2,he,formula F h]
  have hs : pivot first (scalar u (scalar (-F.common k)
      (p.1,p.2.1,(recode F).height p))) = u*(-F.common k) := by
    cases first <;> simp only [pivot,scalar] at * <;> grind
  rw [hs]
  simp only [scalar,Prod.mk.injEq]
  grind

/-- A packed row has two projective charts, each scaled independently.
    The selected pivot is nonzero in the output of the packing. -/
def Packed (F G : Frame K) (p q : Vec K) : Prop :=
  (p = a ∧ q = a) ∨ (p = b ∧ q = b) ∨
  ∃ (k l u v : K) (first : Bool), k ≠ 0 ∧ l ≠ 0 ∧
    pivot first (dropA p) = 1 ∧ pivot first (dropA q) ≠ 0 ∧
    dropA q = scalar u (mark F k (dropA p)) ∧
    dropB q = scalar v (mark G l (dropB p))

theorem row_valid {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {p q : Vec K} (h : Packed F G p q) :
    ValidRow (recode F) (recode G) p q := by
  rcases h with ha | hb | ⟨k,l,u,v,t,hk,hl,hp,hq,h1,h2⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  refine Or.inr (Or.inr ⟨k,l,pivot t (dropA q),t,hk,hl,hq,hp,?_⟩)
  have e := aligned hf hk t (dropA p) (dropA q) hp u h1
  have f := aligned hg hl t (dropB p) (dropB q) hp v h2
  unfold joined
  have hx := congrArg Prod.fst e
  have hy := congrArg (fun z => z.2.1) e
  have hz := congrArg (fun z => z.2.2) e
  have hw := congrArg (fun z => z.2.2) f
  exact Prod.ext hx (Prod.ext hy (Prod.ext hz hw))

theorem determinant {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {x y z t X Y Z T : Vec K}
    (hx : Packed F G x X) (hy : Packed F G y Y)
    (hz : Packed F G z Z) (ht : Packed F G t T) :
    d4 X Y Z T = 0 ↔ d4 x y z t = 0 :=
  det_iff (valid hf) (valid hg) (row_valid hf hg hx) (row_valid hf hg hy)
    (row_valid hf hg hz) (row_valid hf hg ht)

theorem planes {ι : Type} {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {P Q : ι → Vec K} (rows : ∀ i, Packed F G (P i) (Q i))
    {i j k l : ι} (h : NoThree (P i) (P j) (P k)) :
    ExactPlane Q i j k l ↔ ExactPlane P i j k l :=
  exact_equiv (valid hf) (valid hg) (fun r => row_valid hf hg (rows r)) h

#print axioms formula
#print axioms pivot_ne
#print axioms determinant
#print axioms planes
end Circles.MarkFormula
