/- SPDX-License-Identifier: MIT
   The determinant normalization used in compat_match.py. -/
import search

namespace Circles.ExactNormalize
open Lean.Grind Circles.Space

abbrev V3 (K : Type) := K × K × K
abbrev Matrix3 (K : Type) := V3 K × V3 K × V3 K

variable {K : Type} [Field K]

def vol (a b c : V3 K) : K :=
  a.2.2 * (b.1*c.2.1 - b.2.1*c.1) -
  b.2.2 * (a.1*c.2.1 - a.2.1*c.1) +
  c.2.2 * (a.1*b.2.1 - a.2.1*b.1)

theorem vol_eq (p q r : V3 K) : vol p q r = d3 p q r := by
  simp only [vol,d3,d2]; grind

def det3 (m : Matrix3 K) : K := vol m.1 m.2.1 m.2.2

def dot3 (u v : V3 K) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def rep (m : Matrix3 K) (s : K) (v : V3 K) : V3 K :=
  (s * dot3 m.1 v, s * dot3 m.2.1 v, s * dot3 m.2.2 v)

theorem rep_vol (m : Matrix3 K) (x y z : V3 K) (i j k : K) :
    vol (rep m i x) (rep m j y) (rep m k z) =
      i*j*k*det3 m * vol x y z := by
  simp only [rep,dot3,det3,vol]
  grind

/-- Row prior to setting either its first or its second entry to one. -/
def raw (r a b c p : V3 K) : V3 K :=
  (vol r p b * vol r c a, vol r p a * vol r c b, vol a b p)

def scalar (s : K) (v : V3 K) : V3 K := (s*v.1,s*v.2.1,s*v.2.2)

structure Frame (K : Type) where
  mat : Matrix3 K
  kr : K
  ka : K
  kb : K
  kc : K
  za : K
  zb : K
  zc : K

def Frame.valid (F : Frame K) : Prop :=
  det3 F.mat ≠ 0 ∧ F.kr ≠ 0 ∧ F.ka ≠ 0 ∧ F.kb ≠ 0 ∧ F.kc ≠ 0

def Frame.rawAt (F : Frame K) (k : K) (p : V3 K) : V3 K :=
  raw (rep F.mat F.kr (0,0,1)) (rep F.mat F.ka (1,0,F.za))
      (rep F.mat F.kb (0,1,F.zb)) (rep F.mat F.kc (1,1,F.zc))
      (rep F.mat k p)

def Frame.scale (F : Frame K) : K := -(F.kr*F.kr*F.kc*det3 F.mat)
def Frame.common (F : Frame K) (k : K) := F.scale * (F.ka*F.kb*k*det3 F.mat)
def Frame.height (F : Frame K) (p : V3 K) :=
  (p.2.2-F.za*p.1-F.zb*p.2.1)/F.scale

theorem Frame.scale_ne {F : Frame K} (h : F.valid) : F.scale ≠ 0 := by
  unfold Frame.valid at h
  unfold Frame.scale
  grind

theorem Frame.common_ne {F : Frame K} (h : F.valid) {k : K} (hk : k ≠ 0) :
    F.common k ≠ 0 := by
  have hs := Frame.scale_ne h
  unfold Frame.valid at h
  unfold Frame.common
  grind

theorem raw_formula (F : Frame K) (h : F.valid) (k : K) (p : V3 K) :
    F.rawAt k p = scalar (F.common k) (p.1,p.2.1,F.height p) := by
  have hh : F.height p * F.scale = p.2.2-F.za*p.1-F.zb*p.2.1 :=
    Field.div_mul_cancel (Frame.scale_ne h)
  simp only [Frame.rawAt, raw, rep_vol, scalar, Frame.common]
  simp only [vol]
  apply Prod.ext
  · unfold Frame.scale; grind
  apply Prod.ext
  · unfold Frame.scale; grind
  · grind

def pivot (first : Bool) (p : V3 K) := if first then p.1 else p.2.1

def normalize (first : Bool) (p : V3 K) : V3 K :=
  (p.1 / pivot first p, p.2.1 / pivot first p, p.2.2 / pivot first p)

theorem normalized_scalar (first : Bool) (p : V3 K)
    (hu : pivot first p = 1) {k : K} (hk : k ≠ 0) :
    pivot first (scalar k p) ≠ 0 ∧ normalize first (scalar k p) = p := by
  have h : pivot first (scalar k p) = k := by
    cases first <;> simp only [pivot,scalar] at * <;> grind
  refine ⟨by rw [h]; exact hk,?_⟩
  have hd (x : K) : k*x/k = x := by
    rw [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel hk
    grind
  unfold normalize
  rw [h]
  simp only [scalar,hd]

theorem normalized (F : Frame K) (h : F.valid) (k : K) (hk : k ≠ 0)
    (first : Bool) (p : V3 K) (hu : pivot first p = 1) :
    pivot first (F.rawAt k p) ≠ 0 ∧
    normalize first (F.rawAt k p) = (p.1,p.2.1,F.height p) := by
  rw [raw_formula F h]
  apply normalized_scalar _ _ _ (Frame.common_ne h hk)
  exact hu

/-- Assemble both projections. The independently chosen representatives of
    the first two bundles may refer to different points in the two views. -/
def joined (F G : Frame K) (k l : K) (first : Bool) (p : Vec K) : Vec K :=
  let u := normalize first (F.rawAt k (dropA p))
  let v := normalize first (G.rawAt l (dropB p))
  (u.1,u.2.1,u.2.2,v.2.2)

def shear (F G : Frame K) (p : Vec K) : Vec K :=
  (p.1,p.2.1,F.height (dropA p), G.height (dropB p))

theorem joined_eq {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {k l : K} (hk : k ≠ 0) (hl : l ≠ 0)
    (first : Bool) (p : Vec K) (hu : pivot first (dropA p) = 1) :
    joined F G k l first p = shear F G p := by
  unfold joined
  rw [(normalized F hf k hk first _ hu).2, (normalized G hg l hl first (dropB p) hu).2]
  rfl

theorem directions_eq {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {k l : K} (hk : k ≠ 0) (hl : l ≠ 0)
    (first : Bool) (p : Vec K) (hu : pivot first (dropA p) = 1) :
    let u := normalize first (F.rawAt k (dropA p))
    let v := normalize first (G.rawAt l (dropB p))
    (u.1,u.2.1) = (v.1,v.2.1) := by
  rw [(normalized F hf k hk first _ hu).2, (normalized G hg l hl first (dropB p) hu).2]
  rfl

theorem shear_det (F G : Frame K) (x y z t : Vec K) :
    d4 (shear F G x) (shear F G y) (shear F G z) (shear F G t) =
    F.scale⁻¹ * G.scale⁻¹ * d4 x y z t := by
  simp only [shear,Frame.height,Field.div_eq_mul_inv,
    d4,dot4,normal,d3,d2,dropX,dropY,dropA,dropB]
  grind

theorem shear_a {F G : Frame K} (hg : G.valid) :
    a = smul4 G.scale (shear F G a) := by
  have hne := Frame.scale_ne hg
  have hm := Field.mul_inv_cancel hne
  simp only [a,smul4,shear,Frame.height,dropA,dropB,Field.div_eq_mul_inv,Prod.mk.injEq]
  grind

theorem shear_b {F G : Frame K} (hf : F.valid) :
    b = smul4 F.scale (shear F G b) := by
  have hne := Frame.scale_ne hf
  have hm := Field.mul_inv_cancel hne
  simp only [b,smul4,shear,Frame.height,dropA,dropB,Field.div_eq_mul_inv,Prod.mk.injEq]
  grind

/-- Nonzero clearing of denominators is allowed separately in each output row.
    The two anchor rows are kept as coordinate vectors. -/
def ValidRow (F G : Frame K) (p q : Vec K) : Prop :=
  (p = a ∧ q = a) ∨ (p = b ∧ q = b) ∨
  ∃ (k l s : K) (first : Bool), k ≠ 0 ∧ l ≠ 0 ∧ s ≠ 0 ∧
    pivot first (dropA p) = 1 ∧ q = smul4 s (joined F G k l first p)

theorem row_scale {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {p q : Vec K} (h : ValidRow F G p q) :
    ∃ s, s ≠ 0 ∧ q = smul4 s (shear F G p) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨k,l,s,t,hk,hl,hs,hp,rfl⟩
  · exact ⟨G.scale, Frame.scale_ne hg, shear_a hg⟩
  · exact ⟨F.scale, Frame.scale_ne hf, shear_b hf⟩
  · exact ⟨s,hs,by rw [joined_eq hf hg hk hl t p hp]⟩

theorem smul_det (i j k l : K) (x y z t : Vec K) :
    d4 (smul4 i x) (smul4 j y) (smul4 k z) (smul4 l t) =
    i*j*k*l*d4 x y z t := by
  simp only [smul4,d4,dot4,normal,d3,d2,dropX,dropY,dropA,dropB]
  grind

theorem det_iff {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {x y z t X Y Z T : Vec K}
    (hx : ValidRow F G x X) (hy : ValidRow F G y Y)
    (hz : ValidRow F G z Z) (ht : ValidRow F G t T) :
    d4 X Y Z T = 0 ↔ d4 x y z t = 0 := by
  obtain ⟨i,hi,rfl⟩ := row_scale hf hg hx
  obtain ⟨j,hj,rfl⟩ := row_scale hf hg hy
  obtain ⟨k,hk,rfl⟩ := row_scale hf hg hz
  obtain ⟨l,hl,rfl⟩ := row_scale hf hg ht
  have hfi := Field.mul_inv_cancel (Frame.scale_ne hf)
  have hgi := Field.mul_inv_cancel (Frame.scale_ne hg)
  rw [smul_det, shear_det]
  grind

theorem noncollinear {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {x y z X Y Z : Vec K} (hx : ValidRow F G x X) (hy : ValidRow F G y Y)
    (hz : ValidRow F G z Z) (h : NoThree x y z) : NoThree X Y Z := by
  obtain ⟨i,hi,rfl⟩ := row_scale hf hg hx
  obtain ⟨j,hj,rfl⟩ := row_scale hf hg hy
  obtain ⟨k,hk,rfl⟩ := row_scale hf hg hz
  have hfi := Field.mul_inv_cancel (Frame.scale_ne hf)
  have hgi := Field.mul_inv_cancel (Frame.scale_ne hg)
  obtain ⟨t,ht⟩ := (noThree_iff _ _ _).mp h
  apply (noThree_iff _ _ _).mpr
  refine ⟨smul4 1 (shear F G t),?_⟩
  rw [smul_det, shear_det]
  grind

/-- The two normalized projections retain *every* exact four-point plane.
    One pair of frames is shared across all rows. -/
theorem exact_equiv {ι : Type} {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {P Q : ι → Vec K} (rows : ∀ i, ValidRow F G (P i) (Q i))
    {i j k l : ι} (h : NoThree (P i) (P j) (P k)) :
    ExactPlane Q i j k l ↔ ExactPlane P i j k l := by
  have hn := noncollinear hf hg (rows i) (rows j) (rows k) h
  have hz := fun t => det_iff hf hg (rows i) (rows j) (rows k) (rows t)
  rw [exact_iff hn,exact_iff h]
  simp only [hz,Ne]

#print axioms normalized
#print axioms directions_eq
#print axioms joined_eq
#print axioms shear_det
#print axioms det_iff
#print axioms noncollinear
#print axioms exact_equiv
end Circles.ExactNormalize
