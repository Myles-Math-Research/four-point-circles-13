-- SPDX-License-Identifier: MIT
import Lean
namespace Audit
open Lean.Grind

variable {K : Type} [Field K]
abbrev V (K : Type) := K × K × K
def scale (t : K) (a : V K) : V K := (t*a.1, t*a.2.1, t*a.2.2)
def add (p q : V K) : V K := (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
def cross (a b : V K) : V K :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)
def dot (a b : V K) : K := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def det (a b c : V K) : K := dot (cross a b) c
def lin (a b c x : V K) : V K := add (add (scale x.1 a) (scale x.2.1 b)) (scale x.2.2 c)
def adj (a b c p : V K) : V K := (det p b c, det a p c, det a b p)
def diag (r x : V K) : V K := (r.1*x.1,r.2.1*x.2.1,r.2.2*x.2.2)
def e₁ : V K := (1,0,0)
def e₂ : V K := (0,1,0)
def e₃ : V K := (0,0,1)
def ones : V K := (1,1,1)
def eqv (a b : V K) : Prop := ∃ t : K, t ≠ 0 ∧ a = scale t b

def Projective (f : V K → V K) : Prop :=
  ∃ x y z : V K, det x y z ≠ 0 ∧ ∀ p, f p = lin x y z p

/-- The normalized frame preserves all determinants up to a single nonzero scalar. -/
def FrameClaim : Prop := ∀ (a b c d : V K),
    det a b c ≠ 0 → det d b c ≠ 0 → det a d c ≠ 0 → det a b d ≠ 0 →
    ∃ (f : V K → V K) (t : K), t ≠ 0 ∧
      (∀ p q r, det (f p) (f q) (f r) = t * det p q r) ∧
      Projective f ∧ eqv (f a) e₁ ∧ eqv (f b) e₂ ∧ eqv (f c) e₃ ∧ eqv (f d) ones

/-- One new point on a prescribed exact line uses a nonzero scalar. -/
def FreeClaim : Prop := ∀ (a b c p : V K),
    det a b c ≠ 0 → det p b c ≠ 0 → det a p c ≠ 0 → det a b p = 0 →
    ∃ u : K, u ≠ 0 ∧ eqv (add a (scale u b)) p

/-- Two prescribed exact lines determine the new point uniquely up to scale. -/
def MeetClaim : Prop := ∀ (a b c d p : V K),
    det a b c ≠ 0 → det c d a ≠ 0 → det c p a ≠ 0 →
    det a b p = 0 → det c d p = 0 →
    eqv (cross (cross a b) (cross c d)) p

theorem det_scale (a b c : V K) (u v w : K) :
    det (scale u a) (scale v b) (scale w c) = u*v*w*det a b c := by
  simp only [det,cross,dot,scale]
  grind

theorem det_diag (a b c r : V K) :
    det (diag r a) (diag r b) (diag r c) = r.1*r.2.1*r.2.2*det a b c := by
  simp only [det,cross,dot,diag]
  grind

theorem det_lin (a b c x y z : V K) :
    det (lin a b c x) (lin a b c y) (lin a b c z) = det a b c*det x y z := by
  simp only [det,cross,dot,lin,add,scale]
  grind

theorem cramer (a b c p : V K) :
    lin a b c (adj a b c p) = scale (det a b c) p := by
  apply Prod.ext
  · simp only [det,cross,dot,adj,lin,add,scale]
    grind
  · apply Prod.ext <;> simp only [det,cross,dot,adj,lin,add,scale] <;> grind

theorem det_adj (a b c x y z : V K) (h : det a b c ≠ 0) :
    det (adj a b c x) (adj a b c y) (adj a b c z) =
      det a b c * det a b c * det x y z := by
  have e := det_lin a b c (adj a b c x) (adj a b c y) (adj a b c z)
  rw [cramer,cramer,cramer,det_scale] at e
  grind

private theorem adj_left (a b c : V K) : adj a b c a = (det a b c,0,0) := by
  simp only [adj,Prod.mk.injEq,det,dot,cross]
  grind

private theorem adj_mid (a b c : V K) : adj a b c b = (0,det a b c,0) := by
  simp only [adj,Prod.mk.injEq,det,dot,cross]
  grind

private theorem adj_right (a b c : V K) : adj a b c c = (0,0,det a b c) := by
  simp only [adj,Prod.mk.injEq,det,dot,cross]
  grind

theorem adj_linear (a b c r p : V K) :
    diag r (adj a b c p) = lin (diag r (adj a b c e₁))
      (diag r (adj a b c e₂)) (diag r (adj a b c e₃)) p := by
  simp only [adj,det,dot,cross,diag,lin,e₁,e₂,e₃,scale,add,Prod.mk.injEq]
  grind

theorem frame : FrameClaim (K := K) := by
  intro a b c d h hx hy hz
  let m := det a b c
  let r : V K := ((det d b c)⁻¹,(det a d c)⁻¹,(det a b d)⁻¹)
  have h₁ := Field.inv_mul_cancel hx
  have h₂ := Field.inv_mul_cancel hy
  have h₃ := Field.inv_mul_cancel hz
  refine ⟨fun x => diag r (adj a b c x), r.1*r.2.1*r.2.2*(m*m), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [r,m]
    grind
  · intro x y z
    rw [det_diag, det_adj _ _ _ _ _ _ h]
    unfold m
    grind
  · refine ⟨_,_,_,?_, adj_linear a b c r⟩
    rw [det_diag,det_adj _ _ _ _ _ _ h]
    have hz' : det (e₁ : V K) e₂ e₃ = 1 := by
      simp only [e₁,e₂,e₃,det,dot,cross]
      grind
    rw [hz']
    simp only [r]
    grind
  · refine ⟨r.1*m,?_,?_⟩
    · simp only [r,m]
      grind
    simp only [adj_left]
    simp only [diag, e₁, scale, m, Prod.mk.injEq]
    grind
  · refine ⟨r.2.1*m,?_,?_⟩
    · simp only [r,m]
      grind
    simp only [adj_mid]
    simp only [diag, e₂, scale, m, Prod.mk.injEq]
    grind
  · refine ⟨r.2.2*m,?_,?_⟩
    · simp only [r,m]
      grind
    simp only [adj_right]
    simp only [diag, e₃, scale, m, Prod.mk.injEq]
    grind
  · refine ⟨1,?_,?_⟩
    · grind
    simp only [diag, r, adj, ones, scale, Prod.mk.injEq]
    grind

theorem free : FreeClaim (K := K) := by
  intro a b c p h hx hy hz
  have e := cramer a b c p
  have hi := Field.inv_mul_cancel hx
  refine ⟨(det p b c)⁻¹ * det a p c, by grind, (det p b c)⁻¹ * det a b c, by grind, ?_⟩
  simp only [lin,adj,add,scale,Prod.mk.injEq] at e ⊢
  grind

theorem meet_identity (a b c d : V K) :
    cross (cross a b) (cross c d) =
      add (scale (det a b d) c) (scale (-det a b c) d) := by
  simp only [cross,det,dot,add,scale,Prod.mk.injEq]
  grind

theorem det_lin_last (a b c d f : V K) (u v w : K) :
    det a b (add (add (scale u c) (scale v d)) (scale w f)) =
      u * det a b c + v * det a b d + w * det a b f := by
  simp only [det,cross,dot,scale,add]
  grind

theorem det_scale_last (a b c : V K) (u : K) :
    det a b (scale u c) = u * det a b c := by
  simp only [det,cross,dot,scale]
  grind

theorem meet : MeetClaim (K := K) := by
  intro a b c d p h hx hy hp hq
  have e := cramer c d a p
  have z := congrArg (det a b) e
  simp only [lin,adj,det_lin_last,det_scale_last] at z
  have hi := Field.inv_mul_cancel hy
  refine ⟨-det a b c * det c d a * (det c p a)⁻¹, by grind, ?_⟩
  rw [meet_identity]
  simp only [lin,adj,add,scale,Prod.mk.injEq] at e ⊢
  grind

#print axioms frame
#print axioms free
#print axioms meet
variable {I : Type} [DecidableEq I]

inductive Step (I : Type) where
  | line (i a b witness : I)
  | meet (i a b c d : I)

def Step.out : Step I → I
  | .line i _ _ _ | .meet i _ _ _ _ => i

def Step.cost : Step I → Nat
  | .line .. => 1
  | .meet .. => 0

def Step.supply (op : Step I) (u : K) (q : I → V K) : V K :=
  match op with
  | .line _ a b _ => add (q a) (scale u (q b))
  | .meet _ a b c d => cross (cross (q a) (q b)) (cross (q c) (q d))

def Step.write (op : Step I) (u : K) (q : I → V K) (i : I) : V K :=
  if i = op.out then op.supply u q else q i

def Step.legal (P : I → V K) (S : List I) : Step I → Prop
  | .line i a b c =>
    a ∈ S ∧ b ∈ S ∧
    det (P a) (P b) (P c) ≠ 0 ∧ det (P i) (P b) (P c) ≠ 0 ∧
    det (P a) (P i) (P c) ≠ 0 ∧ det (P a) (P b) (P i) = 0
  | .meet i a b c d =>
    a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
    det (P a) (P b) (P c) ≠ 0 ∧ det (P c) (P d) (P a) ≠ 0 ∧
    det (P c) (P i) (P a) ≠ 0 ∧ det (P a) (P b) (P i) = 0 ∧
    det (P c) (P d) (P i) = 0

def legal (P : I → V K) : List I → List (Step I) → Prop
  | S, [] => ∀ i, i ∈ S
  | S, op::ops => op.legal P S ∧ legal P (op.out::S) ops

def run (q : I → V K) (us : List K) : List (Step I) → I → V K
  | [] => q
  | op::ops => run (op.write (us.headD 1) q) (us.drop op.cost) ops

def start (a b c : I) (i : I) : V K :=
  if i=a then e₁ else if i=b then e₂ else if i=c then e₃ else ones

def preserves (f : V K → V K) : Prop :=
  ∀ x y z, det (f x) (f y) (f z) = 0 ↔ det x y z = 0

def represents (q P : I → V K) (f : V K → V K) (S : List I) : Prop :=
  ∀ i, i ∈ S → eqv (q i) (f (P i))

/-- For every legal chart the scalar count is exactly the number of line steps.
Every prescribed and absent collinearity is preserved by the reconstructed rows. -/
def Reconstruction : Prop := ∀ (P : I → V K) (a b c d : I) (ops : List (Step I)),
    [a,b,c,d].Nodup →
    det (P a) (P b) (P c) ≠ 0 → det (P d) (P b) (P c) ≠ 0 →
    det (P a) (P d) (P c) ≠ 0 → det (P a) (P b) (P d) ≠ 0 →
    legal P [a,b,c,d] ops →
    ∃ us : List K, us.length = (ops.map Step.cost).sum ∧ (∀ v ∈ us, v ≠ 0) ∧
      let q := run (start a b c) us ops
      (∀ i j l, det (q i) (q j) (q l) = 0 ↔ det (P i) (P j) (P l) = 0) ∧
      ∃ f : V K → V K, Projective f ∧ preserves f ∧ ∀ i, eqv (q i) (f (P i))

theorem eqv.refl (x : V K) : eqv x x := by
  refine ⟨1,by grind,?_⟩
  apply Prod.ext
  · simp only [scale]
    grind
  · apply Prod.ext <;> simp only [scale] <;> grind

theorem eqv.symm {x y : V K} (h : eqv x y) : eqv y x := by
  obtain ⟨t,ht,rfl⟩ := h
  have hi := Field.inv_mul_cancel ht
  refine ⟨t⁻¹,by grind,?_⟩
  apply Prod.ext
  · simp only [scale]
    grind
  · apply Prod.ext <;> simp only [scale] <;> grind

theorem eqv.det_iff {a b c x y z : V K} {f : V K → V K}
    (hf : preserves f) (ha : eqv a (f x)) (hb : eqv b (f y)) (hc : eqv c (f z)) :
    det a b c = 0 ↔ det x y z = 0 := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  obtain ⟨w,hw,rfl⟩ := hc
  rw [det_scale, ← hf x y z]
  grind

omit [DecidableEq I] in
theorem one_step {P q : I → V K} {f : V K → V K} {S : List I} {op : Step I}
    (hf : preserves f) (hq : represents q P f S) (h : op.legal P S) :
    ∃ u : K, u ≠ 0 ∧ eqv (op.supply u q) (f (P op.out)) := by
  cases op with
  | line i a b c =>
    obtain ⟨aS,bS,h₁,h₂,h₃,h₄⟩ := h
    have ha := hq a aS
    have hb := hq b bS
    have hc := eqv.refl (f (P c))
    have hi := eqv.refl (f (P i))
    exact free _ _ _ _ (mt (eqv.det_iff hf ha hb hc).mp h₁)
      (mt (eqv.det_iff hf hi hb hc).mp h₂) (mt (eqv.det_iff hf ha hi hc).mp h₃)
      ((eqv.det_iff hf ha hb hi).mpr h₄)
  | meet i a b c d =>
    obtain ⟨aS,bS,cS,dS,h₁,h₂,h₃,h₄,h₅⟩ := h
    have ha := hq a aS
    have hb := hq b bS
    have hc := hq c cS
    have hd := hq d dS
    have hi := eqv.refl (f (P i))
    exact ⟨1,by grind,meet _ _ _ _ _ (mt (eqv.det_iff hf ha hb hc).mp h₁)
      (mt (eqv.det_iff hf hc hd ha).mp h₂) (mt (eqv.det_iff hf hc hi ha).mp h₃)
      ((eqv.det_iff hf ha hb hi).mpr h₄) ((eqv.det_iff hf hc hd hi).mpr h₅)⟩
theorem run_steps {P q : I → V K} {f : V K → V K} {S : List I}
    (hf : preserves f) (hq : represents q P f S)
    (ops : List (Step I)) (h : legal P S ops) :
    ∃ us : List K, us.length = (ops.map Step.cost).sum ∧ (∀ v ∈ us, v ≠ 0) ∧
      ∀ i, eqv (run q us ops i) (f (P i)) := by
  induction ops generalizing S q with
  | nil => exact ⟨[],rfl,fun _ hv => (List.not_mem_nil hv).elim,fun i => hq i (h i)⟩
  | cons op ops ih =>
    obtain ⟨ho,ht⟩ := h
    obtain ⟨u,hu,he⟩ := one_step hf hq ho
    have hr : represents (op.write u q) P f (op.out::S) := by
      intro i hi
      by_cases hio : i = op.out
      · subst i
        simpa [Step.write] using he
      · rw [Step.write, ite_eq_right hio]
        exact hq i ((List.mem_cons.mp hi).resolve_left hio)
    obtain ⟨us,hL,hU,hQ⟩ := ih hr ht
    cases op with
    | line i a b c =>
      refine ⟨u::us,?_,?_,?_⟩
      · simp only [List.map_cons,List.sum_cons,List.length_cons,Step.cost]
        omega
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hu
        · exact hU v hv
      · exact hQ
    | meet i a b c d =>
      refine ⟨us,?_,hU,?_⟩
      · simp only [List.map_cons,List.sum_cons,Step.cost,Nat.zero_add,hL]
      · exact hQ

theorem reconstruct : Reconstruction (I:=I) (K:=K) := by
  intro P a b c d ops hd h₁ h₂ h₃ h₄ ho
  obtain ⟨f,t,ht,he,hpr,ha,hb,hc,hw⟩ := frame _ _ _ _ h₁ h₂ h₃ h₄
  have hf : preserves f := by
    intro x y z
    rw [he]
    clear he
    grind
  have hq : represents (start a b c) P f [a,b,c,d] := by
    simp at hd
    intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simpa [start] using ha.symm
    · simpa [start,Ne.symm hd.1.1] using hb.symm
    · simpa [start,Ne.symm hd.1.2.1,Ne.symm hd.2.1.1] using hc.symm
    · simpa [start,Ne.symm hd.1.2.2,Ne.symm hd.2.1.2,Ne.symm hd.2.2] using hw.symm
  obtain ⟨us,hl,hu,hr⟩ := run_steps hf hq ops ho
  exact ⟨us,hl,hu,fun i j k => eqv.det_iff hf (hr i) (hr j) (hr k),f,hpr,hf,hr⟩

theorem adj_lin (x y z p : V K) :
    adj x y z (lin x y z p) = scale (det x y z) p := by
  simp only [adj,lin,add,scale,det,cross,dot,Prod.mk.injEq]
  grind

theorem inverse_exists {f : V K → V K} (hf : Projective f) :
    ∃ g : V K → V K, (∀ p, g (f p) = p) ∧ (∀ p, f (g p) = p) := by
  obtain ⟨x,y,z,h,e⟩ := hf
  have hi := Field.inv_mul_cancel h
  refine ⟨fun p => scale (det x y z)⁻¹ (adj x y z p), ?_, ?_⟩
  · intro p
    simp only [e p,adj_lin,scale]
    apply Prod.ext
    · grind
    · apply Prod.ext <;> grind
  · intro p
    have he := cramer x y z p
    rw [e]
    simp only [lin,add,scale,Prod.mk.injEq] at he
    apply Prod.ext
    · simp only [lin,add,scale]
      grind
    · apply Prod.ext <;> simp only [lin,add,scale] <;> grind

def numerator (r a b c i : V K) := det r a i * det r c b
def denominator (r a b c i : V K) := det r i b * det r a c

/-- This is the ordered quotient used for the common pencil. Both entries
are multiplied by the same nonzero scalar. No denominator is inverted. -/
theorem pencil_ratio {r a b c i R A B C J : V K} {f : V K → V K}
    (hf : Projective f) (hr : eqv R (f r)) (ha : eqv A (f a)) (hb : eqv B (f b))
    (hc : eqv C (f c)) (hi : eqv J (f i)) :
    ∃ u : K, u ≠ 0 ∧ numerator R A B C J = u * numerator r a b c i ∧
      denominator R A B C J = u * denominator r a b c i := by
  obtain ⟨x,y,z,h,e⟩ := hf
  obtain ⟨α,hα,rfl⟩ := hr
  obtain ⟨β,hβ,rfl⟩ := ha
  obtain ⟨γ,hγ,rfl⟩ := hb
  obtain ⟨δ,hδ,rfl⟩ := hc
  obtain ⟨ε,hε,rfl⟩ := hi
  refine ⟨α*α*β*γ*δ*ε*det x y z*det x y z,?_,?_,?_⟩
  · clear e
    grind
  · simp only [numerator,e,det_scale,det_lin]
    clear e
    grind
  · simp only [denominator,e,det_scale,det_lin]
    clear e
    grind

#print axioms reconstruct
#print axioms inverse_exists
#print axioms pencil_ratio
end Audit
