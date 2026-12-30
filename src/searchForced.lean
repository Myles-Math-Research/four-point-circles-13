/- SPDX-License-Identifier: MIT -/
import searchK4
import auditBatch

namespace Audit.Forced
open Audit.Cert Audit.Bridge Lean.Grind Lean.Grind.CommRing
open Circles.Space (separated allLines edge member distinct3 distinct4)
open Classify.Twelve (Packing leave)
open Circles.Ellipse (Aniso)

variable {K : Type} [Field K] {p : I → V K} {T : List Row}

def Full (p : I → V K) (T : List Row) : Prop :=
  exactOn p T ∧ separated p ∧ T.Perm (allLines p)

theorem of_chart {P : Circles.Space.Idx → Circles.Space.Vec K}
    {i : Circles.Space.Idx} {e : Circles.Space.Others i}
    (C : Circles.Space.Chart P i e p) (hp : Packing T)
    (hl : T.length = Circles.Space.valence P i) (he : exactOn p T) : Full p T :=
  ⟨he,C.distinct,C.full hp hl (exactOn_iff.mp he)⟩

theorem Full.extension (h : Full p T) {a b c : I}
    (ht : distinct3 a b c) (hn : ¬ Orchard.Appears T a b c)
    (hz : det (p a) (p b) (p c) = 0) :
    ∃ d : I, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ edge a d ∈ leave T ∧
      edge b d ∈ leave T ∧ edge c d ∈ leave T ∧ det (p a) (p b) (p d) = 0 := by
  obtain ⟨he,hs,hp⟩ := h
  have pack : Packing T := by
    have hq := Circles.Space.allLines_packing hs
    refine ⟨fun _ hv => hq.1 (hp.subset hv),?_⟩
    exact (hp.flatMap_right Classify.Twelve.sides).nodup_iff.mpr hq.2
  have no : ¬ Orchard.Appears (allLines p) a b c := by
    unfold Orchard.Appears
    simp only [← hp.mem_iff]
    exact hn
  have on : ∃ d : I, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ det (p a) (p b) (p d) = 0 := by
    apply Classical.byContradiction
    intro hf
    apply no
    apply (Circles.Space.appears_iff_exact hs ht).mpr
    intro d
    rw [← Circles.ExactNormalize.vol_eq, ← det_vol]
    constructor
    · intro v
      apply Classical.byContradiction
      intro e
      exact hf ⟨d,by grind,by grind,by grind,v⟩
    · rintro (rfl|rfl|rfl)
      · simp only [det,dot,cross]; grind
      · simp only [det,dot,cross]; grind
      · exact hz
  obtain ⟨d,hd₁,hd₂,hd₃,hd⟩ := on
  have hq : distinct4 (a,b,c,d) := ⟨ht,hd₁,hd₂,hd₃⟩
  have hy (z : I) (hm : member z (a,b,c,d)) : Circles.Space.d3 (p a) (p b) (p z) = 0 := by
    rw [← Circles.ExactNormalize.vol_eq, ← det_vol]
    simp only [member] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · simp only [det,dot,cross]; grind
    · simp only [det,dot,cross]; grind
    · exact hz
    · exact hd
  have e := @Circles.Space.four_edge K _ p T hs pack (exactOn_iff.mp he) _ hq hy
  have dm : member d (a,b,c,d) := Or.inr (Or.inr (Or.inr rfl))
  exact ⟨d,hd₁,hd₂,hd₃,e (Or.inl rfl) dm hd₁.symm,e (Or.inr (Or.inl rfl)) dm hd₂.symm,
    e (Or.inr (Or.inr (Or.inl rfl))) dm hd₃.symm,hd⟩


/-- Explicit certificates for the four instances allowing a fourth label in
    the leave graph. Types 4669 and 8322 give 2x, 4668 gives -(x²+1), and
    8313 gives a cubic coprime to the required determinant on (3,8,11). -/
def bezU := (((X.mul X).mulConst (-50)).combine (X.mulConst 24)).combine (.num 33)
def bezV := (((X.mul X).mulConst (-25)).combine (X.mulConst (-38))).combine (.num (-47))
def safe (T : List Row) (q : Points) (u : Poly) : Bool :=
  (sub u ((Poly.num 2).mul X)).isZero ||
  (u.combine ((X.mul X).combine (.num 1))).isZero ||
  (decide ((3,8,11) ∈ T) &&
    (sub ((bezU.mul u).combine (bezV.mul (detP (q 3) (q 8) (q 11)))) (.num 14)).isZero)

theorem safe_ne [IsCharP K 0] (an : Aniso K) {x y : K} (hx : x ≠ 0)
    {q : Points} {u : Poly} (he : exactOn (eval (ctx x y) ∘ q) T)
    (h : safe T q u = true) : u.denote (ctx x y) ≠ 0 := by
  intro hu
  simp only [safe,Bool.or_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨ha,h⟩
  · have e := isZero_sound (ctx x y) _ h
    have nz : (Poly.num 2).denote (ctx x y) ≠ 0 := by
      rw [Poly.denote,Ne,IsCharP.intCast_eq_zero_iff 0]; decide
    rw [evalSub,Poly.denote_mul,evalX,hu] at e
    grind
  · have e := isZero_sound (ctx x y) _ h
    rw [Poly.denote_combine,Poly.denote_combine,Poly.denote_mul,evalX,one,hu] at e
    have h1 := an x 1 (by grind)
    grind
  · have e := isZero_sound (ctx x y) _ h
    have h₀ : det (eval (ctx x y) (q 3)) (eval (ctx x y) (q 8)) (eval (ctx x y) (q 11)) = 0 :=
      (he 3 8 11 (.inl ha) 11).mpr (.inr (.inr rfl))
    have nz : (Poly.num 14).denote (ctx x y) ≠ 0 := by
      rw [Poly.denote,Ne,IsCharP.intCast_eq_zero_iff 0]; decide
    rw [evalSub,Poly.denote_combine,Poly.denote_mul,Poly.denote_mul,evalDet,h₀,hu] at e
    grind

def skip (T : List Row) (a b c d : I) := decide
  (d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ edge a d ∈ leave T ∧ edge b d ∈ leave T ∧ edge c d ∈ leave T)
def block (T : List Row) (q : Points) (a b c d : I) :=
  !(skip T a b c d) || safe T q (detP (q a) (q b) (q d))

set_option synthInstance.maxSize 4096
local instance appDec (T : List Row) (a b c : I) :
    Decidable (Orchard.Appears T a b c) := by
  change Decidable ((a,b,c) ∈ T ∨ (b,a,c) ∈ T ∨ (a,c,b) ∈ T ∨
    (c,a,b) ∈ T ∨ (b,c,a) ∈ T ∨ (c,b,a) ∈ T)
  infer_instance

def valid (f : Cert) (T : List Row) (u v w : I) : Bool :=
  decide ([f.a,f.b,f.c,f.d,f.o].Nodup ∧ Orchard.Appears T f.a f.b f.o ∧
    Orchard.Appears T f.c f.d f.o) &&
  planOK T [f.a,f.b,f.c,f.d] f.ops &&
  (f.params.length == (f.ops.map Step.cost).sum) &&
  validTarget T f.targetRow && (f.coeff != 0) && f.weights.all (validWeight T) &&
  (sub ((f.scale.mul (target f.points f.targetRow)).mul
    (detP (f.points u) (f.points v) (f.points w))) (weighted f.points f.weights)).isZero &&
  decide (u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬Orchard.Appears T u v w) &&
  (List.finRange 12).all (block T f.points u v w)


theorem reject [IsCharP K 0] (an : Aniso K) {f : Cert} {u v w : I}
    (hv : valid f T u v w = true) (hf : Full p T) : False := by
  simp only [valid,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb,hp⟩,hl⟩,ht⟩,hc⟩,hw⟩,hz⟩,⟨h₁,h₂,h₃,h₄⟩⟩,hd⟩ := hv
  have H : Base T f.a f.b f.c f.d := ⟨f.o,hb⟩
  obtain ⟨us,_,hlen,hu,_,_,hZ⟩ := from_packing3 hf.1 H (planOK_valid _ _ _ hp)
  obtain ⟨x,y,hx,hy,hus⟩ := parameters f us (hlen.trans hl.symm) hu
  have hq (a b c : I) :
      det (eval (ctx x y) (f.points a)) (eval (ctx x y) (f.points b))
        (eval (ctx x y) (f.points c)) = 0 ↔ det (p a) (p b) (p c) = 0 := by
    generalize hg : eval (ctx x y) ∘ f.points = q
    have he (a : I) : eval (ctx x y) (f.points a) = q a := congrFun hg a
    rw [Cert.points,evalRun,evalStart,hus] at hg
    rw [he,he,he,← hg,det_vol,hZ,← det_vol]
  have hex : exactOn (eval (ctx x y) ∘ f.points) T := by
    intro a b c hm i
    exact (hq a b i).trans (hf.1 a b c hm i)
  have n₁ := target_ne _ hex _ ht
  have z₁ := weighted_zero _ hex _ hw
  have n₂ := scale_ne x y hx hy f hc
  have eq := isZero_sound (ctx x y) _ hz
  rw [evalSub,Poly.denote_mul,Poly.denote_mul,evalDet,z₁] at eq
  have hcol : det (p u) (p v) (p w) = 0 := (hq u v w).mp (by grind)
  obtain ⟨d,d₁,d₂,d₃,d₄,d₅,d₆,d₇⟩ := hf.extension ⟨h₁,h₂,h₃⟩ h₄ hcol
  have check := List.all_eq_true.mp hd d (List.mem_finRange d)
  have poss : skip T u v w d = true := decide_eq_true ⟨d₁,d₂,d₃,d₄,d₅,d₆⟩
  rw [block,poss,Bool.not_true,Bool.false_or] at check
  apply safe_ne an hx hex check
  rw [evalDet]
  exact (hq u v d).mpr d₇

abbrev Case := Nat × Record
def checked (r : Case) : Bool :=
  let t := Classify.Keys.triple r.1
  valid (decode r.2) (Classify.Keys.row 18 r.2.1) t.1 t.2.1 t.2.2

theorem batch [IsCharP K 0] (an : Aniso K) {cases : List Case}
    (h : cases.all checked = true) (k : Nat) (hk : k ∈ cases.map (fun r => r.2.1))
    (p : I → V K) (hf : Full p (Classify.Keys.row 18 k)) : False := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  have hv := List.all_eq_true.mp h r hr
  unfold checked at hv
  exact reject an hv hf

#print axioms Full.extension
#print axioms safe_ne
#print axioms reject
#print axioms batch
end Audit.Forced

