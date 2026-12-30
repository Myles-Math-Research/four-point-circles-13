-- SPDX-License-Identifier: MIT
import searchAudit
import classifyKeys
namespace Audit.Cert
open Lean.Grind Audit.Bridge Lean.Grind.CommRing

abbrev Point := V Poly
abbrev Points := I → Point
def X := Poly.ofMon (.mult ⟨0,1⟩ .unit)
def Y := Poly.ofMon (.mult ⟨1,1⟩ .unit)
def ctx {K : Type} (x y : K) : Context K := .branch 1 (.leaf x) (.leaf y)
def sub (a b : Poly) := a.combine (b.mulConst (-1))
def addP (a b : Point) : Point :=
  (a.1.combine b.1,a.2.1.combine b.2.1,a.2.2.combine b.2.2)
def scaleP (u : Poly) (a : Point) : Point :=
  (u.mul a.1,u.mul a.2.1,u.mul a.2.2)
def crossP (a b : Point) : Point :=
  (sub (a.2.1.mul b.2.2) (a.2.2.mul b.2.1),
   sub (a.2.2.mul b.1) (a.1.mul b.2.2),
   sub (a.1.mul b.2.1) (a.2.1.mul b.1))
def dotP (a b : Point) : Poly :=
  ((a.1.mul b.1).combine (a.2.1.mul b.2.1)).combine (a.2.2.mul b.2.2)
def detP (a b c : Point) := dotP (crossP a b) c
def startP (a b c : I) (i : I) : Point :=
  if i=a then (.num 1,.num 0,.num 0) else
  if i=b then (.num 0,.num 1,.num 0) else
  if i=c then (.num 0,.num 0,.num 1) else (.num 1,.num 1,.num 1)
def supplyP (op : Step I) (u : Poly) (q : Points) : Point :=
  match op with
  | .line _ a b _ => addP (q a) (scaleP u (q b))
  | .meet _ a b c d => crossP (crossP (q a) (q b)) (crossP (q c) (q d))
def writeP (op : Step I) (u : Poly) (q : Points) (i : I) :=
  if i=op.out then supplyP op u q else q i
def runP (q : Points) (us : List Poly) : List (Step I) → Points
  | [] => q
  | op::ops => runP (writeP op (us.headD (.num 1)) q) (us.drop op.cost) ops

variable {K : Type} [Field K] (C : Context K)
def eval (a : Point) : V K :=
  (a.1.denote C,a.2.1.denote C,a.2.2.denote C)

theorem one : (Poly.num 1).denote C = 1 := by
  simp [Poly.denote]
  grind
theorem zero : (Poly.num 0).denote C = 0 := by
  simp [Poly.denote]
  grind
theorem evalX (x y : K) : X.denote (ctx x y) = x := by
  simp [X,Poly.denote_ofMon,Mon.denote,Power.denote,ctx]
  change x * 1 = x
  grind
theorem evalY (x y : K) : Y.denote (ctx x y) = y := by
  simp [Y,Poly.denote_ofMon,Mon.denote,Power.denote,ctx]
  change y * 1 = y
  grind
theorem evalSub (a b : Poly) : (sub a b).denote C = a.denote C - b.denote C := by
  simp only [sub,Poly.denote_combine,Poly.denote_mulConst]
  grind
theorem evalAdd (a b : Point) : eval C (addP a b) = add (eval C a) (eval C b) := by
  simp only [eval,addP,add,Poly.denote_combine]
theorem evalScale (u : Poly) (a : Point) :
    eval C (scaleP u a) = scale (u.denote C) (eval C a) := by
  simp only [eval,scaleP,scale,Poly.denote_mul]
theorem evalCross (a b : Point) :
    eval C (crossP a b) = cross (eval C a) (eval C b) := by
  simp only [eval,crossP,cross,evalSub,Poly.denote_mul]
theorem evalDot (a b : Point) :
    (dotP a b).denote C = dot (eval C a) (eval C b) := by
  simp only [eval,dotP,dot,Poly.denote_combine,Poly.denote_mul]
theorem evalDet (a b c : Point) :
    (detP a b c).denote C = det (eval C a) (eval C b) (eval C c) := by
  rw [detP,evalDot,evalCross,det]
theorem evalStart (a b c : I) : eval C ∘ (startP a b c) = start a b c := by
  funext i
  simp only [Function.comp_apply,startP,start]
  split <;> try split
  all_goals try split
  all_goals simp only [eval,zero,one,e₁,e₂,e₃,ones]
theorem evalSupply (op : Step I) (u : Poly) (q : Points) :
    eval C (supplyP op u q) = op.supply (u.denote C) (eval C ∘ q) := by
  cases op <;> simp only [supplyP,Step.supply,evalAdd,evalScale,evalCross,Function.comp_apply]
theorem evalWrite (op : Step I) (u : Poly) (q : Points) :
    eval C ∘ writeP op u q = op.write (u.denote C) (eval C ∘ q) := by
  funext i
  simp only [writeP,Function.comp_apply,Step.write]
  split <;> simp only [evalSupply]
theorem evalRun (q : Points) (us : List Poly) (ops : List (Step I)) :
    eval C ∘ runP q us ops =
      run (eval C ∘ q) (us.map (Poly.denote C)) ops := by
  induction ops generalizing q us with
  | nil => rfl
  | cons op ops ih =>
    rw [runP,ih,evalWrite,run,List.map_drop]
    cases us <;> simp only [List.headD,List.map_nil,List.map_cons,one]

theorem isZero_sound (p : Poly) (h : p.isZero = true) : p.denote C = 0 := by
  cases p with
  | num z =>
    have : z = 0 := by cases z with
                       | ofNat i => cases i <;> first | rfl | contradiction
                       | negSucc i => contradiction
    subst z
    exact zero _
  | add _ _ _ => contradiction
abbrev Target := Option (I × I × I × I)
def validTarget (T : List Row) : Target → Bool
  | none => true
  | some (a,b,c,i) => decide ((a,b,c) ∈ T ∧ i≠a ∧ i≠b ∧ i≠c)
def target (q : Points) : Target → Poly
  | none => .num 1
  | some (a,b,_,i) => detP (q a) (q b) (q i)

abbrev Weight := Row × Poly
def validWeight (T : List Row) (h : Weight) := decide (h.1 ∈ T)
def weighted (q : Points) : List Weight → Poly
  | [] => .num 0
  | ((a,b,c),p)::r => (p.mul (detP (q a) (q b) (q c))).combine (weighted q r)

theorem target_ne {q : Points} {T : List Row}
    (h : exactOn (eval C ∘ q) T) (t : Target) (ht : validTarget T t = true) :
    (target q t).denote C ≠ 0 := by
  cases t with
  | none => rw [target, one]; grind
  | some t =>
    obtain ⟨a,b,c,i⟩ := t
    obtain ⟨hm,ha,hb,hc⟩ := _root_.of_decide_eq_true ht
    rw [target,evalDet]
    intro hz
    exact (h a b c (.inl hm) i).mp hz |>.elim ha (fun e => e.elim hb hc)
theorem weighted_zero {q : Points} {T : List Row}
    (h : exactOn (eval C ∘ q) T) (w : List Weight)
    (hw : w.all (validWeight T) = true) :
    (weighted q w).denote C = 0 := by
  induction w with
  | nil => exact zero _
  | cons hd tl ih =>
    obtain ⟨⟨a,b,c⟩,p⟩ := hd
    rw [List.all_cons,Bool.and_eq_true_iff] at hw
    have hm : (a,b,c) ∈ T := _root_.of_decide_eq_true hw.1
    have he : det (eval C (q a)) (eval C (q b)) (eval C (q c)) = 0 :=
      (h a b c (.inl hm) c).mpr (.inr (.inr rfl))
    rw [weighted,Poly.denote_combine,Poly.denote_mul,evalDet,he,ih hw.2]
    grind


set_option synthInstance.maxSize 4096
local instance appDec (T : List Row) (a b c : I) :
    Decidable (Orchard.Appears T a b c) := by
  change Decidable ((a,b,c) ∈ T ∨ (b,a,c) ∈ T ∨ (a,c,b) ∈ T ∨
    (c,a,b) ∈ T ∨ (b,c,a) ∈ T ∨ (c,b,a) ∈ T)
  infer_instance

local instance outDec (T : List Row) (a b i c : I) :
    Decidable (outside T a b i c) := by
  unfold outside
  infer_instance

local instance suppDec (T : List Row) (S : List I) (op : Step I) :
    Decidable (supported T S op) := by
  cases op <;> unfold supported <;> infer_instance


def planOK (T : List Row) (S : List I) : List (Step I) → Bool
  | [] => decide (∀ i : I, i ∈ S)
  | op :: ops => decide (supported T S op) && planOK T (op.out::S) ops

theorem planOK_valid (T : List Row) (S : List I) (ops : List (Step I))
    (h : planOK T S ops = true) : plan T S ops := by
  induction ops generalizing S with
  | nil => rw [plan]; exact _root_.of_decide_eq_true h
  | cons op ops ih =>
    rw [planOK,Bool.and_eq_true_iff] at h
    exact ⟨_root_.of_decide_eq_true h.1,ih _ h.2⟩

structure Cert where
  a : I
  b : I
  c : I
  d : I
  o : I
  ops : List (Step I)
  two : Bool
  targetRow : Target
  coeff : Nat
  xp : Nat
  yp : Nat
  weights : List Weight

def Cert.params (f : Cert) : List Poly := if f.two then [X,Y] else [X]
def Cert.points (f : Cert) := runP (startP f.a f.b f.c) f.params f.ops
def Cert.scale (f : Cert) := ((X.pow f.xp).mul (Y.pow f.yp)).mulConst f.coeff
def Cert.valid (f : Cert) (T : List Row) : Bool :=
  decide ([f.a,f.b,f.c,f.d,f.o].Nodup ∧ Orchard.Appears T f.a f.b f.o ∧
    Orchard.Appears T f.c f.d f.o) &&
  planOK T [f.a,f.b,f.c,f.d] f.ops &&
  (f.params.length == (f.ops.map Step.cost).sum) &&
  validTarget T f.targetRow && (f.coeff != 0) && f.weights.all (validWeight T) &&
  (sub (f.scale.mul (target f.points f.targetRow)) (weighted f.points f.weights)).isZero

theorem pow_ne {x : K} (hx : x ≠ 0) (n : Nat) : x^n ≠ 0 := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem scale_ne [IsCharP K 0] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (f : Cert) (hc : f.coeff ≠ 0) : f.scale.denote (ctx x y) ≠ 0 := by
  have hi : (Poly.num f.coeff).denote (ctx x y) ≠ 0 := by
    rw [Poly.denote,Ne,IsCharP.intCast_eq_zero_iff 0]
    simpa using hc
  rw [Poly.denote] at hi
  have hx' := pow_ne hx f.xp
  have hy' := pow_ne hy f.yp
  rw [Cert.scale,Poly.denote_mulConst,Poly.denote_mul,
      Poly.denote_pow,Poly.denote_pow,evalX,evalY]
  grind

theorem parameters (f : Cert) (us : List K) (hl : us.length = f.params.length)
    (hu : ∀ u ∈ us, u ≠ 0) :
    ∃ x y : K, x ≠ 0 ∧ y ≠ 0 ∧ f.params.map (Poly.denote (ctx x y)) = us := by
  cases e : f.two with
  | false =>
    simp [Cert.params,e] at hl
    cases us with
    | nil => contradiction
    | cons x xs =>
      have ht : xs = [] := by simpa using hl
      subst xs
      exact ⟨x,1,hu x (by simp),by grind,by simp [Cert.params,e,evalX]⟩
  | true =>
    simp [Cert.params,e] at hl
    cases us with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil => simp at hl
      | cons y ys =>
        have ht : ys = [] := by simpa using hl
        subst ys
        exact ⟨x,y,hu x (by simp),hu y (by simp),by simp [Cert.params,e,evalX,evalY]⟩

theorem zeroBad {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (e : a*b-0=0) : False := by grind

theorem reject [IsCharP K 0] {T : List Row} (f : Cert) (h : f.valid T = true)
    (p : I → V K) (he : exactOn p T) : False := by
  simp only [Cert.valid,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,hp⟩,hl⟩,ht⟩,hc⟩,hw⟩,hz⟩ := h
  have H : Base T f.a f.b f.c f.d := ⟨f.o,hb⟩
  obtain ⟨us,_,hlen,hu,_,_,hZ⟩ := from_packing3 he H (planOK_valid _ _ _ hp)
  obtain ⟨x,y,hx,hy,hus⟩ := parameters f us (hlen.trans hl.symm) hu
  have hex : exactOn (eval (ctx x y) ∘ f.points) T := by
    rw [Cert.points,evalRun,evalStart,hus]
    intro a b c hm i
    rw [det_vol,hZ,← det_vol]
    exact he a b c hm i
  have h₁ := target_ne _ hex _ ht
  have h₂ := weighted_zero _ hex _ hw
  have h₃ := scale_ne x y hx hy f hc
  have bad := isZero_sound (ctx x y) _ hz
  rw [evalSub,Poly.denote_mul,h₂] at bad
  exact zeroBad h₃ h₁ bad
#print axioms reject

end Audit.Cert
