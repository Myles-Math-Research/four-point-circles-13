/- SPDX-License-Identifier: MIT
The three-direction test is necessary for every actual mixed match.
-/
import globalCut
namespace Circles.Space.Retained.FD.Sym
open Lean.Grind Classify.Twelve P5 Circles.Symmetric
attribute [local instance] Lean.Grind.Ring.intCast

variable {K : Type} [Field K]

theorem local_scale (L R : Nat → K × K) (l : List Nat)
    (h : ∀ i ∈ l, proportional (L i) (R i)) :
    ∃ t : K, t ≠ 0 ∧ ∀ j, coeff (l.map L) j = t * coeff (l.map R) j := by
  induction l with
  | nil => exact ⟨1,by grind,fun _ => by grind⟩
  | cons i l ih =>
    obtain ⟨s,hs,hx,hy⟩ := h i List.mem_cons_self
    obtain ⟨t,ht,he⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨s*t,by grind,?_⟩
    intro j
    cases j <;> simp only [List.map,coeff,hx,hy,he] <;> grind

def within (A : Mark) (f : Frame) : Prop :=
  let n := (A.1.blocks A.2).length
  f.1 < n ∧ f.2.1 < n ∧ f.2.2.1 < n ∧ ∀ k ∈ f.2.2.2, k < n

theorem first_marks : rows.map Prod.fst = marks true := by rfl

theorem row_bounds : ∀ r ∈ rows, within r.1 (frame r) := by
  simp only [rows,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  simp only [within,frame,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' first | apply And.intro | decide +kernel

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}
variable [IsCharP K 0]

def realRight (T : Twins P i j) : Nat → Nat → K :=
  realMat (T.right.m.arg T.right.param) (matrix (right T))

theorem matrix_eval (H : T.Pairing) (hf : T.right.m.free = false)
    (u v : T.left.Slot) :
    realRight T (route H.sigma u.val) (route H.sigma v.val) =
    T.right.m.factor ^ 3 * H.rightTable u v := by
  change eval _ (entry (matrix (right T)) H.sigma u.val v.val) = _
  rw [entry_at]
  exact Model.eval_br T.right.allowed.1 hf _ _ _

theorem pointwise (hc : Reduction.Compatible H) (hf : T.right.m.free = false)
    (a b c u : T.left.Slot) :
    proportional
      (coords (T.left.m.br T.left.root T.left.param) a.val b.val c.val u.val)
      (coords (realRight T) (route H.sigma a.val) (route H.sigma b.val)
        (route H.sigma c.val) (route H.sigma u.val)) := by
  obtain ⟨s,hs,hx,hy⟩ := hc.projective.sameXY a b c u
  have hf₀ := Model.factor_ne (K:=K) T.right.m
  let q := T.right.m.factor (K:=K) ^ 6
  have hq : q ≠ 0 := by unfold q; grind
  have hu : s / q * q = s := Field.div_mul_cancel hq
  have hn : s / q ≠ 0 := by grind
  have ex (x y : K) :
      s / q * (T.right.m.factor ^ 3 * x * (T.right.m.factor ^ 3 * y)) = s*(x*y) := by
    have hw : (T.right.m.factor ^ 3 * x * (T.right.m.factor ^ 3 * y)) = q*(x*y) := by
      unfold q
      grind
    rw [hw]
    grind
  refine ⟨s/q,hn,?_,?_⟩
  · simp only [coords,Ratios.xCoord,matrix_eval H hf,ex]
    exact hx
  · simp only [coords,Ratios.yCoord,matrix_eval H hf,ex]
    exact hy

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::l => if x ≤ y then x::y::l else y::insert x l

def sorted : List Nat → List Nat
  | [] => []
  | x::l => insert x (sorted l)

theorem insert_perm (x : Nat) (l : List Nat) : (insert x l).Perm (x::l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    rw [insert]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)

theorem sorted_perm (l : List Nat) : (sorted l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (insert_perm _ _).trans (List.Perm.cons x ih)

def classified (f : Frame) (s : List Nat) : Frame :=
  let q := route s
  (q f.1,q f.2.1,q f.2.2.1,sorted (f.2.2.2.map q))

theorem frame_reject (hc : Reduction.Compatible H) (hf : T.right.m.free = false)
    {r : Row} (hm : r ∈ rows) (he : r.1 = left T) :
    reject T.right.m.modulus (matrix (right T)) (classified (frame r) H.sigma)
      (weights r) = false := by
  obtain ⟨A,a,b,c,l,w⟩ := r
  change A = left T at he
  subst A
  have hr := all_valid (K:=K) _ hm T.left.param
  obtain ⟨ha,hb,hd,hl⟩ := row_bounds _ hm
  let q := route H.sigma
  let L := coords (T.left.m.br T.left.root T.left.param) a b c
  let R := coords (realRight T) (q a) (q b) (q c)
  have prop (u : Nat) (hu : u ∈ l) : proportional (L u) ((R ∘ q) u) :=
    pointwise hc hf ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hd⟩ ⟨u,hl u hu⟩
  obtain ⟨d,dn,he⟩ := local_scale L (R ∘ q) l prop
  obtain ⟨hv,hn⟩ := Model.valid_arg T.right.allowed.1 hf
  apply rule_reject hv hn
  change form (coeff ((sorted (l.map q)).map R)) w = 0
  have p := sorted_perm (l.map q)
  have hp := invariant (p.map R)
  rw [hp,List.map_map]
  change form (coeff (l.map L)) w = 0 at hr
  rw [homogeneous he] at hr
  grind

#print axioms frame_reject
end Circles.Space.Retained.FD.Sym

