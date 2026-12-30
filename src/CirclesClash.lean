/- SPDX-License-Identifier: MIT -/
import CirclesSync

namespace Circles.Space.Retained.Sync
open Lean.Grind Classify.Twelve

def reorder (k : Fin 6) (x y z : V) : Tri :=
  match k.val with
  | 0 => (x,y,z)
  | 1 => (y,x,z)
  | 2 => (x,z,y)
  | 3 => (z,x,y)
  | 4 => (y,z,x)
  | _ => (z,y,x)

def present (m : Model) (x y z : V) : Nat → Prop
  | 0 => x ∈ m.extra ∧ y ∈ m.extra ∧ z ∈ m.extra
  | n+1 => m.table[n/6]? = some (reorder (Fin.ofNat 6 n) x y z)

local instance (m : Model) (x y z : V) (k : Nat) : Decidable (present m x y z k) := by
  cases k <;> unfold present <;> infer_instance

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

theorem collinear {m : Model} {S : V → Space.Triple K} (h : m.fits S)
    {x y z : V} (hd : distinct3 x y z) {k : Nat} (hp : present m x y z k) :
    d3 (S x) (S y) (S z) = 0 := by
  apply (h x y z hd).mpr
  cases k with
  | zero => exact .inr hp
  | succ n =>
    left
    unfold present at hp
    have hh := List.mem_of_getElem? hp
    unfold _root_.Orchard.Appears
    unfold reorder at hh
    split at hh <;> grind

/-- x,y,z lie on each of the two projected lines. The direction block
    with index g contains x and omits y. This rules out the common axis. -/
def clash (e : MatchRow) (L : List V) (x y z : V) (g u v : Nat) :=
  distinct3 x y z ∧ x ≠ e.a.2 ∧ y ≠ e.a.2 ∧ z ≠ e.a.2 ∧
  x ∈ ((e.a.1.blocks e.a.2)[g]?.getD []) ∧
  y ∉ ((e.a.1.blocks e.a.2)[g]?.getD []) ∧
  present e.a.1 x y z u ∧ present e.b.1 (value L x) (value L y) (value L z) v

local instance (E : MatchRow) (L : List V) (x y z : V) (g u v : Nat) :
    Decidable (clash E L x y z g u v) := by
  unfold clash distinct3
  infer_instance

theorem avoids (q : NormalizedPair P i j) (hv : e.Valid H) (x y z : V) (g u v : Nat) :
    ¬ clash e ((List.finRange 12).map T.sync) x y z g u v := by
  unfold clash
  rw [hv.1,hv.2.1,coordinate,coordinate,coordinate]
  dsimp only
  rintro ⟨hd,hx,hy,hz,hb,hn,ha,hc⟩
  have hg : g < (T.left.m.blocks T.left.root).length := by
    apply Classical.byContradiction
    intro h
    rw [List.getElem?_eq_none (by omega)] at hb
    exact List.not_mem_nil hb
  rw [List.getElem?_eq_getElem hg] at hb hn
  have f := collinear T.left.allowed.2 hd ha
  have hd' : distinct3 (T.sync x) (T.sync y) (T.sync z) :=
    ⟨fun e => hd.1 (T.inj e),fun e => hd.2.1 (T.inj e),fun e => hd.2.2 (T.inj e)⟩
  have b := collinear T.right.allowed.2 hd' hc
  have la : change (fun k => dropA (P (T.left.labels.index k))) T.left.pt T.left.mat :=
    ⟨T.left.mat_ne,fun k => ⟨_,T.left.scale_ne k,T.left.image k⟩⟩
  have rb : change (fun k => dropB (P (T.right.labels.index k))) T.right.pt T.right.mat :=
    ⟨T.right.mat_ne,fun k => ⟨_,T.right.scale_ne k,T.right.image k⟩⟩
  have hl := (la.same_lines _ _ _).mp f
  have hr := (rb.same_lines _ _ _).mp b
  rw [T.agree x hx,T.agree y hy,T.agree z hz] at hr
  have hd'' : distinct3 (T.left.labels.index x) (T.left.labels.index y) (T.left.labels.index z) :=
    ⟨fun e => hd.1 (T.left.labels.inj _ _ e),fun e => hd.2.1 (T.left.labels.inj _ _ e),
      fun e => hd.2.2 (T.left.labels.inj _ _ e)⟩
  have ax := (double_projection (q.lines _ _ _ hd'') hl hr).1
  apply hn
  apply (T.left.has_iff (s := ⟨g,hg⟩) hb y).mpr
  apply And.intro hy
  rw [T.left_axis q,q.centerB,q.centerA,d4_ba]
  exact ax

/-- Rejection witnesses use three labels, a block index and two line
    certificates. All fields are rechecked against the actual model. -/
def denied (E : MatchRow) (L : List V) (n : Nat) : Bool :=
  decide (clash E L (Fin.ofNat 12 n) (Fin.ofNat 12 (n/12))
    (Fin.ofNat 12 (n/144)) (n/1728%12) (n/20736%128) (n/2654208))

def verify (E : MatchRow) : List (List V) → List Nat → List (List V) → Bool
  | [], [], [] => true
  | x::xs, 0::cs, y::ys => x == y && verify E xs cs ys
  | x::xs, (n+1)::cs, ys => denied E x n && verify E xs cs ys
  | _, _, _ => false

theorem survivor (q : NormalizedPair P i j) (hv : e.Valid H)
    {L : List (List V)} {C : List Nat} {Y : List (List V)}
    (ok : verify e L C Y = true) (h : (List.finRange 12).map T.sync ∈ L) :
    (List.finRange 12).map T.sync ∈ Y := by
  induction L generalizing C Y with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    cases C with
    | nil => cases Y <;> simp [verify] at ok
    | cons n ns =>
      cases n with
      | zero =>
        cases Y with
        | nil => simp [verify] at ok
        | cons y ys =>
          rw [verify,Bool.and_eq_true,beq_iff_eq] at ok
          rcases List.mem_cons.mp h with eq|m
          · exact List.mem_cons.mpr (.inl (eq.trans ok.1))
          · exact List.mem_cons_of_mem _ (ih ok.2 m)
      | succ n =>
        rw [verify,Bool.and_eq_true] at ok
        rcases List.mem_cons.mp h with eq|m
        · subst x
          exact False.elim (avoids q hv _ _ _ _ _ _ (of_decide_eq_true ok.1))
        · exact ih ok.2 m

#print axioms avoids
#print axioms survivor
end Circles.Space.Retained.Sync
