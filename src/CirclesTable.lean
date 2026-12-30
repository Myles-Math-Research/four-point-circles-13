/- SPDX-License-Identifier: MIT -/
import CirclesKinds
import CirclesReduction

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

/-- Free models first, then increasing line count and table number. -/
def Model.rank : Model → Nat
  | .c18_4701 => 0
  | .c18_9772 => 1
  | .c19_488 => 2
  | .c19_491 => 3
  | .c18_1673 => 4
  | .c18_2498 => 5
  | .c18_2527 => 6
  | .c18_2528 => 7
  | .c18_2587 => 8
  | .c18_2588 => 9
  | .c18_5241 => 10
  | .c18_5243 => 11
  | .c18_5253 => 12
  | .c18_6056 => 13
  | .c18_8302 => 14
  | .c18_9099 => 15
  | .c19_238 => 16

def Model.key (m : Model) (r : V) := 12 * m.rank + r.val

structure MatchRow where
  a : Model × V
  b : Model × V
  sigma : List Nat
  U : List Int
  V : List Int
  g : List Int

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

/-- Increasing powers, with the empty list denoting zero. -/
def ev : List Int → K → K
  | [], _ => 0
  | z::zs, t => @Int.cast K Ring.intCast z + t * ev zs t

def Twins.Pairing.sigma (H : T.Pairing) : List Nat :=
  (List.finRange (T.left.m.blocks T.left.root).length).map (fun s => (H.perm s).val)

def MatchRow.Valid (e : MatchRow) (H : T.Pairing) : Prop :=
  e.a = (T.left.m,T.left.root) ∧ e.b = (T.right.m,T.right.root) ∧
  (∀ s, e.sigma[s.val]? = some (H.perm s).val) ∧
  ev e.V T.right.param ≠ 0 ∧ T.left.param * ev e.V T.right.param = ev e.U T.right.param ∧
  ev e.g T.right.param = 0

def Twins.ordered (T : Twins P i j) :=
  T.left.m.key T.left.root ≤ T.right.m.key T.right.root

def Validated (table : List MatchRow) (H : T.Pairing) : Prop :=
  ∃ e ∈ table, e.Valid H

def Branch (table : List MatchRow) (K : Type) [Field K] (l r : Bool) : Prop :=
  ∀ {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} (H : T.Pairing),
    Reduction.Compatible H → T.ordered → T.left.m.free = l → T.right.m.free = r →
    Validated table H

end Circles.Space.Retained
