import CirclesSaturation
import CirclesEquality

namespace Circles.General
open Inversion Lift Classify.Twelve
variable {K : Type} [Coord K] {m : Nat}
variable {x : Fin 13 → Point K} {r : Fin 13 → Fin m → Prop}

/-- Every exact three-point line occurs, including lines through the origin. -/
def CompleteTriples (y : V → Point K) (T : List Triple) : Prop :=
  ∀ (N : Point K) (k : K), N ≠ zero → count (fun i => dot (y i) N = k) = 3 →
    ∃ t ∈ T, ∀ i, dot (y i) N = k ↔ Orientation.marked t i

structure Chart (x : Fin 13 → Point K) (r : Fin 13 → Fin m → Prop) (a : Fin 13) where
  labels : Orientation.Label (fun i => i ≠ a)
  triples : List Triple
  pack : Packing triples
  size : triples.length = val r a
  distinct : Distinct (fun i => chart x a (labels.index i))
  exact_rows : _root_.Orchard.Realizes (fun i => chart x a (labels.index i)) triples
  full_rows : CompleteTriples (fun i => chart x a (labels.index i)) triples

theorem make_chart (h : Family x r) (hf : Full x r) (a : Fin 13) :
    Nonempty (Chart x r a) := by
  obtain ⟨e,T,hT,hl,hd,hr,hs⟩ := h.encoded a
  refine ⟨⟨e,T,hT,hl,hd,hr,?_⟩⟩
  intro N k hn ht
  have hu := (e.count_reindex (fun i => dot (chart x a i) N = k)).symm.trans ht
  obtain ⟨j,hj,he⟩ := hf.contains_line h.distinct a N k hn hu
  obtain ⟨t,hm,hh⟩ := hs j hj
  exact ⟨t,hm,fun i => (he _ (e.mem i)).symm.trans (hh i)⟩

def Chart.pt {a : Fin 13} (C : Chart x r a) (i : V) := chart x a (C.labels.index i)

structure Paired (x : Fin 13 → Point K) (r : Fin 13 → Fin m → Prop) (a b : Fin 13) where
  left : Chart x r a
  right : Chart x r b
  u : V
  v : V
  ab : a ≠ b
  anchor_left : left.labels.index u = b
  anchor_right : right.labels.index v = a
  high_left : left.triples.length = 18 ∨ left.triples.length = 19
  high_right : right.triples.length = 18 ∨ right.triples.length = 19

theorem make_pair (h : Family x r) (hf : Full x r) {a b : Fin 13}
    (hab : a ≠ b) (ha : val r a = 18 ∨ val r a = 19) (hb : val r b = 18 ∨ val r b = 19) :
    Nonempty (Paired x r a b) := by
  obtain ⟨A⟩ := make_chart h hf a
  obtain ⟨B⟩ := make_chart h hf b
  obtain ⟨u,hu⟩ := A.labels.onto b (Ne.symm hab)
  obtain ⟨v,hv⟩ := B.labels.onto a hab
  exact ⟨⟨A,B,u,v,hab,hu,hv,by rw [A.size]; exact ha,by rw [B.size]; exact hb⟩⟩

variable {a b : Fin 13}

def Paired.matching (P : Paired x r a b) (i j : V) :=
  P.left.labels.index i = P.right.labels.index j

theorem Paired.match_left (P : Paired x r a b) (i : V) (hi : i ≠ P.u) :
    ∃ j, j ≠ P.v ∧ P.matching i j ∧ ∀ k, P.matching i k → k = j := by
  have ne : P.left.labels.index i ≠ b :=
    fun e => hi (P.left.labels.inj _ _ (e.trans P.anchor_left.symm))
  obtain ⟨j,hj⟩ := P.right.labels.onto _ ne
  have hn : j ≠ P.v := by
    intro e; subst j
    exact P.left.labels.mem i (hj.symm.trans P.anchor_right)
  exact ⟨j,hn,hj.symm,fun _ e => P.right.labels.inj _ _ (e.symm.trans hj.symm)⟩

theorem Paired.match_right (P : Paired x r a b) (j : V) (hj : j ≠ P.v) :
    ∃ i, i ≠ P.u ∧ P.matching i j ∧ ∀ k, P.matching k j → k = i := by
  have ne : P.right.labels.index j ≠ a :=
    fun e => hj (P.right.labels.inj _ _ (e.trans P.anchor_right.symm))
  obtain ⟨i,hi⟩ := P.left.labels.onto _ ne
  have hn : i ≠ P.u := by
    intro e; subst i
    exact P.right.labels.mem j (hi.symm.trans P.anchor_left)
  exact ⟨i,hn,hi,fun _ e => P.left.labels.inj _ _ (e.trans hi.symm)⟩

theorem Paired.same_pencil (P : Paired x r a b) (h : Family x r) (i j : V)
    (hij : P.matching i j) :
    let d := diff (x b) (x a)
    let p := x (P.left.labels.index i)
    let A := diff (P.left.pt i) (P.left.pt P.u)
    let B := diff (P.right.pt j) (P.right.pt P.v)
    Q d ≠ 0 ∧ A ≠ zero ∧ B ≠ zero ∧ Q (diff p (x a)) ≠ 0 ∧ Q (diff p (x b)) ≠ 0 ∧
      scale (Q (diff p (x a))) (frame d A) =
        scale (Q (diff p (x b))) (reverse (frame d B)) := by
  have ne : x b ≠ x a := fun e => P.ab (h.distinct _ _ e.symm)
  have ha : x (P.left.labels.index i) ≠ x a := fun e => P.left.labels.mem i (h.distinct _ _ e)
  have hb : x (P.left.labels.index i) ≠ x b :=
    fun e => P.right.labels.mem j (hij.symm.trans (h.distinct _ _ e))
  dsimp only [Chart.pt,chart]
  unfold matching at hij
  rw [P.anchor_left, P.anchor_right, ← hij]
  exact ⟨sq_ne ne,ray_ne_zero ne ha hb,ray_ne_zero (Ne.symm ne) hb ha,
    sq_ne ha,sq_ne hb,common_direction ne ha hb⟩

theorem paired_of_56 (sign : _root_.Orchard.Sign K) (cover : _root_.Orchard.Covers20)
    {c : Fin m → Circle K} (h : Valid x c) (hm : 56 ≤ m) :
    ∃ (n : Nat) (s : Fin 13 → Fin n → Prop) (a b : Fin 13),
      m ≤ n ∧ n ≤ 61 ∧ Family x s ∧ Full x s ∧
      Extends (fun i j => On (x i) (c j)) s ∧ Nonempty (Paired x s a b) := by
  obtain ⟨n,s,a,b,hn,hu,hs,hf,he,hab,ha,hb⟩ := full_pair_of_56 sign cover h hm
  exact ⟨n,s,a,b,hn,hu,hs,hf,he,make_pair hs hf hab ha hb⟩

#print axioms make_chart
#print axioms Paired.same_pencil
#print axioms paired_of_56
end Circles.General
