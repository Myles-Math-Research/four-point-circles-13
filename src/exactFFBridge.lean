/- SPDX-License-Identifier: MIT
  The determinant polynomials refer to the chart rows after removal of
  common polynomial factors. The scalars below relate them to the original
  rows. They need not be nonzero until the corresponding pivot is used. -/
import exactFFBad
import exactFFCheck
import exactFFData
import searchMarks
namespace Circles.FreeFree
open Lean.Grind Space Space.Retained Classify.Twelve

abbrev PointZ := Z × Z × Z
abbrev Points := List PointZ

def pts (q : Points) (i : V) := q[i.val]?.getD ([],[],[])
def area (p q r : PointZ) :=
  add (sub (mul p.2.2 (sub (mul q.1 r.2.1) (mul q.2.1 r.1)))
           (mul q.2.2 (sub (mul p.1 r.2.1) (mul p.2.1 r.1))))
      (mul r.2.2 (sub (mul p.1 q.2.1) (mul p.2.1 q.1)))

def raw (A : Data) (i a b c : Nat) : Ratio :=
  (mul (A.br i a) (A.br c b),mul (A.br i b) (A.br c a))

def rowOK (q : Points) (m : Model) (r : V) (A : Data) (i j : Nat) : Bool :=
  same (A.br i j) (area (pts q r) (pts q (m.pivot r i)) (pts q (m.pivot r j)))

def ratioOK (A : Data) (i : Nat) :=
  let f := A.cr i
  let t := raw A i 0 1 2
  same (mul f.1 t.2) (mul f.2 t.1)

def assertChart (q : Points) (m : Model) (r : V) (A : Data) : Bool :=
  let L := List.range (m.blocks r).length
  A.bad == m.bad && L.all (fun i => L.all (rowOK q m r A i)) &&
    L.all (fun i => decide (i<3) || ratioOK A i)

variable {K : Type} [Field K] {m : Model} {r : V} {A : Data}
def ev3 (q : PointZ) (t : K) : Triple K := (ev q.1 t, ev q.2.1 t, ev q.2.2 t)

theorem eval_area (p q r : PointZ) (t : K) :
    ev (area p q r) t = d3 (ev3 p t) (ev3 q t) (ev3 r t) := by
  simp only [area,eval_add,eval_mul,eval_sub,ev3,d3,d2]
  grind

def represents (q : Points) (m : Model) (K : Type) [Field K] : Prop :=
  ∀ (t : K) (i : V), ∃ l, m.points t i = ExactNormalize.scalar l (ev3 (pts q i) t)

def rawRep (A : Data) (m : Model) (r : V) (t : K) : Prop :=
  ∀ i a b c, i < (m.blocks r).length → a < (m.blocks r).length →
    b < (m.blocks r).length → c < (m.blocks r).length → ∃ l : K,
      m.br r t i a * m.br r t c b = l * ev (raw A i a b c).1 t ∧
      m.br r t i b * m.br r t c a = l * ev (raw A i a b c).2 t

structure Chart (A : Data) (m : Model) (r : V) (K : Type) [Field K] : Prop where
  bad : A.bad = m.bad
  right : ∀ t : K, rawRep A m r t
  left : ∀ t : K, ∀ i, 3 ≤ i → i < (m.blocks r).length →
    ev (A.cr i).1 t * m.den r t i = ev (A.cr i).2 t * m.num r t i

theorem chart {q : Points} (hq : represents q m K) (h : assertChart q m r A = true) :
    Chart A m r K := by
  simp only [assertChart,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at h
  have hr (t : K) : rawRep A m r t := by
    obtain ⟨k,hk⟩ := Classical.skolem.mp (hq t)
    let w := fun i => k (m.pivot r i)
    have e (i j : Nat) (hi : i < (m.blocks r).length) (hj : j < (m.blocks r).length) :
        m.br r t i j = k r * w i * w j * ev (A.br i j) t := by
      rw [eval_same (h.1.2 i hi j hj) t,eval_area]
      simp only [Model.br,hk,w,ExactNormalize.scalar,d3,d2]
      grind
    intro i a b c hi ha hb hc
    refine ⟨k r * k r * w i * w a * w b * w c,?_⟩
    rw [e i a hi ha,e i b hi hb,e c a hc ha,e c b hc hb]
    simp only [raw,eval_mul]
    grind
  refine ⟨h.1.1,hr,?_⟩
  intro t i hi hl
  obtain ⟨l,hn,hd⟩ := hr t i 0 1 2 hl (by omega) (by omega) (by omega)
  have ht := (h.2 i hl).resolve_left (by omega)
  unfold ratioOK at ht
  dsimp only at ht
  have he := eval_same ht t
  rw [eval_mul,eval_mul] at he
  rw [Model.den,Model.num,hn,hd]
  grind

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

theorem rightSample {B : Data} (H : T.Pairing) (hr : Chart B T.right.m T.right.root K)
    (k : T.left.Slot) :
    let f := T.left.m.pair T.left.root H.rightTable k
    ∃ l : K, f.1 = l * ev (sample B H.sigma k.val).1 T.right.param ∧
             f.2 = l * ev (sample B H.sigma k.val).2 T.right.param := by
  let a := T.left.m.idx T.left.root 0
  let b := T.left.m.idx T.left.root 1
  let c := T.left.m.idx T.left.root 2
  have ha : H.sigma[0]? = some (H.perm a).val := H.sigma_at a
  have hb : H.sigma[1]? = some (H.perm b).val := H.sigma_at b
  have hc : H.sigma[2]? = some (H.perm c).val := H.sigma_at c
  simp only [sample,H.sigma_at k,ha,hb,hc,Option.getD]
  exact hr.right T.right.param (H.perm k).val (H.perm a).val (H.perm b).val (H.perm c).val
    (H.perm k).isLt (H.perm a).isLt (H.perm b).isLt (H.perm c).isLt

theorem to_consistent {B : Data} (H : T.Pairing) (hc : Reduction.Compatible H)
    (hf : T.left.m.free = true) (hg : T.right.m.free = true)
    (hl : Chart A T.left.m T.left.root K) (hr : Chart B T.right.m T.right.root K) :
    consistent A B H.sigma T.left.param T.right.param := by
  refine ⟨hl.bad.symm ▸ Model.free_bad_ne hf T.left.allowed,
    hr.bad.symm ▸ Model.free_bad_ne hg T.right.allowed,?_⟩
  intro k hk hv
  have hlen : H.sigma.length = (T.left.m.blocks T.left.root).length := by
    simp [Twins.Pairing.sigma]
  rw [hlen] at hv
  let w : T.left.Slot := ⟨k,hv⟩
  have ht := hc.left.2
  unfold Model.testPair at ht
  dsimp only at ht
  rw [hc.left.1] at ht
  obtain ⟨hD,hN,eq⟩ := ht.2.2 w hk
  obtain ⟨l,hu,hd⟩ := rightSample H hr w
  rw [hd] at hD
  rw [hu,hd] at eq
  have he := hl.left T.left.param w.val hk hv
  change aligns (A.cr w.val) (sample B H.sigma w.val) T.left.param T.right.param
  unfold aligns
  grind

#print axioms chart
#print axioms to_consistent
end Circles.FreeFree
