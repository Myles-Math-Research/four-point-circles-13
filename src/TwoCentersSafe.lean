/- SPDX-License-Identifier: MIT
   Connect the certified polynomial rows to a one-sided plane test. -/
import TwoCentersPoly
import searchTail
import CirclesRemaining

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained Classify.Twelve FreeFree Witness
attribute [local instance] Lean.Grind.Ring.intCast

namespace Reduced
variable {K : Type} [Field K]
variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing} {e : MatchRow}
    {D : Reduced}

def short (p : Vec Poly) : Bool :=
  decide (p.1.length ≤ 5 ∧ p.2.1.length ≤ 5 ∧ p.2.2.1.length ≤ 5 ∧ p.2.2.2.length ≤ 5)

def bounded (D : Reduced) (e : MatchRow) : Bool :=
  D.k != 0 && e.g[0]?.getD 0 != 0 &&
  zero e.g (sub (pow [0,D.k] 5) (D.resize (coeff D.red))) &&
  (List.finRange 12).all fun u => (List.finRange 12).all fun v => short (D.point u v)

def good (D : Reduced) (e : MatchRow) := D.agree e && (!D.fixed || D.bounded e)

theorem reduce_five (p : Poly) (hp : p.length ≤ 5) (y : K) :
    ev p y = P5.eval y (take5 p) := by
  match p with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
    simp [take5,ev,P5.eval]
    <;> grind
  | _::_::_::_::_::_::_ =>
    simp only [List.length_cons] at hp
    omega

theorem easy (h : D.bounded e = true) (f : V → V) (u : Idx) (y : K) :
    D.out y f u = vect (P5.eval (D.arg y)) (D.five f u) := by
  have hs : short (D.rows f u) = true := by
    have hv := (Bool.and_eq_true _ _ |>.mp h).2
    unfold rows
    split
    · exact List.all_eq_true.mp (List.all_eq_true.mp hv _ (List.mem_finRange _)) _
        (List.mem_finRange _)
    · rfl
  have hl := _root_.of_decide_eq_true hs
  simp only [out,five,vect,reduce_five _ hl.1,reduce_five _ hl.2.1,
    reduce_five _ hl.2.2.1,reduce_five _ hl.2.2.2]

theorem base_ne [IsCharP K 0] {p : Poly} {y : K}
    (hc : p[0]?.getD 0 ≠ 0) (he : ev p y = 0) : y ≠ 0 := by
  intro h
  subst y
  cases p with
  | nil => exact hc rfl
  | cons a p =>
    change a ≠ 0 at hc
    have hn : (a:K) ≠ 0 := by simpa [IsCharP.intCast_eq_zero_iff 0] using hc
    rw [ev] at he
    grind

theorem specialize [IsCharP K 0] {y : K} (ha : D.good e = true)
    (hf : D.fixed = true) (he : ev e.g y = 0) (f : V → V) :
    P5.Valid D.red (D.arg y) ∧ D.arg y ≠ 0 ∧
    ∀ u, D.out y f u = vect (P5.eval (D.arg y)) (D.five f u) := by
  have h : D.bounded e = true := by simpa [good,hf] using (Bool.and_eq_true _ _ |>.mp ha).2
  have a := (Bool.and_eq_true _ _ |>.mp h).1
  simp only [Bool.and_eq_true,bne_iff_ne] at a
  refine ⟨?_,?_,fun u => easy h f u y⟩
  · have z := zero_sound he a.2
    rw [eval_sub,eval_pow,at_resize,ev_coeff] at z
    have t : ev [0,D.k] y = D.arg y := by simp only [ev,arg]; grind
    rw [t] at z
    unfold P5.Valid
    grind
  · have hn := base_ne a.1.2 he
    have hk : (D.k:K) ≠ 0 := by simpa [IsCharP.intCast_eq_zero_iff 0] using a.1.1
    unfold arg
    grind

theorem outside [IsCharP K 0] (ha : D.good e = true) (hv : e.Valid H) (hr : Realizes e T)
    (u : Idx) (h12 : (12 : Idx) ≠ u) (hop : e.a.2.castSucc ≠ u) :
    ∃ c : K, D.out T.right.param T.sync u = smul4 c (inferred e T u) := by
  have hu := down_spec u h12.symm
  have ne : down u ≠ T.left.root := by
    rw [hv.1] at hop
    exact fun h => hop ((congrArg Fin.castSucc h).symm.trans hu)
  rw [← hu]
  exact out_hit (Bool.and_eq_true _ _ |>.mp ha).1 hv hr ne

theorem propagate [IsCharP K 0] (ha : D.good e = true) (hv : e.Valid H)
    (hr : Realizes e T) (q : Block Idx) (h : remain e.a.1 e.b.1 e.a.2 T.sync q = true)
    (hz : zeroRow (inferred e T) q) :
    zeroRow (D.out T.right.param T.sync) q := by
  simp only [remain,avoid,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨u,v⟩,_⟩,_⟩,_⟩,_⟩ := h
  obtain ⟨_,h1⟩ := outside ha hv hr _ u.1.1.1 v.1.1.1
  obtain ⟨_,h2⟩ := outside ha hv hr _ u.1.1.2 v.1.1.2
  obtain ⟨_,h3⟩ := outside ha hv hr _ u.1.2 v.1.2
  obtain ⟨_,h4⟩ := outside ha hv hr _ u.2 v.2
  unfold zeroRow at hz ⊢
  rw [h1,h2,h3,h4,ExactNormalize.smul_det,hz]
  grind

#print axioms specialize
#print axioms propagate
end Reduced

def allReduced := (List.range 356).all (fun i => (atIndex i).good (atPair i))

theorem good_of_all (h : allReduced = true) {n : Nat} {e : MatchRow} {s : List V}
    (r : (n,e,s) ∈ Sync.retained) : (atIndex n).good e = true := by
  obtain ⟨hn,rfl⟩ := Sync.retained_eq r
  exact List.all_eq_true.mp h n (List.mem_range.mpr hn)
end Circles.TwoCenters
