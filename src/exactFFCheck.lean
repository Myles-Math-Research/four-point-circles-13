/- SPDX-License-Identifier: MIT
   Proof checker for pairs of free models. -/
import exactFFPoly
namespace Circles.FreeFree
open Lean.Grind Space Space.Retained Classify.Twelve
attribute [local instance] Lean.Grind.Ring.intCast

variable {K : Type} [Field K]

def aligns (L R : Ratio) (x y : K) : Prop :=
  ev R.2 y ≠ 0 ∧ ev L.1 x * ev R.2 y = ev L.2 x * ev R.1 y

def consistent (A B : Data) (s : List Nat) (x y : K) : Prop :=
  ev A.bad x ≠ 0 ∧ ev B.bad y ≠ 0 ∧
  ∀ i, 3 ≤ i → i < s.length → aligns (A.cr i) (sample B s i) x y

theorem Guess.sound {q : Guess} {L R : Ratio} {x y : K}
    (h : q.ok R = true) (a : aligns L R x y) : aligns L q.r x y := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  have e := eval_same u y
  have f := eval_same v y
  rw [eval_mul] at e f
  unfold aligns at *
  rw [← e, ← f] at a
  grind

theorem cast_ne [IsCharP K 0] {a b : Int} (h : a ≠ b) : (a:K) ≠ (b:K) := by
  have hn : a - b ≠ 0 := by omega
  have e : ((a-b:Int):K) ≠ 0 := by rw [Ne,IsCharP.intCast_eq_zero_iff 0]; simpa
  grind

theorem pivot_sound [IsCharP K 0] {L q : Ratio} {c : Int} {U V : Z} {x y : K}
    (h : checkPivot L q c U V = true) (a : aligns L q x y) :
    ev V y ≠ 0 ∧ x * ev V y = ev U y := by
  unfold checkPivot at h
  split at h
  next a₀ a₁ b₀ b₁ =>
    simp only [Bool.and_eq_true_iff,bne_iff_ne] at h
    obtain ⟨⟨⟨hc,hd⟩,hu⟩,hv⟩ := h
    have hn := cast_ne (K:=K) hc
    have det := cast_ne (K:=K) hd
    have e := eval_same hu y
    have f := eval_same hv y
    simp only [eval_scale,eval_sub] at e f
    simp only [aligns,ev] at a
    grind
  next => contradiction

theorem test_sound {A B : Data} {s : List Nat} {x y : K} {U V : Z} {p : Term}
    (h : consistent A B s x y) (ok : p.ok A B s = true)
    (hv : ev V y ≠ 0) (eq : x * ev V y = ev U y) : ev (p.test A U V) y = 0 := by
  simp only [Term.ok,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨hl,hr⟩,ho⟩,he⟩ := ok
  have f := (Guess.sound ho (h.2.2 p.i hl hr)).2
  have u := eval_hom eq (A.cr p.i).1
  have v := eval_hom eq (A.cr p.i).2
  rw [he] at u
  simp only [Term.test,eval_sub,eval_mul]
  grind

theorem combination_sound {A B : Data} {s : List Nat} {x y : K} {U V : Z}
    (h : consistent A B s x y) (hv : ev V y ≠ 0) (eq : x * ev V y = ev U y)
    (ps : List Term) (ok : ps.all (Term.ok A B s) = true) :
    ev (combination A U V ps) y = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true_iff] at ok
    rw [combination,eval_add,eval_mul,test_sound h ok.1 hv eq,ih ok.2]
    grind

theorem Cert.sound [IsCharP K 0] {A B : Data} {s : List Nat} {x y : K} {e : Cert}
    (h : consistent A B s x y) (ok : e.ok A B s = true) :
    ev e.V y ≠ 0 ∧ x * ev e.V y = ev e.U y ∧ ev e.g y = 0 := by
  simp only [Cert.ok,Bool.and_eq_true_iff,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨h3,hp⟩,hl⟩,hs⟩,ht⟩,he⟩ := ok
  obtain ⟨hv,eq⟩ := pivot_sound hl (Guess.sound hp (h.2.2 3 (by decide) h3))
  refine ⟨hv,eq,?_⟩
  have hz := eval_same he y
  rw [combination_sound h hv eq _ ht] at hz
  have hm : ev (hom e.U e.V A.bad) y ≠ 0 := by
    have hx := pow_ne hv A.bad.length
    have hy := h.1
    have := eval_hom eq A.bad
    grind
  have a := pow_ne hm e.leftPow
  have b := pow_ne h.2.1 e.rightPow
  have c := cast_ne (K:=K) hs
  simp only [goal,eval_mul,eval_pow,eval_scale] at hz
  grind

#print axioms Cert.sound
end Circles.FreeFree
