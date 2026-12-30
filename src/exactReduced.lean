/- SPDX-License-Identifier: MIT
   Derive the original Boolean test directly, with no change of the
   specialized geometric consequences. -/
import exactReducedBound
import exactReducedArithmetic
namespace Circles.TwoCenters.Kernel
open Space Space.Retained Classify.Twelve FreeFree

def F3 (x : Triple P) (p : Triple Z) : Prop :=
  Fits x.1 p.1 ∧ Fits x.2.1 p.2.1 ∧ Fits x.2.2 p.2.2

def F4 (x : Vec P) (p : Vec Z) : Prop :=
  Fits x.1 p.1 ∧ Fits x.2.1 p.2.1 ∧ Fits x.2.2.1 p.2.2.1 ∧ Fits x.2.2.2 p.2.2.2

theorem fits_chart (m : Model) (U V' : Z) (u : V) :
    F3 (asPoint m U V' u) (Witness.chart m U V' u) := by
  have h := Fits.homogeneous ((packed U).factor m.unit) (packed V')
  exact ⟨h _,h _,h _⟩

theorem fits_det {x y z : Triple P} {p q r : Triple Z}
    (hx : F3 x p) (hy : F3 y q) (hz : F3 z r) :
    Fits (det x y z) (Witness.det p q r) := by
  obtain ⟨h1,h2,h3⟩ := hx
  obtain ⟨h4,h5,h6⟩ := hy
  obtain ⟨h7,h8,h9⟩ := hz
  unfold det Witness.det
  dsimp only
  repeat' first | apply Fits.plus | apply Fits.minus | apply Fits.times | assumption

theorem fits_raw (m : Model) (r : V) (U V' : Z) (i j k : Nat) (u : V) :
    F3 (raw m r U V' i j k u) (Witness.rawPoly m r U V' i j k u) := by
  unfold raw Witness.rawPoly normalize Witness.normalize F3
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals repeat' first | apply Fits.times | apply fits_det | apply fits_chart

theorem fits_expanded (D : Reduced) (u v : V) :
    F4 (expanded D u v) (D.expanded u v) := by
  have h := Fits.homogeneous (packed [0,D.k]) (packed [1])
  exact ⟨h _,h _,h _,h _⟩

theorem fits_pick {x : Triple P} {p : Triple Z} (s : Bool) (h : F3 x p) :
    Fits (Reduced.pick s x) (Reduced.pick s p) := by
  cases s
  · exact h.2.1
  · exact h.1

theorem align_sound {g : Poly} {s : Bool} {p : Vec P} {q : Vec Z}
    {L R : Triple P} {l r : Triple Z}
    (hp : F4 p q) (hl : F3 L l) (hr : F3 R r)
    (h : align g s p L R = true) : Reduced.align g s q l r = true := by
  have a := fits_pick (x:=(p.1,p.2.1,p.2.2.1)) (p:=(q.1,q.2.1,q.2.2.1))
    s ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have b := fits_pick s hl
  have c := fits_pick s hr
  simp only [align,Reduced.align,Bool.and_eq_true_iff] at h ⊢
  exact ⟨⟨⟨acceptsCode_sound ((hp.1.times b).minus (a.times hl.1)) h.1.1.1,
    acceptsCode_sound ((hp.2.1.times b).minus (a.times hl.2.1)) h.1.1.2⟩,
    acceptsCode_sound ((hp.2.2.1.times b).minus (a.times hl.2.2)) h.1.2⟩,
    acceptsCode_sound ((hp.2.2.2.times c).minus (a.times hr.2.2)) h.2⟩

theorem agree_sound {D : Reduced} {e : MatchRow} (h : agree D e = true) :
    D.agree e = true := by
  simp only [agree,Reduced.agree,List.all_eq_true] at h ⊢
  intro s hs u hu v hv
  exact align_sound (fits_expanded D u v)
    (fits_raw e.a.1 e.a.2 e.U e.V 0 1 2 u)
    (fits_raw e.b.1 e.b.2 [0,1] [1] (e.sigma[0]?.getD 0)
      (e.sigma[1]?.getD 0) (e.sigma[2]?.getD 0) v)
    (h s hs u hu v hv)

theorem quick_sound {i : Nat} (h : quick i = true) :
    (atIndex i).good (atPair i) = true := by
  rw [quick,Bool.and_eq_true_iff] at h
  rw [Reduced.good,Bool.and_eq_true_iff]
  exact ⟨agree_sound h.1,h.2⟩

theorem reduced_table : allReduced = true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact quick_sound (List.all_eq_true.mp numerical i hi)

#print axioms quick_sound
#print axioms reduced_table
end Circles.TwoCenters.Kernel
