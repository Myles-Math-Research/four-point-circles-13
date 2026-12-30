/- SPDX-License-Identifier: MIT
The ten free fourth-coordinate inverses and transfer of the 26 identities
to the second chart. The argument uses no arithmetic search. -/
import globalRules
import searchMarks
import sourcesFD

namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Field K]

theorem profiles_exact : profiles.map Prod.fst = marks true := by rfl

abbrev Four := Int × Int × Int × Int

def coeffs (A : Mark) : Four :=
  match A.1,A.2.val with
  | .c18_4701,0 => (-1,0,2,-1)
  | .c18_4701,1 => (0,1,1,-1)
  | .c18_4701,8 => (-1,1,2,-1)
  | .c18_9772,0 => (1,0,0,-1)
  | .c18_9772,9 => (1,1,0,-2)
  | .c19_488,0 => (-1,2,1,-1)
  | .c19_488,1 => (0,1,1,-1)
  | .c19_488,9 => (-1,2,1,-1)
  | .c19_491,0 => (2,0,-1,-1)
  | .c19_491,9 => (-1,-1,1,-1)
  | _,_ => (0,0,0,0)

def lin (p : Four) : Formula K :=
  ⟨Int.cast p.1,Int.cast p.2.1,0,0,0,Int.cast p.2.2.1,Int.cast p.2.2.2⟩

theorem formulas (A : Mark) (h : A ∈ marks true) :
    A.1.formula A.2 = (lin (coeffs A) : Formula K) := by
  rw [← profiles_exact] at h
  simp only [profiles,List.map,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (⟨-1,0,0,0,0,2,-1⟩ : Formula K) = lin (-1,0,2,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨0,1,0,0,0,1,-1⟩ : Formula K) = lin (0,1,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨-1,1,0,0,0,2,-1⟩ : Formula K) = lin (-1,1,2,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨1,0,0,0,0,0,-1⟩ : Formula K) = lin (1,0,0,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨1,1,0,0,0,0,-2⟩ : Formula K) = lin (1,1,0,-2)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨-1,2,0,0,0,1,-1⟩ : Formula K) = lin (-1,2,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨0,1,0,0,0,1,-1⟩ : Formula K) = lin (0,1,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨-1,2,0,0,0,1,-1⟩ : Formula K) = lin (-1,2,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨2,0,0,0,0,-1,-1⟩ : Formula K) = lin (2,0,-1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind
  · change (⟨-1,-1,0,0,0,1,-1⟩ : Formula K) = lin (-1,-1,1,-1)
    unfold lin
    congr 1 <;> simp only <;> grind

theorem hor_scale (p : P5.Z) (n d u : K) :
    hor p (u*n) (u*d) = u^4 * hor p n d := by
  unfold hor
  grind

theorem Fit.rescale {z : Rule} {n d u v : K} (h : Fit z n d u v) (s t : K) :
    Fit z (s*n) (s*d) (t*u) (t*v) := by
  unfold Fit at *
  rw [hor_scale,hor_scale]
  grind

theorem Fit.transfer {z : Rule} {n d u v N D U V : K} (h : Fit z n d u v)
    (hd : d ≠ 0) (hv : v ≠ 0) (hn : n * D = N * d) (hu : u * V = U * v) :
    Fit z N D U V := by
  have h₁ : D / d * d = D := Field.div_mul_cancel hd
  have h₂ : V / v * v = V := Field.div_mul_cancel hv
  have h₃ : D / d * n = N := by grind
  have h₄ : V / v * u = U := by grind
  have ht := h.rescale (D/d) (V/v)
  rw [h₁,h₂,h₃,h₄] at ht
  exact ht

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}

def rightPair (H : T.Pairing) (s : T.left.Slot) :=
  T.left.m.pair T.left.root H.rightTable s

theorem cross (hc : Reduction.Compatible H) (s : T.left.Slot) (hs : 3 ≤ s.val) :
    T.left.m.den T.left.root T.left.param s.val ≠ 0 ∧
    (rightPair H s).2 ≠ 0 ∧
    T.left.m.num T.left.root T.left.param s.val * (rightPair H s).2 =
      (rightPair H s).1 * T.left.m.den T.left.root T.left.param s.val := by
  obtain ⟨e,h⟩ := hc.left
  unfold Model.testPair at h
  dsimp only at h
  rw [e] at h
  obtain ⟨a,b,c⟩ := h.2.2 s hs
  exact ⟨b,a,by unfold rightPair; rw [c]; grind⟩

theorem transfer (hc : Reduction.Compatible H) {z : Rule}
    (r : Identity K (T.left.m,T.left.root) z) :
    ∃ s : T.left.Slot, s.val = z.1 ∧
      let p := rightPair H (T.left.m.idx T.left.root 3)
      let q := rightPair H s
      Fit z p.1 p.2 q.1 q.2 := by
  obtain ⟨h₀,h₁,h₂⟩ := r
  let s : T.left.Slot := ⟨z.1,h₁⟩
  obtain ⟨u,_,v⟩ := cross hc (T.left.m.idx T.left.root 3) (Nat.le_refl 3)
  obtain ⟨a,_,b⟩ := cross hc s h₀
  exact ⟨s,rfl,(h₂ T.left.param).transfer u a v b⟩

#print axioms formulas
#print axioms transfer
end Circles.Space.Retained.FD

