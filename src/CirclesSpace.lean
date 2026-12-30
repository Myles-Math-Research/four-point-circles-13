/- SPDX-License-Identifier: MIT -/
import CirclesKernel

/- A bound for arbitrary configurations in projective three-space.
   No quadratic-surface or convexity hypothesis is imposed on P. -/
namespace Circles.Space
open Lean.Grind Ellipse Classify.Twelve ExactNormalize

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

/- Pick a single scalar avoiding all nontrivial equations a_i + t b_i = 0.
    The stronger threshold assertion keeps the induction elementary. -/
omit [IsCharP K 0] in
private theorem threshold (u v : V → K) (L : List V) :
    ∃ c : K, ∀ t, c < t → ∀ i ∈ L, u i + t*v i = 0 → u i = 0 ∧ v i = 0 := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons i L ih =>
    obtain ⟨c,h⟩ := ih
    by_cases e : v i = 0
    · refine ⟨c,?_⟩
      intro t ht j hj hz
      rcases List.mem_cons.mp hj with rfl|hj
      · grind
      · exact h t ht j hj hz
    let r := (-u i) / v i
    have hr : r*v i = -u i := Field.div_mul_cancel e
    have ex : ∃ d : K, c ≤ d ∧ r ≤ d := by
      by_cases hc : c ≤ r
      · exact ⟨r,hc,by grind⟩
      · exact ⟨c,by grind,by grind⟩
    obtain ⟨d,hd,hdr⟩ := ex
    refine ⟨d,?_⟩
    intro t ht j hj hz
    rcases List.mem_cons.mp hj with eq|hj
    · subst j
      have : t = r := by grind
      grind
    · exact h t (by grind) j hj hz

omit [IsCharP K 0] in
private theorem avoids (u v : V → K) :
    ∃ t : K, ∀ i, u i + t*v i = 0 → u i = 0 ∧ v i = 0 := by
  obtain ⟨c,h⟩ := threshold u v (List.finRange 12)
  exact ⟨c+1, fun i => h _ (by grind) i (List.mem_finRange i)⟩

def height (u v : K) (x : Space.Triple K) := x.2.2 + u*x.1 + v*x.2.1

omit [IsCharP K 0] in
theorem chart_exists {S : V → Space.Triple K} (h : separated S) :
    ∃ u v : K, ∀ i, height u v (S i) ≠ 0 := by
  obtain ⟨u,hu⟩ := avoids (fun i => (S i).2.2) (fun i => (S i).1)
  obtain ⟨v,hv⟩ := avoids (fun i => (S i).2.2 + u*(S i).1) (fun i => (S i).2.1)
  refine ⟨u,v,?_⟩
  intro i e
  obtain ⟨hd,hy⟩ := hv i e
  obtain ⟨hz,hx⟩ := hu i hd
  obtain ⟨j,hj⟩ : ∃ j : V, i ≠ j := by
    by_cases z : i=0
    · exact ⟨1,by rw [z]; decide⟩
    · exact ⟨0,z⟩
  obtain ⟨w,hw⟩ := h i j hj
  simp only [d3,d2,hx,hy,hz] at hw
  grind

section Flatten
variable (u v : K)
def frame : Matrix3 K := ((1,0,0),(0,1,0),(u,v,1))
def flat (x : Space.Triple K) : Point K := ((height u v x)⁻¹ * x.1,(height u v x)⁻¹ * x.2.1)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem in_frame (x : Space.Triple K) (h : height u v x ≠ 0) :
    Ratios.affine (flat u v x) = rep (frame u v) (height u v x)⁻¹ x := by
  have e := Field.mul_inv_cancel h
  simp only [Ratios.affine,flat,rep,dot3,frame]
  unfold height at *
  apply Prod.ext
  · grind
  apply Prod.ext <;> grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem preserved (x y z : Space.Triple K) (s t w : K) (hs : s ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0) :
    vol (rep (frame u v) s x) (rep (frame u v) t y) (rep (frame u v) w z) = 0 ↔
    d3 x y z = 0 := by
  have md : det3 (frame u v) = 1 := by simp only [det3,frame,vol]; grind
  rw [rep_vol,md,vol_eq]
  grind
end Flatten

private theorem oriented {S : V → Space.Triple K} (hs : separated S) :
    ∃ p : V → Point K, Distinct p ∧
      @_root_.Orchard.Realizes K (coord aniso) p (allLines S) := by
  obtain ⟨u,v,h⟩ := chart_exists hs
  have hn (i : V) : (height u v (S i))⁻¹ ≠ 0 := by
    have := Field.mul_inv_cancel (h i)
    grind
  refine ⟨fun i => flat u v (S i),?_,?_⟩
  · intro i j e
    apply Classical.byContradiction
    intro ne
    obtain ⟨w,hw⟩ := hs i j ne
    apply hw
    apply (preserved u v _ _ _ _ _ 1 (hn i) (hn j) (by grind)).mp
    change flat u v (S i) = flat u v (S j) at e
    rw [← in_frame _ _ _ (h i),← in_frame _ _ _ (h j),e]
    simp only [vol]
    grind
  · intro x y z ht k
    have listed : _root_.Orchard.Appears (allLines S) x y z :=
      ht.elim (fun e => Or.inl e) (fun e => Or.inr (Or.inl e))
    have eq := allLines_exact hs _ _ _ listed k
    have det (a b c : Point K) :
        @_root_.Orchard.det K (coord aniso) a b c =
        vol (Ratios.affine a) (Ratios.affine b) (Ratios.affine c) := by
      rw [Ratios.affine_vol]
      rfl
    rw [det,in_frame _ _ _ (h x),in_frame _ _ _ (h y),in_frame _ _ _ (h k)]
    exact (preserved u v _ _ _ _ _ _ (hn x) (hn y) (hn k)).trans eq

theorem nineteen {S : V → Space.Triple K} (hs : separated S) : (allLines S).length ≤ 19 := by
  have pk := allLines_packing hs
  have top := (leave_claim _ pk).2.2.1
  obtain ⟨p,hp,r⟩ := oriented hs
  letI : Coord K := coord aniso
  have no20 : (allLines S).length ≠ 20 := fun e =>
    _root_.Orchard.classified Classify.Twenty.Kernel.covers20 _ pk e K
      Main.sign p hp r
  omega

#print axioms chart_exists
#print axioms nineteen
end Circles.Space

namespace Circles.Space
open Lean.Grind Ellipse Classify.Twelve
variable {K : Type} [Field K] {P : Idx → Vec K}

theorem counting (P : Idx → Vec K) : sum (valence P) = 4 * planes P := by
  let R := fun r => Events.single near (fun s => zeroRow P (row s)) r
  unfold valence
  rw [sum_count_swap (fun i r => member i (row r) ∧ R r)]
  apply sum_on (p := R)
  · intro r hr
    exact (count_eq fun i => ⟨And.left,fun h => ⟨h,hr⟩⟩).trans (row_four r)
  · intro r hr
    exact count_empty _ (fun i h => hr h.2)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] [IsCharP K 0]

theorem valence_le (h : noLines P) (i : Idx) : valence P i ≤ 19 := by
  by_cases hi : 6 ≤ valence P i
  · obtain ⟨e⟩ := others_exist i
    let j := e.index 0
    have hn : i ≠ j := Ne.symm (e.mem 0)
    obtain ⟨x,y,c,ht⟩ := three_directions h hn hi
    let Q := fun k => TwoCenters.normalize (P x) (P y) (P j) (P i) (P c) (P k)
    have hl : noLines Q := fun u v w hh => TwoCenters.norm_noThree ht (h _ _ _ hh)
    have he : det_map P Q id := fun u v w z => (TwoCenters.norm_zero ht _ _ _ _).symm
    have ha : Q i = a := (TwoCenters.anchors ht).1
    have sep := separated_a hl e ha
    have eq := (projected_packing hl (project_a e ha) sep).1
    rw [(same_mask he).2 i,← eq]
    exact nineteen sep
  · omega

theorem two_high (h : noLines P) (hs : 56 ≤ planes P) :
    ∃ i j, i ≠ j ∧ High P i ∧ High P j := by
  have m (i : Idx) : valence P i ≤ 17 + 2 * bit (18 ≤ valence P i) := by
    have a := valence_le h i
    by_cases e : 18 ≤ valence P i
    · rw [bit_yes e]; omega
    · rw [bit_no e]; omega
  have b := sum_mono m
  rw [counting,sum_add (fun _ => 17) (fun i => 2 * bit (18 ≤ valence P i)),
    sum_const,sum_mul] at b
  have hc : 2 ≤ count (fun i => 18 ≤ valence P i) := by
    change 2 ≤ sum (fun i => bit (18 ≤ valence P i))
    omega
  obtain ⟨i,j,hi,hj,ne⟩ := General.of_two hc
  have bi := valence_le h i
  have bj := valence_le h j
  exact ⟨i,j,ne,by unfold High; omega,by unfold High; omega⟩

theorem spatial_bound {b : Nat} (p : Main.PairBound K b) (hb : b ≤ 55)
    (h : noLines P) : planes P ≤ 55 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,j,ne,hi,hj⟩ := two_high h (by omega)
  exact hn (Nat.le_trans (p P i j h ne hi hj) hb)

theorem spatial_upper (p : Main.PairBound K 53) (h : noLines P) :
    count (fun r => exactRow P (row r)) ≤ 55 := by
  rw [count715 P h]
  exact spatial_bound p (by decide) h

def SpatialMaximum (K : Type) [Field K] (b : Nat) : Prop :=
  (∀ P : Idx → Vec K, noLines P → count (fun r => exactRow P (row r)) ≤ b) ∧
  ∃ P : Idx → Vec K, noLines P ∧ count (fun r => exactRow P (row r)) = b

theorem spatial_max (hc : Complete K) (p : Main.PairBound K 53) : SpatialMaximum K 55 := by
  refine ⟨fun _ h => spatial_upper p h,?_⟩
  obtain ⟨x,o,r,hx,ho,he⟩ := Ellipse.Audit.accepted hc
  have h := Main.converts x o r hx ho he
  have lines := paraboloid_noLines aniso h.1
  refine ⟨_,lines,Nat.le_antisymm (spatial_upper p lines) ?_⟩
  rw [count715 _ lines]
  exact valid_score aniso h

#print axioms counting
#print axioms valence_le
#print axioms two_high
#print axioms spatial_upper
#print axioms spatial_max
end Circles.Space
