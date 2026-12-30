/- SPDX-License-Identifier: MIT -/
import CirclesLociProof

/- A line and a circumference are both subsets of the real plane.
   Different equations of the same locus never yield additional objects. -/
namespace CircleAndLineSets
open CircleParameters Circles.Space
open OMA.S_maximum_four_point_circles_in_the_plane (count_filter)

/-- A nondegenerate affine line containing exactly four points of P. -/
def FourLine (P : Finset Point) (L : Set Point) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ L = {x | a*x.1 + b*x.2 + c = 0}) ∧
  ∃ B : Finset Point, B.card = 4 ∧ ∀ x, x ∈ B ↔ x ∈ P ∧ x ∈ L

def Families (P : Finset Point) (C D : Finset (Set Point)) : Prop :=
  CircleSets.AllCircles P C ∧ ∀ L, L ∈ D ↔ FourLine P L

/-- The combined count attains n. Every thirteen-point set has a complete
    list of all such circles and all such lines with combined size at most n. -/
def Maximum (n : ℕ) : Prop :=
  (∃ P : Finset Point, P.card = 13 ∧ ∃ C D, Families P C D ∧ C.card + D.card = n) ∧
  ∀ P : Finset Point, P.card = 13 → ∃ C D, Families P C D ∧ C.card + D.card ≤ n

theorem exclusive {P : Finset Point} {L : Set Point} (hc : CircleSets.Four P L) :
    ¬FourLine P L := by
  obtain ⟨⟨⟨x,y⟩,s⟩,⟨hs,_⟩,rfl⟩ := (CircleSets.four_iff P L).mp hc
  obtain ⟨r,⟨hr,er⟩,_⟩ := positive_root hs
  change r^2 = s at er
  rintro ⟨⟨a,b,c,h,e⟩,_⟩
  have test (u v : ℝ) (hu : (u-x)^2+(v-y)^2=s) : a*u+b*v+c=0 := by
    have m : (u,v) ∈ squaredLocus ((x,y),s) := hu
    rw [e] at m
    exact m
  have east := test (x+r) y (by grind)
  have west := test (x-r) y (by grind)
  have north := test x (y+r) (by grind)
  have south := test x (y-r) (by grind)
  have ha : a*r = 0 := by grind
  have hb : b*r = 0 := by grind
  exact h.elim (fun hn => mul_ne_zero hn hr.ne' ha) (fun hn => mul_ne_zero hn hr.ne' hb)

private def good (P : Finset Point) (L : Set Point) : Prop :=
  CircleSets.Four P L ∨ FourLine P L

/-- The lift is valid on the entire locus, including points outside P. -/
private theorem lifted {P : Finset Point} {L : Set Point} (h : good P L) :
    ∃ v : Vec ℝ, v ≠ (0,0,0,0) ∧ ∀ x, x ∈ L ↔ dot4 v (paraboloid x) = 0 := by
  rcases h with hc|⟨⟨a,b,c,hn,rfl⟩,_⟩
  · obtain ⟨q,_,rfl⟩ := (CircleSets.four_iff P L).mp hc
    let t : Circles.Circle ℝ := ⟨q.1,q.2⟩
    refine ⟨eqn t,eqn_nonzero t,fun x => ?_⟩
    change (x.1-q.1.1)^2 + (x.2-q.1.2)^2 = q.2 ↔ _
    rw [pow_two,pow_two]
    exact on_eqn Circles.Ellipse.aniso x t
  · have ne : (a,b,(0:ℝ),c) ≠ (0,0,0,0) := by
      intro e
      exact hn.elim (fun ha => ha (congrArg Prod.fst e))
        (fun hb => hb (congrArg (fun v : Vec ℝ => v.2.1) e))
    refine ⟨(a,b,0,c),ne,fun x => ?_⟩
    change a*x.1+b*x.2+c=0 ↔ _
    simp only [dot4,paraboloid,zero_mul,add_zero,mul_one]

private theorem enumerate (P : Finset Point) (hp : P.card = 13) :
    ∃ e : Fin 13 ↪ Point, Finset.univ.map e = P := by
  let b := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans hp)).symm
  let e : Fin 13 ↪ Point := ⟨fun i => (b i).val,fun _ _ eq => b.injective (Subtype.ext eq)⟩
  refine ⟨e,Finset.ext fun x => ?_⟩
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (b i).property
  · intro hx
    obtain ⟨i,hi⟩ := b.surjective ⟨x,hx⟩
    exact ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

private def cut (e : Fin 13 ↪ Point) (r : Fin 715) : Set Point :=
  {x | d4 (paraboloid (e (row r).1)) (paraboloid (e (row r).2.1))
    (paraboloid (e (row r).2.2.1)) (paraboloid x) = 0}

/-- The first three lifted labels determine the entire section for a given row. -/
private theorem covered (e : Fin 13 ↪ Point) {L : Set Point}
    (h : good (Finset.univ.map e) L) :
    ∃ r, exactRow (fun i => paraboloid (e i)) (row r) ∧ cut e r = L := by
  classical
  obtain ⟨B,hB,hmem⟩ := h.elim And.right And.right
  have eq : B = (Finset.univ.map e).filter (fun x => x ∈ L) := by
    apply Finset.ext
    intro x
    rw [hmem,Finset.mem_filter]
  rw [eq,Finset.filter_map,Finset.card_map] at hB
  have four : Circles.count (fun i => e i ∈ L) = 4 := (count_filter _).trans hB
  obtain ⟨q,hq,hq'⟩ := support_four four
  obtain ⟨r,hr⟩ := row_census.complete q hq
  obtain ⟨v,hv,inc⟩ := lifted h
  have occ (i : Fin 13) : dot4 v (paraboloid (e i)) = 0 ↔ member i (row r) :=
    (inc _).symm.trans ((hq' i).trans (hr i).symm)
  refine ⟨r,⟨v,hv,occ⟩,Set.ext fun x => ?_⟩
  have nt := paraboloid_noLines Circles.Ellipse.aniso
    (x := fun i => e i) (fun _ _ he => e.injective he) _ _ _ (row_census.valid r).1
  have same := plane_iff nt hv ((occ _).mpr (Or.inl rfl))
    ((occ _).mpr (Or.inr (Or.inl rfl))) ((occ _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    (paraboloid x)
  exact same.symm.trans (inc x).symm

theorem upper {n : ℕ} (hs : SpatialMaximum ℝ n) (P : Finset Point) (hp : P.card = 13) :
    ∃ C D, Families P C D ∧ C.card + D.card ≤ n := by
  classical
  obtain ⟨e,rfl⟩ := enumerate P hp
  let Q := Finset.univ.map e
  let R := fun r => exactRow (fun i => paraboloid (e i)) (row r)
  let rows' := Finset.univ.filter R
  let F := ((rows'.image (cut e)).filter (good Q))
  have bound : rows'.card ≤ n := by
    rw [show rows'.card = Circles.count R from (count_filter R).symm]
    exact hs.1 _ (paraboloid_noLines Circles.Ellipse.aniso (x := fun i => e i)
      (fun _ _ he => e.injective he))
  have allF (L : Set Point) : L ∈ F ↔ good Q L := by
    unfold F
    rw [Finset.mem_filter]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨r,hR,he⟩ := covered e h
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR⟩,he⟩
  refine ⟨F.filter (CircleSets.Four Q),F.filter (fun L => ¬CircleSets.Four Q L),
    ⟨fun L => ?_,fun L => ?_⟩,?_⟩
  · rw [Finset.mem_filter,allF]
    exact ⟨And.right,fun hc => ⟨Or.inl hc,hc⟩⟩
  · rw [Finset.mem_filter,allF]
    exact ⟨fun h => Or.resolve_left h.1 h.2,fun hl => ⟨Or.inr hl,fun hc => exclusive hc hl⟩⟩
  · rw [Finset.card_filter_add_card_filter_not]
    exact le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_image_le bound)

theorem of_bounds {n : ℕ} (hs : SpatialMaximum ℝ n)
    (hc : CircleSets.ExactGeometricMaximum n) : Maximum n := by
  obtain ⟨P,hp,C,hC,hfull⟩ := hc.1
  obtain ⟨C',D,hh,le⟩ := upper hs P hp
  have e : C' = C := Finset.ext fun L => (hh.1 L).trans (hfull L).symm
  rw [e,hC] at le
  exact ⟨⟨P,hp,C',D,hh,by rw [e,hC]; omega⟩,upper hs⟩

theorem exactMaximum : Maximum 55 :=
  of_bounds OMA.S_maximum_four_point_circles_in_the_plane.spatial CircleSets.exactMaximum

#print axioms exclusive
#print axioms upper
#print axioms of_bounds
#print axioms exactMaximum
end CircleAndLineSets
