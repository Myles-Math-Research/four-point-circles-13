/- SPDX-License-Identifier: MIT
   The site formulation counts labeled points and distinct pairs of a center
   and a squared radius. Here we prove its equivalence to counting the full
   set of qualifying circumferences as subsets of the real plane. -/
import CirclesReal

namespace CircleParameters

/-- Completeness supplies the positive square root without any analysis import.
    At a putative wrong supremum r, the comparison value (w r + x)/(r+w)
    moves towards the root but stays on the same side, since w² > x. -/
theorem positive_root {x : ℝ} (hx : 0 < x) : ∃! r : ℝ, 0 < r ∧ r^2 = x := by
  let S := {t : ℝ | 0 ≤ t ∧ t^2 ≤ x}
  let w := x + 1
  have hw : 0 < w := add_pos hx one_pos
  have hw2 : x < w^2 := by
    have := sq_nonneg x
    unfold w
    grind
  have zero : (0 : ℝ) ∈ S := ⟨le_rfl,by simpa using hx.le⟩
  have ub : BddAbove S := ⟨w, fun t ht => (sq_le_sq₀ ht.1 hw.le).mp (ht.2.trans hw2.le)⟩
  obtain ⟨r,h⟩ := Real.exists_isLUB ⟨0,zero⟩ ub
  have hr : 0 ≤ r := h.1 zero
  have hd : 0 < r+w := add_pos_of_nonneg_of_pos hr hw
  let b := (w*r+x)/(r+w)
  have hb : 0 < b := div_pos (add_pos_of_nonneg_of_pos (mul_nonneg hw.le hr) hx) hd
  have e : b*(r+w) = w*r+x := div_mul_cancel₀ _ hd.ne'
  have e2 : b^2*(r+w)^2 = (w*r+x)^2 := by rw [← mul_pow,e]
  have main : (b^2-x)*(r+w)^2 = (r^2-x)*(w^2-x) := by grind
  have eq : r^2 = x := by
    rcases lt_trichotomy (r^2) x with hl|he|hg
    · have h1 : 0 < (b-r)*(r+w) := by
        rw [sub_mul,e]
        grind
      have h2 : 0 < (x-b^2)*(r+w)^2 := by
        have := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hw2)
        grind
      have lt := lt_of_sub_pos (pos_of_mul_pos_left h1 hd.le)
      have lt2 := lt_of_sub_pos (pos_of_mul_pos_left h2 (sq_nonneg _))
      exact (lt.not_ge (h.1 (show b ∈ S from ⟨hb.le,lt2.le⟩))).elim
    · exact he
    · have h1 : 0 < (r-b)*(r+w) := by
        rw [sub_mul,e]
        grind
      have h2 : 0 < (b^2-x)*(r+w)^2 := by
        rw [main]
        exact mul_pos (sub_pos.mpr hg) (sub_pos.mpr hw2)
      have lt := lt_of_sub_pos (pos_of_mul_pos_left h1 hd.le)
      have lt2 := lt_of_sub_pos (pos_of_mul_pos_left h2 (sq_nonneg _))
      exact (lt.not_ge (h.2 fun t ht => (sq_le_sq₀ ht.1 hb.le).mp (ht.2.trans lt2.le))).elim
  have hpos : 0 < r := by
    rcases hr.eq_or_lt with hz|hp
    · rw [← hz] at eq
      grind
    · exact hp
  exact ⟨r,⟨hpos,eq⟩,fun s hs => (sq_eq_sq₀ hs.1.le hr).mp (hs.2.trans eq.symm)⟩

#print axioms positive_root

abbrev Point := ℝ × ℝ
abbrev Pair := Point × ℝ
abbrev Positive := {p : Pair // 0 < p.2}

def squaredLocus (p : Pair) : Set Point :=
  {x | (x.1-p.1.1)^2 + (x.2-p.1.2)^2 = p.2}

/-- In fact containment of the first circumference suffices. -/
theorem unique_of_subset {p q : Pair} (hp : 0 < p.2)
    (h : squaredLocus p ⊆ squaredLocus q) : p = q := by
  obtain ⟨⟨a,b⟩,s⟩ := p
  obtain ⟨⟨c,d⟩,t⟩ := q
  obtain ⟨r,⟨hr,er⟩,_⟩ := positive_root hp
  change r^2 = s at er
  have inc (x y : ℝ) (hx : (x-a)^2+(y-b)^2 = s) : (x-c)^2+(y-d)^2 = t :=
    h (show (x,y) ∈ squaredLocus ((a,b),s) from hx)
  have east := inc (a+r) b (by grind)
  have west := inc (a-r) b (by grind)
  have north := inc a (b+r) (by grind)
  have south := inc a (b-r) (by grind)
  have hf : (4:ℝ)*r ≠ 0 := mul_ne_zero (by grind) hr.ne'
  have hx : (4:ℝ)*r*(a-c) = 0 := by grind
  have hy : (4:ℝ)*r*(b-d) = 0 := by grind
  have ac := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hf)
  have bd := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hf)
  exact Prod.ext (Prod.ext ac bd) (show s = t by grind)

theorem squared_iff {p q : Pair} (hp : 0 < p.2) :
    squaredLocus p = squaredLocus q ↔ p = q :=
  ⟨fun h => unique_of_subset hp h.subset,congrArg squaredLocus⟩

private noncomputable def root (x : ℝ) (hx : 0 < x) : ℝ :=
  Classical.choose (positive_root hx).exists

private theorem root_spec (x : ℝ) (hx : 0 < x) :
    0 < root x hx ∧ (root x hx)^2 = x :=
  Classical.choose_spec (positive_root hx).exists

/-- From (center, radius) to (center, squared radius). -/
noncomputable def squareRadius : Positive ≃ Positive where
  toFun p := ⟨(p.val.1,p.val.2^2), sq_pos_of_pos p.property⟩
  invFun q := ⟨(q.val.1,root q.val.2 q.property),(root_spec _ q.property).1⟩
  left_inv p := by
    have hs := root_spec _ (sq_pos_of_pos p.property)
    exact Subtype.ext (Prod.ext rfl ((sq_eq_sq₀ hs.1.le p.property.le).mp hs.2))
  right_inv q := Subtype.ext (Prod.ext rfl (root_spec _ q.property).2)

theorem squareRadius_apply (p : Positive) :
    (squareRadius p).val = (p.val.1,p.val.2^2) := rfl

private theorem distance_exists (x c : Point) :
    ∃ t : ℝ, 0 ≤ t ∧ t^2 = (x.1-c.1)^2 + (x.2-c.2)^2 := by
  have h := add_nonneg (sq_nonneg (x.1-c.1)) (sq_nonneg (x.2-c.2))
  rcases h.eq_or_lt with he|hp
  · exact ⟨0,le_rfl,by simpa using he⟩
  · exact ⟨root _ hp,(root_spec _ hp).1.le,(root_spec _ hp).2⟩

/-- Euclidean distance as the nonnegative square root of squared distance. -/
noncomputable def distance (x c : Point) : ℝ := Classical.choose (distance_exists x c)

theorem distance_spec (x c : Point) :
    0 ≤ distance x c ∧ (distance x c)^2 = (x.1-c.1)^2 + (x.2-c.2)^2 :=
  Classical.choose_spec (distance_exists x c)

def radiusLocus (p : Pair) : Set Point := {x | distance x p.1 = p.2}

theorem same_locus (p : Positive) :
    radiusLocus p.val = squaredLocus (squareRadius p).val := by
  apply Set.ext
  intro x
  change distance x p.val.1 = p.val.2 ↔
    (x.1-p.val.1.1)^2 + (x.2-p.val.1.2)^2 = p.val.2^2
  have hd := distance_spec x p.val.1
  rw [← hd.2]
  exact (sq_eq_sq₀ hd.1 p.property.le).symm

theorem inverse_locus (q : Positive) :
    radiusLocus (squareRadius.symm q).val = squaredLocus q.val := by
  rw [same_locus,squareRadius.apply_symm_apply]

theorem radius_iff (p q : Positive) :
    radiusLocus p.val = radiusLocus q.val ↔ p = q := by
  rw [same_locus,same_locus,squared_iff (squareRadius p).property]
  exact ⟨fun h => squareRadius.injective (Subtype.ext h),
    fun h => congrArg (fun z => (squareRadius z).val) h⟩

#print axioms unique_of_subset
#print axioms squared_iff
#print axioms squareRadius
#print axioms squareRadius_apply
#print axioms distance_spec
#print axioms same_locus
#print axioms inverse_locus
#print axioms radius_iff
end CircleParameters

namespace Correspondence
open OMA.S_maximum_four_point_circles_in_the_plane

abbrev Point := ℝ × ℝ
abbrev Circle := Point × ℝ

/-- P is an unordered set of points. A circle is its center and squared radius. -/
def Qualifies (P : Finset Point) (c : Circle) : Prop :=
  0 < c.2 ∧ (P.filter fun x =>
    (x.1 - c.1.1)^2 + (x.2 - c.1.2)^2 = c.2).card = 4

def Family (P : Finset Point) (m : ℕ) : Prop :=
  ∃ f : Fin m → Circle, Function.Injective f ∧ ∀ i, Qualifies P (f i)

/-- C contains every qualifying circle exactly once. No 13-point set admits
    n+1 pairwise different qualifying circles. -/
def ExactMaximum (n : ℕ) : Prop :=
  (∃ P : Finset Point, P.card = 13 ∧ ∃ C : Finset Circle,
    C.card = n ∧ ∀ c, c ∈ C ↔ Qualifies P c) ∧
  ∀ P : Finset Point, P.card = 13 → ¬Family P (n+1)

private theorem enumerate {α : Type} (s : Finset α) {n : ℕ} (h : s.card = n) :
    ∃ e : Fin n ↪ α, Finset.univ.map e = s := by
  let b : Fin n ≃ ↥s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans h)).symm
  let e : Fin n ↪ α := ⟨fun i => (b i).val, fun _ _ h => b.injective (Subtype.ext h)⟩
  refine ⟨e,Finset.ext fun x => ?_⟩
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (b i).property
  · intro hx
    obtain ⟨i,hi⟩ := b.surjective ⟨x,hx⟩
    exact ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

theorem attainable_iff (m : ℕ) :
    Attainable m ↔ ∃ P : Finset Point, P.card = 13 ∧ Family P m := by
  constructor
  · rintro ⟨p,o,r,hp,ho,h⟩
    let e : Fin 13 ↪ Point := ⟨p,hp⟩
    refine ⟨Finset.univ.map e,by rw [Finset.card_map,Finset.card_univ,Fintype.card_fin],
      fun i => (o i,r i),ho,fun i => ?_⟩
    rw [Qualifies,Finset.filter_map,Finset.card_map]
    exact h i
  · rintro ⟨P,hp,f,hf,h⟩
    obtain ⟨e,rfl⟩ := enumerate P hp
    refine ⟨e,fun i => (f i).1,fun i => (f i).2,e.injective,hf,fun i => ?_⟩
    have hi := h i
    rw [Qualifies,Finset.filter_map,Finset.card_map] at hi
    exact hi

theorem add_missing {P : Finset Point} {m : ℕ} {f : Fin m → Circle} {c : Circle}
    (hf : Function.Injective f) (h : ∀ i, Qualifies P (f i))
    (hc : Qualifies P c) (hm : c ∉ Set.range f) : Family P (m+1) := by
  refine ⟨Fin.cons c f,Fin.cons_injective_of_injective hm hf,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact hc
  | succ j => rw [Fin.cons_succ]; exact h j

theorem Family.restrict {P : Finset Point} {k m : ℕ} (h : Family P m) (le : k ≤ m) :
    Family P k := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f ∘ Fin.castLE le,hf.comp (Fin.castLE_injective le),fun i => h _⟩

theorem maximum_iff (n : ℕ) :
    IsGreatest {m : ℕ | Attainable m} n ↔ ExactMaximum n := by
  constructor
  · intro hg
    have limit (P : Finset Point) (hp : P.card = 13) (h : Family P (n+1)) : False :=
      Nat.not_succ_le_self n (hg.2 ((attainable_iff _).mpr ⟨P,hp,h⟩))
    obtain ⟨P,hp,f,hf,h⟩ := (attainable_iff n).mp hg.1
    let e : Fin n ↪ Circle := ⟨f,hf⟩
    refine ⟨⟨P,hp,Finset.univ.map e,by rw [Finset.card_map,Finset.card_univ,Fintype.card_fin],
      fun c => ?_⟩,limit⟩
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact h i
    · intro hc
      by_contra hm
      exact limit P hp (add_missing hf h hc (fun ⟨i,hi⟩ => hm ⟨i,Finset.mem_univ _,hi⟩))
  · rintro ⟨⟨P,hp,C,hn,h⟩,limit⟩
    obtain ⟨e,rfl⟩ := enumerate C hn
    refine ⟨(attainable_iff n).mpr ⟨P,hp,e,e.injective,fun i =>
      (h _).mp (Finset.mem_map_of_mem e (Finset.mem_univ i))⟩,?_⟩
    intro m hm
    obtain ⟨Q,hq,f⟩ := (attainable_iff m).mp hm
    exact Nat.le_of_not_gt (fun hlt => limit Q hq (f.restrict hlt))

theorem answer_iff : IsGreatest {m : ℕ | Attainable m} 55 ↔ ExactMaximum 55 :=
  maximum_iff 55

#print axioms attainable_iff
#print axioms add_missing
#print axioms Family.restrict
#print axioms maximum_iff
#print axioms answer_iff
end Correspondence

namespace CircleSets
open OMA.S_maximum_four_point_circles_in_the_plane
open CircleParameters

/-- L is an ordinary Euclidean circumference of positive radius and P ∩ L
    consists of exactly four points. -/
def Four (P : Finset Point) (L : Set Point) : Prop :=
  (∃ o : Point, ∃ r : ℝ, 0 < r ∧ L = {x | distance x o = r}) ∧
  ∃ B : Finset Point, B.card = 4 ∧ ∀ x, x ∈ B ↔ x ∈ P ∧ x ∈ L

/-- Some set of thirteen points has exactly n such circumferences. For every
    set of thirteen points, every finite set of such circumferences has size
    at most n. A circumference is itself a set of points in the plane. -/
def Maximum (n : ℕ) : Prop :=
  (∃ P : Finset Point, P.card = 13 ∧ ∃ F : Finset (Set Point),
    F.card = n ∧ ∀ L, L ∈ F ↔ Four P L) ∧
  ∀ P : Finset Point, P.card = 13 → ∀ F : Finset (Set Point),
    (∀ L ∈ F, Four P L) → F.card ≤ n

theorem four_iff (P : Finset Point) (L : Set Point) :
    Four P L ↔ ∃ q : Pair, Correspondence.Qualifies P q ∧ squaredLocus q = L := by
  constructor
  · rintro ⟨⟨o,r,hr,rfl⟩,B,hB,h⟩
    let p : Positive := ⟨(o,r),hr⟩
    let q := squareRadius p
    have eq : squaredLocus q.val = {x | distance x o = r} := (same_locus p).symm
    refine ⟨q.val,⟨q.property,?_⟩,eq⟩
    rw [← hB]
    apply congrArg Finset.card
    apply Finset.ext
    intro x
    rw [Finset.mem_filter,h]
    change (x ∈ P ∧ x ∈ squaredLocus q.val) ↔ x ∈ P ∧ x ∈ {x | distance x o = r}
    rw [eq]
  · rintro ⟨q,⟨hq,hB⟩,rfl⟩
    let p := squareRadius.symm ⟨q,hq⟩
    refine ⟨⟨p.val.1,p.val.2,p.property,(inverse_locus ⟨q,hq⟩).symm⟩,
      P.filter (fun x => (x.1-q.1.1)^2+(x.2-q.1.2)^2 = q.2),hB,?_⟩
    intro x
    exact Finset.mem_filter

theorem family_iff (P : Finset Point) (m : ℕ) :
    Correspondence.Family P m ↔
      ∃ F : Finset (Set Point), F.card = m ∧ ∀ L ∈ F, Four P L := by
  constructor
  · rintro ⟨f,hf,h⟩
    let e : Fin m ↪ Set Point := ⟨fun i => squaredLocus (f i),
      fun i _ eq => hf ((squared_iff (h i).1).mp eq)⟩
    refine ⟨Finset.univ.map e,by rw [Finset.card_map,Finset.card_univ,Fintype.card_fin],?_⟩
    intro L hL
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hL
    exact (four_iff P _).mpr ⟨f i,h i,rfl⟩
  · rintro ⟨F,hF,h⟩
    let e : Fin m ≃ ↥F := (Fintype.equivFinOfCardEq ((Fintype.card_coe F).trans hF)).symm
    have ex (i : Fin m) : ∃ q, Correspondence.Qualifies P q ∧ squaredLocus q = (e i).val :=
      (four_iff P _).mp (h _ (e i).property)
    let f := fun i => Classical.choose (ex i)
    have hs (i : Fin m) : Correspondence.Qualifies P (f i) ∧ squaredLocus (f i) = (e i).val :=
      Classical.choose_spec (ex i)
    refine ⟨f,?_,fun i => (hs i).1⟩
    intro i j eq
    exact e.injective (Subtype.ext ((hs i).2.symm.trans ((congrArg squaredLocus eq).trans (hs j).2)))

theorem maximum_iff (n : ℕ) : IsGreatest {m : ℕ | Attainable m} n ↔ Maximum n := by
  classical
  constructor
  · intro hg
    obtain ⟨⟨P,hp,C,hC,h⟩,limit⟩ := (Correspondence.maximum_iff n).mp hg
    refine ⟨⟨P,hp,C.image squaredLocus,?_,?_⟩,?_⟩
    · rw [← hC,Finset.card_image_iff]
      intro u hu v _ eq
      exact (squared_iff ((h u).mp hu).1).mp eq
    · intro L
      simp only [Finset.mem_image,h,four_iff]
    · intro Q hq F hf
      have allF := (family_iff Q F.card).mpr ⟨F,rfl,hf⟩
      exact Nat.le_of_not_gt (fun lt => limit Q hq (allF.restrict lt))
  · rintro ⟨⟨P,hp,F,hF,h⟩,limit⟩
    refine ⟨(Correspondence.attainable_iff n).mpr ⟨P,hp,
      (family_iff P n).mpr ⟨F,hF,fun L hh => (h L).mp hh⟩⟩,?_⟩
    intro m hm
    obtain ⟨Q,hq,hfam⟩ := (Correspondence.attainable_iff m).mp hm
    obtain ⟨G,hG,hqG⟩ := (family_iff Q m).mp hfam
    exact hG ▸ limit Q hq G hqG

/-- A uniform bound on finite subfamilies implies that the whole collection
    is finite. Either a set of size n attains the bound or n can be lowered. -/
private theorem exhaust {α : Type} (good : α → Prop) (n : ℕ)
    (limit : ∀ F : Finset α, (∀ x ∈ F, good x) → F.card ≤ n) :
    ∃ F : Finset α, F.card ≤ n ∧ ∀ x, x ∈ F ↔ good x := by
  classical
  induction n with
  | zero =>
    refine ⟨∅,by simp,fun x => ⟨fun h => (Finset.notMem_empty x h).elim,fun hx => ?_⟩⟩
    have bad := limit {x} (by simpa using hx)
    simp at bad
  | succ n ih =>
    by_cases he : ∃ F : Finset α, F.card = n+1 ∧ ∀ x ∈ F, good x
    · obtain ⟨F,hF,h⟩ := he
      refine ⟨F,hF.le,fun x => ⟨h x,fun hx => ?_⟩⟩
      by_contra miss
      have bad := limit (insert x F) (by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hm
        · exact hx
        · exact h y hm)
      rw [Finset.card_insert_of_notMem miss,hF] at bad
      exact Nat.not_succ_le_self _ bad
    · obtain ⟨F,hF,h⟩ := ih (fun G hg =>
        Nat.le_of_lt_succ (lt_of_le_of_ne (limit G hg) fun e => he ⟨G,e,hg⟩))
      exact ⟨F,Nat.le_succ_of_le hF,h⟩

/-- The complete family of circumferences for every eligible point set. -/
def AllCircles (P : Finset Point) (F : Finset (Set Point)) : Prop :=
  ∀ L, L ∈ F ↔ Four P L

def ExactGeometricMaximum (n : ℕ) : Prop :=
  (∃ P : Finset Point, P.card = 13 ∧ ∃ F : Finset (Set Point),
    F.card = n ∧ AllCircles P F) ∧
  ∀ P : Finset Point, P.card = 13 → ∃ F : Finset (Set Point),
    F.card ≤ n ∧ AllCircles P F

theorem geometric_iff (n : ℕ) :
    IsGreatest {m : ℕ | Attainable m} n ↔ ExactGeometricMaximum n := by
  rw [maximum_iff]
  constructor
  · exact fun h => ⟨h.1,fun P hp => exhaust (Four P) n (h.2 P hp)⟩
  · intro h
    refine ⟨h.1,fun P hp G hg => ?_⟩
    obtain ⟨F,hF,hfull⟩ := h.2 P hp
    exact le_trans (Finset.card_le_card fun x hx => (hfull x).mpr (hg x hx)) hF

theorem answer_iff : IsGreatest {m : ℕ | Attainable m} 55 ↔ ExactGeometricMaximum 55 :=
  geometric_iff 55

theorem from_statement (h : IsGreatest {m : ℕ | Attainable m} 55) :
    ExactGeometricMaximum 55 := answer_iff.mp h

#print axioms four_iff
#print axioms family_iff
#print axioms maximum_iff
#print axioms geometric_iff
#print axioms answer_iff
#print axioms from_statement
end CircleSets
