import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1

/- SPDX-License-Identifier: MIT -/
namespace OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1

/-- A point belongs to at most nineteen distinct four-point generalized circles. -/
def H1 : Prop :=
  let I := Fin 13
  let V := ℝ × ℝ × ℝ × ℝ
  let C := fun {n : Nat} (p : Fin n → Prop) =>
    (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card
  ∀ (p : I → ℝ × ℝ), Function.Injective p →
  let P := fun i => ((p i).1,(p i).2,(p i).1*(p i).1+(p i).2*(p i).2,(1:ℝ))
  let E := fun S : I → Prop => C S = 4 ∧ ∃ n : V, n ≠ (0,0,0,0) ∧
    ∀ u, n.1*(P u).1+n.2.1*(P u).2.1+n.2.2.1*(P u).2.2.1+n.2.2.2*(P u).2.2.2 = 0 ↔ S u
  ∀ (m : Nat) (s : I → Fin m → Prop),
  (∀ t, E (fun u => s u t)) →
  (∀ t v, (∀ u, s u t ↔ s u v) → t = v) →
  ∀ i, C (s i) ≤ 19

/-- Lift and extend the given family to the full family of four-point planes. -/
def H2 : Prop :=
  let I := Fin 13
  let V := ℝ × ℝ × ℝ × ℝ
  let D := fun (p q r : ℝ × ℝ × ℝ) =>
    p.1*(q.2.1*r.2.2-q.2.2*r.2.1)-q.1*(p.2.1*r.2.2-p.2.2*r.2.1)+r.1*(p.2.1*q.2.2-p.2.2*q.2.1)
  let X := fun p : V => (p.2.1,p.2.2.1,p.2.2.2)
  let Y := fun p : V => (p.1,p.2.2.1,p.2.2.2)
  let Z := fun p : V => (p.1,p.2.1,p.2.2.2)
  let W := fun p : V => (p.1,p.2.1,p.2.2.1)
  let N := fun (p q r : V) => (-D (X p) (X q) (X r),D (Y p) (Y q) (Y r),
    -D (Z p) (Z q) (Z r),D (W p) (W q) (W r))
  let C := fun {n : Nat} (p : Fin n → Prop) =>
    (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card
  ∀ (m : ℕ) (p : Fin 13 → ℝ × ℝ) (o : Fin m → ℝ × ℝ) (r2 : Fin m → ℝ),
      Function.Injective p →
      Function.Injective (fun j => (o j, r2 j)) →
      ∀ (_ : ∀ j, 0 < r2 j ∧
        (Finset.univ.filter (fun i : Fin 13 =>
          ((p i).1 - (o j).1)^2 + ((p i).2 - (o j).2)^2 = r2 j)).card = 4),
  let P := fun i => ((p i).1,(p i).2,(p i).1*(p i).1+(p i).2*(p i).2,(1:ℝ))
  let E := fun S : I → Prop => C S = 4 ∧ ∃ n : V, n ≠ (0,0,0,0) ∧
    ∀ u, n.1*(P u).1+n.2.1*(P u).2.1+n.2.2.1*(P u).2.2.1+n.2.2.2*(P u).2.2.2 = 0 ↔ S u
  (∀ a b c, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → N (P a) (P b) (P c) ≠ (0,0,0,0)) ∧
  ∃ (k : Nat) (s : I → Fin k → Prop), m ≤ k ∧
  (∀ t, E (fun u => s u t)) ∧
  (∀ t v, (∀ u, s u t ↔ s u v) → t = v) ∧
  (∀ S, E S → ∃ t, ∀ u, s u t ↔ S u)

/-- The ellipse construction supplies the lower bound. -/
def H3 : Prop := OMA.S_maximum_four_point_circles_in_the_plane.Attainable 55

/-- Projection separates the third point and records all exact triples. -/
def H4 : Prop :=
  let I := Fin 13
  let V := ℝ × ℝ × ℝ × ℝ
  let D := fun (p q r : ℝ × ℝ × ℝ) =>
    p.1*(q.2.1*r.2.2-q.2.2*r.2.1)-q.1*(p.2.1*r.2.2-p.2.2*r.2.1)+r.1*(p.2.1*q.2.2-p.2.2*q.2.1)
  let X := fun p : V => (p.2.1,p.2.2.1,p.2.2.2)
  let Y := fun p : V => (p.1,p.2.2.1,p.2.2.2)
  let Z := fun p : V => (p.1,p.2.1,p.2.2.2)
  let W := fun p : V => (p.1,p.2.1,p.2.2.1)
  let N := fun (p q r : V) => (-D (X p) (X q) (X r),D (Y p) (Y q) (Y r),
    -D (Z p) (Z q) (Z r),D (W p) (W q) (W r))
  let C := fun {n : Nat} (p : Fin n → Prop) =>
    (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card
  ∀ (P : I → V) (i j : I),
  (∀ a b c, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → N (P a) (P b) (P c) ≠ (0,0,0,0)) →
  i ≠ j →
  let E := fun S : I → Prop => C S = 4 ∧ ∃ n : V, n ≠ (0,0,0,0) ∧
    ∀ u, n.1*(P u).1+n.2.1*(P u).2.1+n.2.2.1*(P u).2.2.1+n.2.2.2*(P u).2.2.2 = 0 ↔ S u
  ∀ (m : Nat) (s : I → Fin m → Prop),
  (∀ t, E (fun u => s u t)) →
  (∀ t v, (∀ u, s u t ↔ s u v) → t = v) →
  (∀ S, E S → ∃ t, ∀ u, s u t ↔ S u) →
  (C (s i) = 18 ∨ C (s i) = 19) →
  (C (s j) = 18 ∨ C (s j) = 19) → (∀ a b c, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ n : V,
    let M := fun u => n.1*(P u).1+n.2.1*(P u).2.1+n.2.2.1*(P u).2.2.1+n.2.2.2*(P u).2.2.2 = 0
    M a ∧ M b ∧ ¬M c) ∧
  let J := Fin 12
  ∃ (p : J → ℝ × ℝ × ℝ) (e : J → I) (T : List (J × J × J)),
  (∀ a b, a ≠ b → ∀ r : ℝ, p a ≠ (r*(p b).1,r*(p b).2.1,r*(p b).2.2)) ∧
  Function.Injective e ∧ (∀ a, e a ≠ i) ∧
  let D' := fun (a b c : ℝ × ℝ × ℝ) =>
    (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
  let L := fun a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ d, D' (p a) (p b) (p d) = 0 ↔ d=a ∨ d=b ∨ d=c
  T.length = C (s i) ∧
  (∀ a b c, (a,b,c) ∈ T ↔ a<b ∧ b<c ∧ L a b c) ∧
  (T.flatMap fun (a,b,c) => [(a,b),(a,c),(b,c)]).Nodup ∧
  ∀ a b c, L a b c → E (fun u => u=i ∨ u=e a ∨ u=e b ∨ u=e c)

/- Four incidences per support give at least 224 incidences. With
only one point above degree 17, the total would be at most 223. -/
lemma sum_le {n : ℕ} (f g : Fin n → ℕ) (h : ∀ i, f i ≤ g i) :
    (∑ i, f i) ≤ ∑ i, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ g]
    exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

lemma two_high (d : Fin 13 → ℕ) (h : ∀ i, d i ≤ 19)
    (s : 224 ≤ ∑ i, d i) :
    ∃ i k, i ≠ k ∧ 18 ≤ d i ∧ 18 ≤ d k := by
  by_cases ex : ∃ i, 18 ≤ d i
  · obtain ⟨i, hi⟩ := ex
    by_cases ex' : ∃ k, i ≠ k ∧ 18 ≤ d k
    · obtain ⟨k,hik,hk⟩ := ex'
      exact ⟨i,k,hik,hi,hk⟩
    have e := sum_le d (fun k => 17 + if k=i then 2 else 0) (by
      intro k
      by_cases he : k = i
      · rw [if_pos he]
        exact h k
      · rw [if_neg he]
        have hn : ¬ 18 ≤ d k := fun hk => ex' ⟨k,Ne.symm he,hk⟩
        omega)
    rw [Finset.sum_add_distrib] at e
    simp at e
    omega
  · have e := sum_le d (fun _ => 17) (by
      intro k
      have hn : ¬ 18 ≤ d k := fun hk => ex ⟨k,hk⟩
      omega)
    simp at e
    omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1.H1 := by
  intro h1 h2 lower proj
  refine ⟨lower, ?_, proj⟩
  intro m h large Q deliver
  obtain ⟨p,o,r2,hp,ho,he⟩ := h
  obtain ⟨hl,k,s,hm,hs,hd,hf⟩ := h2 m p o r2 hp ho he
  classical
  let d := fun i => (Finset.univ.filter (s i)).card
  have hmax : ∀ i, d i ≤ 19 := h1 p hp k s hs hd
  have degree : (∑ i, d i) = 4 * k := by
    calc
      _ = ∑ i, ∑ j, if s i j then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.card_filter (s i) _
      _ = ∑ j, ∑ i, if s i j then 1 else 0 := Finset.sum_comm
      _ = ∑ _j : Fin k, 4 := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← Finset.card_filter]
        exact (hs j).1
      _ = 4 * k := by simp [Nat.mul_comm]
  obtain ⟨i,j,ne,hi,hj⟩ := two_high d hmax (by omega)
  have high (a) (ha : 18 ≤ d a) : d a = 18 ∨ d a = 19 := by
    have hu := hmax a
    omega
  let P := fun i => ((p i).1,(p i).2,(p i).1*(p i).1+(p i).2*(p i).2,(1:ℝ))
  exact deliver P i j hl ne k s hs hd hf (high i hi) (high j hj) (by omega)

end OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1
