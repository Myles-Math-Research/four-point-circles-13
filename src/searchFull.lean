/- SPDX-License-Identifier: MIT -/
import searchLift
import CirclesSaturation

namespace Circles.Space
open Lean.Grind
open Ellipse (coord Aniso)

/-- A row has exactly four labels, even before testing its determinant. -/
theorem row_four (r : Fin 715) : count (fun i => member i (row r)) = 4 := by
  have h := row_census.valid r
  generalize row r = q at *
  rcases q with ⟨i,j,k,l⟩
  simp only [distinct4, distinct3] at h
  have basic (t : Fin 13) : bit (member t (i,j,k,l)) =
      bit (t=i) + bit (t=j) + bit (t=k) + bit (t=l) := by
    by_cases hi : t = i
    · subst t
      rw [bit_yes (p:=member i (i,j,k,l)) (Or.inl rfl),bit_yes rfl,
        bit_no h.1.1,bit_no h.1.2.1,bit_no (Ne.symm h.2.1)]
    by_cases hj : t = j
    · subst t
      rw [bit_yes (p:=member j (i,j,k,l)) (Or.inr (Or.inl rfl)),bit_no hi,bit_yes rfl,
        bit_no h.1.2.2,bit_no (Ne.symm h.2.2.1)]
    by_cases hk : t = k
    · subst t
      rw [bit_yes (p:=member k (i,j,k,l)) (Or.inr (Or.inr (Or.inl rfl))),
        bit_no hi,bit_no hj,bit_yes rfl,bit_no (Ne.symm h.2.2.2)]
    by_cases hl : t = l
    · subst t
      rw [bit_yes (p:=member l (i,j,k,l)) (Or.inr (Or.inr (Or.inr rfl))),
        bit_no hi,bit_no hj,bit_no hk,bit_yes rfl]
    rw [bit_no (p:=member t (i,j,k,l)) (by simp only [member]; grind),
      bit_no hi,bit_no hj,bit_no hk,bit_no hl]
  unfold count
  rw [sum_eq basic, sum_add (fun t => bit (t=i)+bit (t=j)+bit (t=k)) (fun t => bit (t=l)),
    sum_add (fun t => bit (t=i)+bit (t=j)) (fun t => bit (t=k)),
    sum_add (fun t => bit (t=i)) (fun t => bit (t=j))]
  change count (fun t => t=i) + count (fun t => t=j) + count (fun t => t=k) +
    count (fun t => t=l) = 4
  rw [count_one,count_one,count_one,count_one]

variable {K : Type} [Field K]

noncomputable def planes (P : Fin 13 → Vec K) : Nat :=
  Events.score near (fun r => zeroRow P (row r))

noncomputable def valence (P : Fin 13 → Vec K) (a : Fin 13) : Nat :=
  count (fun r => member a (row r) ∧ Events.single near (fun s => zeroRow P (row s)) r)

variable [IsCharP K 0]

theorem row_support (an : Aniso K) (x : Fin 13 → Point K) (r : Fin 715) :
    @General.Support K (coord an) _ x (fun u => member u (row r)) ↔
      exactRow (fun u => paraboloid (x u)) (row r) := by
  constructor
  · rintro ⟨_,⟨⟨⟨a,b⟩,c⟩,d⟩,hf,h⟩
    change (a,b) ≠ ((0:K),0) ∨ c ≠ 0 at hf
    refine ⟨(-a,-b,c,d),by grind,?_⟩
    intro u
    have hu := h u
    change member u (row r) ↔
      ((x u).1*(x u).1+(x u).2*(x u).2)*c + 1*d = (x u).1*a + (x u).2*b at hu
    change dot4 _ _ = 0 ↔ member u (row r)
    simp only [dot4,paraboloid]
    grind
  · rintro ⟨⟨a,b,c,d⟩,hf,h⟩
    change ∀ u, dot4 (a,b,c,d) (paraboloid (x u)) = 0 ↔ member u (row r) at h
    refine ⟨row_four r, (((-a,-b),c),d),?_,?_⟩
    · have h0 := (h (row r).1).mpr (Or.inl rfl)
      simp only [dot4,paraboloid] at h0
      change (-a,-b) ≠ ((0:K),0) ∨ c ≠ 0
      grind
    intro u
    have hu := h u
    change member u (row r) ↔
      ((x u).1*(x u).1+(x u).2*(x u).2)*c + 1*d = (x u).1*(-a) + (x u).2*(-b)
    simp only [dot4,paraboloid] at hu
    grind

#print axioms row_four
#print axioms row_support

variable {m : Nat} {an : Aniso K} {x : Fin 13 → Point K} {s : Fin 13 → Fin m → Prop}

theorem full_weighted
    (family : @General.Family K (coord an) _ _ x s)
    (full : @General.Full K (coord an) _ _ x s)
    (w : (Fin 13 → Prop) → Prop) :
    count (fun j => w (fun i => s i j)) =
    count (fun r => w (fun i => member i (row r)) ∧
      Events.single near (fun t => zeroRow (fun i => paraboloid (x i)) (row t)) r) := by
  letI : Coord K := coord an
  let R := fun j r => w (fun i => s i j) ∧ (fun i => s i j) = (fun i => member i (row r))
  let P := fun i => paraboloid (x i)
  have lines : noLines P := paraboloid_noLines an family.distinct
  have left (j : Fin m) : bit (w (fun i => s i j)) = count (R j) := by
    by_cases h : w (fun i => s i j)
    · obtain ⟨q,hq,eq⟩ := support_four (family.support j).1
      obtain ⟨r,hr⟩ := row_census.complete q hq
      have he : (fun i => s i j) = (fun i => member i (row r)) :=
        funext fun i => propext ((eq i).trans (hr i).symm)
      rw [bit_yes h, ← count_one r]
      apply count_eq
      intro k
      constructor
      · intro hk
        subst k
        exact ⟨h,he⟩
      · rintro ⟨_,hk⟩
        exact row_census.unique k r fun u hu => Eq.mp (congrFun (hk.symm.trans he) u) hu
    · rw [bit_no h, count_empty _ (fun _ hj => h hj.1)]
  have right (r : Fin 715) : count (fun j => R j r) =
      bit (w (fun i => member i (row r)) ∧ exactRow P (row r)) := by
    let S := fun i => member i (row r)
    by_cases h : w S ∧ exactRow P (row r)
    · obtain ⟨j,hj⟩ := full S ((row_support an x r).mpr h.2)
      have he : (fun i => s i j) = S := funext fun i => propext (hj i)
      rw [bit_yes h, ← count_one j]
      apply count_eq
      intro k
      constructor
      · rintro ⟨_,hk⟩
        exact family.separate k j fun u => Iff.of_eq (congrFun (hk.trans he.symm) u)
      · intro hk
        subst k
        exact ⟨he.symm ▸ h.1,he⟩
    · rw [bit_no h]
      apply count_empty
      rintro j ⟨hj,he⟩
      exact h ⟨Eq.mp (congrArg w he) hj, (row_support an x r).mp
        (Eq.mp (congrArg (General.Support x) he) (family.support j))⟩
  have he := exact715 P lines
  have step := sum_eq left
  rw [sum_count_swap R, sum_eq right] at step
  change count _ = count (fun r => _ ∧ Events.single near (fun t => zeroRow P (row t)) r)
  rw [← he]
  exact step

theorem full_score
    (family : @General.Family K (coord an) _ _ x s)
    (full : @General.Full K (coord an) _ _ x s) :
    m = planes (fun i => paraboloid (x i)) ∧
      ∀ i, General.val s i = valence (fun j => paraboloid (x j)) i := by
  refine ⟨?_,fun i => full_weighted family full (fun u => u i)⟩
  have h := full_weighted family full fun _ => True
  rw [count_all _ (fun _ => trivial)] at h
  exact h.trans (count_eq fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩)

def High (P : Fin 13 → Vec K) (i : Fin 13) :=
  valence P i = 18 ∨ valence P i = 19

theorem score_pair (sign : @Orchard.Sign K (coord an)) (cover : Orchard.Covers20)
    {c : Fin m → Circle K} (h : @Valid K (coord an) _ _ x c) (hm : 56 ≤ m) :
    let P := fun i => paraboloid (x i)
    noLines P ∧ m ≤ planes P ∧ planes P ≤ 61 ∧
    ∃ i j, i ≠ j ∧ High P i ∧ High P j := by
  obtain ⟨n,t,i,j,hn,h61,fam,full,_,hne,hi,hj⟩ :=
    @General.full_pair_of_56 K (coord an) m x sign cover c h hm
  obtain ⟨he,hd⟩ := full_score fam full
  rw [hd i] at hi
  rw [hd j] at hj
  rw [he] at hn h61
  exact ⟨paraboloid_noLines an h.1,hn,h61,i,j,hne,hi,hj⟩

/-- A 53-plane bound for a high pair suffices for the original 55-circle bound. -/
theorem upper_of_high (sign : @Orchard.Sign K (coord an)) (cover : Orchard.Covers20)
    (pair : ∀ (P : Fin 13 → Vec K) (i j : Fin 13), noLines P → i ≠ j →
      High P i → High P j → planes P ≤ 53) : @Upper K (coord an) 55 := by
  intro m x c h
  by_cases hm : 56 ≤ m
  · obtain ⟨hl,he,_,i,j,ne,hi,hj⟩ := score_pair sign cover h hm
    have := pair _ i j hl ne hi hj
    omega
  · omega

#print axioms full_weighted
#print axioms full_score
#print axioms score_pair
#print axioms upper_of_high
end Circles.Space

