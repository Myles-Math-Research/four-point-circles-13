/- SPDX-License-Identifier: MIT -/
import compatShape
namespace Circles.Space.Retained.Signature
open Classify.Twelve

variable {n : Nat} {L R : List JRow} {f : Nat → Nat}

theorem good {q : JRow} (hl : L.map coords = rows n) (hq : q ∈ L) :
    (coords q).Pairwise (· < ·) ∧ ∀ i ∈ coords q, i < n := by
  have hm := List.mem_map_of_mem (f:=coords) hq
  rw [hl] at hm
  simp only [rows,List.mem_flatMap,List.mem_range,List.mem_filter,decide_eq_true_eq,
    List.mem_map] at hm
  obtain ⟨a,ha,b,⟨hb,hab⟩,c,⟨hc,hbc⟩,d,⟨hd,hcd⟩,he⟩ := hm
  rw [← he]
  simp
  omega

def Valid (n : Nat) (f : Nat → Nat) := ∀ i, i < n → f i < n
def Inject (n : Nat) (f : Nat → Nat) := ∀ i, i < n → ∀ j, j < n → f i = f j → i=j

theorem mem_norm (hl : L.map coords = rows n) (hi : Inject n f)
    {q : JRow} (hq : q ∈ L) {i : Nat} (h : i < n) :
    f i ∈ norm ((coords q).map f) ↔ i ∈ coords q := by
  rw [(norm_perm _).mem_iff]
  refine ⟨fun hmem => ?_,fun hm => List.mem_map_of_mem hm⟩
  obtain ⟨j,hj,hji⟩ := List.mem_map.mp hmem
  exact hi _ (good hl hq |>.2 _ hj) i h hji ▸ hj

theorem moved_nodup (hl : L.map coords = rows n) (hi : Inject n f) :
    (L.map (moved f)).Nodup := by
  have hd : (L.map coords).Nodup := hl.symm ▸ cover_nodup n
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp hd)
  intro a b ha hb hab he
  have h : norm ((coords a).map f) = norm ((coords b).map f) := congrArg Prod.fst he
  obtain ⟨hoa,hba⟩ := good hl ha
  obtain ⟨hob,hbb⟩ := good hl hb
  apply hab
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ u v => by omega) hoa hob
  apply (List.perm_ext_iff_of_nodup (hoa.imp (fun h => Nat.ne_of_lt h))
    (hob.imp (fun h => Nat.ne_of_lt h))).mpr
  intro i
  by_cases hit : i < n
  · rw [← mem_norm hl hi ha hit,← mem_norm hl hi hb hit,h]
  · exact ⟨fun he => (hit (hba i he)).elim,fun he => (hit (hbb i he)).elim⟩

theorem perm_of_sub {α : Type} {A B : List α} (ha : A.Nodup) (hb : B.Nodup)
    (h : A ⊆ B) (hlen : A.length = B.length) : A.Perm B := by
  apply (List.perm_ext_iff_of_nodup ha hb).mpr
  intro x
  refine ⟨fun hx => h hx,fun hx => ?_⟩
  by_cases hx' : x ∈ A
  · exact hx'
  · have z := (List.nodup_cons.mpr ⟨hx',ha⟩).length_le_of_subset
      (show x::A ⊆ B from fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx) (fun h' => h h'))
    simp only [List.length_cons] at z
    omega

theorem perm (hl : L.map coords = rows n) (hr : R.map coords = rows n)
    (hi : Inject n f) (hv : Valid n f)
    (hj : ∀ q ∈ L, ∀ p ∈ R, ((coords q).map f).Perm (coords p) → value q = value p) :
    (L.map (moved f)).Perm (R.map paired) := by
  apply perm_of_sub (moved_nodup hl hi)
  · have hd : (R.map coords).Nodup := hr.symm ▸ cover_nodup n
    exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun h e => h (congrArg Prod.fst e)) (List.pairwise_map.mp hd))
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ho,hb⟩ := good hl hq
    have hd : ((coords q).map f).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun ha hb' h e =>
        (Nat.ne_of_lt h) (hi _ (hb _ ha) _ (hb _ hb') e)) ho
    have hm := norm_gives (n:=n) (by simp [coord_length]) hd (by
      intro j hj'
      obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hj'
      exact hv i (hb i hi'))
    rw [← hr] at hm
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
    have hs : ((coords q).map f).Perm (coords p) := by rw [he]; exact (norm_perm _).symm
    exact List.mem_map.mpr ⟨p,hp,Prod.ext he (hj q hq p hp hs).symm⟩
  · simpa using congrArg List.length (hl.trans hr.symm)

def localKey (L : List JRow) (i : Nat) := (L.map (fun q => if i ∈ coords q then value q ^ 2 else 0)).sum
def total (L : List JRow) := (L.map (fun q => value q ^ 2)).sum

theorem local_eq (hl : L.map coords = rows n) (hi : Inject n f)
    (hp : (L.map (moved f)).Perm (R.map paired)) {i : Nat} (h : i < n) :
    localKey L i = localKey R (f i) := by
  have hc := (hp.map (fun z => if f i ∈ z.1 then z.2 ^ 2 else 0)).sum_nat
  rw [List.map_map,List.map_map] at hc
  refine Eq.trans ?_ hc
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp_apply,moved,mem_norm hl hi hq h]

theorem total_eq (hp : (L.map (moved f)).Perm (R.map paired)) :
    total L = total R := by
  have hc := (hp.map (fun z => z.2 ^ 2)).sum_nat
  rw [List.map_map,List.map_map] at hc
  exact hc

#print axioms local_eq
#print axioms total_eq
end Circles.Space.Retained.Signature
