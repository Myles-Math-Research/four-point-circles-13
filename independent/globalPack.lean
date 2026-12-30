/- SPDX-License-Identifier: MIT
A sound checker for packing certificates on sets of 12-bit masks.
No classification or external program is assumed in the soundness theorem. -/
import Lean

namespace Circles.GlobalPack

abbrev Family := List Nat

def overlap (x y : Nat) : Nat :=
  (List.range 12).countP fun i => x.testBit i && y.testBit i

def conflict (x y : Nat) : Bool :=
  (x == y) || decide (3 ≤ overlap x y)

def feasible (p : Family) : Prop :=
  p.Pairwise fun x y => conflict x y = false

def Bounded (c : Family) (k : Nat) : Prop :=
  ∀ p : Family, p ⊆ c → feasible p → p.length ≤ k

def clique (s : Family) : Bool :=
  s.all fun x => s.all (conflict x)

def covered (p : Family) (cs : List Family) : Bool :=
  p.all fun x => cs.any (fun s => s.contains x)

inductive Cert where
  | cover (cs : List Family)
  | branch (x : Nat) (skip take : Cert)

def check : Cert → Family → Nat → Bool
  | .cover cs, c, k => decide (cs.length ≤ k) && cs.all clique && covered c cs
  | .branch x l r, c, k =>
      decide (0 < k) && check l (c.filter (· != x)) k &&
      check r (c.filter fun y => !conflict x y) (k-1)

theorem conflict_symm (x y : Nat) : conflict x y = conflict y x := by
  have h : overlap x y = overlap y x := by
    unfold overlap
    congr 1
    funext i
    exact Bool.and_comm _ _
  unfold conflict
  rw [h, BEq.comm (a:=x) (b:=y)]

theorem near {p : Family} (hp : feasible p) {x y : Nat}
    (hx : x ∈ p) (hy : y ∈ p) (h : y ≠ x) : conflict x y = false := by
  unfold feasible at hp
  induction p with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨hz,ht⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hx with e|hx₁
    · subst z
      exact hz _ ((List.mem_cons.mp hy).resolve_left h)
    · rcases List.mem_cons.mp hy with e|hy
      · subst z; rw [conflict_symm]; exact hz _ hx₁
      · exact ih ht hx₁ hy

theorem part_length (p : Family) (f : Nat → Bool) :
    (p.filter f).length + (p.filter (fun i => ! f i)).length = p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

theorem at_most_one {p s : Family} (hp : feasible p) (hs : clique s = true) :
    (p.filter (fun i => s.contains i)).length ≤ 1 := by
  have h := List.Pairwise.filter (fun i => s.contains i) hp
  have hi : ∀ x ∈ p.filter (fun i => s.contains i), x ∈ s :=
    fun _ e => List.contains_iff_mem.mp (List.mem_filter.mp e).2
  generalize p.filter (fun i => s.contains i) = q at h hi ⊢
  match q with
  | [] | [_] => simp
  | a::b::l =>
    have t := (List.pairwise_cons.mp h).1 b (by simp)
    have r := List.all_eq_true.mp (List.all_eq_true.mp hs a (hi a (by simp))) b (hi b (by simp))
    rw [t] at r
    contradiction

theorem cover_sound {p : Family} {cs : List Family} (hp : feasible p)
    (hc : cs.all clique = true) (hs : ∀ x ∈ p, ∃ s ∈ cs, x ∈ s) :
    p.length ≤ cs.length := by
  induction cs generalizing p with
  | nil =>
    cases p with
    | nil => simp
    | cons x xs =>
      obtain ⟨s,h,_⟩ := hs x (by simp)
      simp at h
  | cons s ss ih =>
    obtain ⟨hsq,hss⟩ := Bool.and_eq_true_iff.mp hc
    have h := at_most_one hp hsq
    have e := part_length p (fun i => s.contains i)
    have hx : ∀ x ∈ p.filter (fun i => !s.contains i), ∃ t ∈ ss, x ∈ t := by
      intro x h
      obtain ⟨hx,hn⟩ := List.mem_filter.mp h
      obtain ⟨t,ht,he⟩ := hs x hx
      rcases List.mem_cons.mp ht with h|h
      · subst t
        rw [List.contains_iff_mem.mpr he] at hn
        contradiction
      · exact ⟨t,h,he⟩
    have he := ih (List.Pairwise.filter _ hp) hss hx
    rw [List.length_cons]
    omega

theorem sound {z : Cert} {c : Family} {k : Nat} (h : check z c k = true) : Bounded c k := by
  induction z generalizing c k with
  | cover cs =>
    simp only [check, Bool.and_eq_true,decide_eq_true_eq,covered,List.all_eq_true,
      List.any_eq_true,List.contains_iff_mem] at h
    intro p sub hp
    exact Nat.le_trans (cover_sound hp (List.all_eq_true.mpr h.1.2)
      (fun x hx => h.2 x (sub hx))) h.1.1
  | branch x l r ihl ihr =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    intro p sub hp
    by_cases hx : x ∈ p
    · have ht : clique [x] = true := by simp [clique,conflict]
      have h1 := at_most_one hp ht
      have he := part_length p (fun i => [x].contains i)
      have hsub : p.filter (fun i => ![x].contains i) ⊆ c.filter (fun y => !conflict x y) := by
        intro y hy
        obtain ⟨hy,hn⟩ := List.mem_filter.mp hy
        have hne : y ≠ x := by intro e; subst y; simp at hn
        exact List.mem_filter.mpr ⟨sub hy, by rw [near hp hx hy hne]; rfl⟩
      have hh := ihr h.2 _ hsub (List.Pairwise.filter _ hp)
      omega
    · apply ihl h.1.2 p _ hp
      intro y hy
      exact List.mem_filter.mpr ⟨sub hy, by
        have hne : y ≠ x := fun e => hx (e ▸ hy)
        simp [hne]⟩

#print axioms sound
end Circles.GlobalPack

