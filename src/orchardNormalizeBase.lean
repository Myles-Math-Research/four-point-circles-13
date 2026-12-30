/- SPDX-License-Identifier: MIT -/
import orchardClassified
namespace Orchard
open Classify.Twelve hiding Triple V

def StarA : List Triple := [(0,2,3),(0,4,5),(0,6,7),(0,8,9),(0,10,11)]
def StarB1 : List Triple := [(1,3,4),(1,5,6),(1,7,8),(1,9,10),(1,2,11)]
def StarB2 : List Triple := [(1,3,4),(1,2,5),(1,7,8),(1,9,10),(1,6,11)]

variable {xs : List Triple} {a b c d : V}

theorem appe_flip (h : Appears xs a b c) : Appears xs b a c := by
  unfold Appears at *
  grind

theorem appe_swap (h : Appears xs a b c) : Appears xs a c b := by
  unfold Appears at *
  grind

theorem weight_at (L : List V) (G : List Edge) (odd : ∀ v, degree v G % 2 = 1)
    (x : V) (hx : x ∈ L) : degree x G + L.length ≤ weight L G + 1 := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    change degree x G + (L.length + 1) ≤ degree y G + weight L G + 1
    rcases List.mem_cons.mp hx with h|h
    · subst y
      have := weight_lb L G odd
      omega
    · have := ih h
      have := odd y
      omega

theorem degree_one (hp : Packing xs) (hn : xs.length = 20) (x : V) :
    degree x (leave xs) = 1 := by
  have hl := (leave_claim xs hp).1
  have hd := leave_odd hp
  have hv := weight_at vs (leave xs) hd x (List.mem_finRange x)
  have hsub : leave xs ⊆ pairs := fun _ he => (List.mem_filter.mp he).1
  have h : vs.length = 12 := by decide +kernel
  rw [weight_eq hsub,h] at hv
  have := hd x
  omega

def edge (a b : V) : Edge := if a < b then (a,b) else (b,a)

theorem appe_info (hp : Packing xs) (h : Appears xs a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ t ∈ xs, edge a b ∈ sides t ∧
      t.1.val + t.2.1.val + t.2.2.val = a.val+b.val+c.val := by
  rcases h with h|h|h|h|h|h
  all_goals
    obtain ⟨l,r⟩ := (mem_blocks _ _ _).mp (hp.1 h)
    have right := Fin.lt_trans l r
    have n1 := Fin.ne_of_lt l
    have n2 := Fin.ne_of_lt r
    have n3 := Fin.ne_of_lt right
    refine ⟨by grind, by grind, by grind, _, h, ?_, by simp only <;> omega⟩
    simp only [edge, sides, List.mem_cons, List.not_mem_nil, or_false]
    split <;> simp_all only [Prod.mk.injEq] <;> grind

theorem unique_incident {i j : Triple} {e : Edge} (hp : Packing xs)
    (hi : i ∈ xs) (hj : j ∈ xs) (ei : e ∈ sides i) (ej : e ∈ sides j) : i = j := by
  have nodup := hp.2
  clear hp
  induction xs with
  | nil => simp at hi
  | cons u tail ih =>
    change (sides u ++ used tail).Nodup at nodup
    obtain ⟨_,hn,hs⟩ := List.nodup_append.mp nodup
    rcases List.mem_cons.mp hi with rfl | h1 <;>
      rcases List.mem_cons.mp hj with rfl | h2
    · rfl
    · exact (hs _ ei _ (List.mem_flatMap.mpr ⟨_,h2,ej⟩) rfl).elim
    · exact (hs _ ej _ (List.mem_flatMap.mpr ⟨_,h1,ei⟩) rfl).elim
    · exact ih h1 h2 hn

theorem appe_unique (hp : Packing xs) (h : Appears xs a b c)
    (k : Appears xs a b d) : c = d := by
  obtain ⟨_,_,_,i,hi,ei,si⟩ := appe_info hp h
  obtain ⟨_,_,_,j,hj,ej,sj⟩ := appe_info hp k
  have e := unique_incident hp hi hj ei ej
  subst j
  apply Fin.ext
  exact Nat.add_left_cancel (si.symm.trans sj)

theorem appe_used (hp : Packing xs) (h : Appears xs a b c) : edge a b ∈ used xs := by
  obtain ⟨_,_,_,i,hi,ei,_⟩ := appe_info hp h
  exact List.mem_flatMap.mpr ⟨_,hi,ei⟩

theorem used_appe (h : edge a b ∈ used xs) : ∃ c, Appears xs a b c := by
  obtain ⟨⟨i,j,k⟩,ht,he⟩ := List.mem_flatMap.mp h
  unfold edge at he
  split at he <;> simp [sides] at he <;> rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    first
    | exact ⟨_,Or.inl ht⟩
    | exact ⟨_,Or.inr (Or.inl ht)⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inl ht))⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inl ht)))⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht))))⟩


theorem edge_flip (u v : V) : edge u v = edge v u := by
  unfold edge
  split <;> split <;> grind

theorem edge_lt (u v : V) (h : u ≠ v) : edge u v ∈ pairs := by
  unfold edge
  split <;> rw [mem_pairs] <;> grind

theorem missing (hp : Packing xs) (hn : xs.length = 20) :
    ∃ a b, a ≠ b ∧ edge a b ∈ leave xs := by
  have len := (leave_claim xs hp).1
  have he : leave xs ≠ [] := by
    intro e
    rw [e,List.length_nil] at len
    omega
  obtain ⟨⟨x,y⟩,hm⟩ := List.exists_mem_of_ne_nil _ he
  have h := (mem_pairs x y).mp (List.mem_filter.mp hm).1
  exact ⟨x,y,Fin.ne_of_lt h,by simpa [edge,h]⟩

theorem mate (hp : Packing xs) (hn : xs.length = 20)
    (hm : edge a b ∈ leave xs) (hx : c ≠ a) (hy : c ≠ b) :
    ∃ u, Appears xs a c u := by
  apply used_appe
  apply Classical.byContradiction
  intro hu
  have hh : edge a c ∈ leave xs := List.mem_filter.mpr ⟨edge_lt _ _ hx.symm, by simp [hu]⟩
  have sub {v : V} (h : edge a v ∈ leave xs) :
      edge a v ∈ (leave xs).filter (touches a) := by
    apply List.mem_filter.mpr
    refine ⟨h,?_⟩
    unfold edge
    split <;> simp [touches]
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp (degree_one hp hn a)
  have p := sub hm
  have q := sub hh
  rw [he,List.mem_singleton] at p q
  have r := p.trans q.symm
  unfold edge at r
  split at r <;> split at r <;> grind

theorem no_appe (hp : Packing xs)
    (hm : edge a b ∈ leave xs) : ¬ Appears xs a b c := by
  intro h
  have z := (List.mem_filter.mp hm).2
  have ha := appe_used hp h
  simp [ha] at z

structure Matching (xs : List Triple) (a b : V) (A : V → V) : Prop where
  step : ∀ x, x ≠ a → x ≠ b →
    A x ≠ a ∧ A x ≠ b ∧ A x ≠ x ∧ A (A x) = x ∧ Appears xs a x (A x)

theorem build_matching (hp : Packing xs) (hn : xs.length = 20)
    (hm : edge a b ∈ leave xs) : ∃ A, Matching xs a b A := by
  have f (x : V) : ∃ u, x ≠ a → x ≠ b → Appears xs a x u := by
    by_cases hx : x=a
    · exact ⟨x,fun h => (h hx).elim⟩
    by_cases hy : x=b
    · exact ⟨x,fun _ h => (h hy).elim⟩
    obtain ⟨u,hu⟩ := mate hp hn hm hx hy
    exact ⟨u,fun _ _ => hu⟩
  let A := fun x => Classical.choose (f x)
  have H : ∀ x, x ≠ a → x ≠ b → Appears xs a x (A x) :=
    fun x => Classical.choose_spec (f x)
  refine ⟨A,?_⟩
  constructor
  intro x hx hy
  have t := H x hx hy
  obtain ⟨_,ha,hnx,_⟩ := appe_info hp t
  have hb : A x ≠ b := by
    intro e
    rw [e] at t
    exact no_appe hp hm (appe_swap t)
  exact ⟨ha.symm,hb,hnx.symm,appe_unique hp (H _ ha.symm hb) (appe_swap t), t⟩

structure Rules (xs : List Triple) (a b : V) (A B : V → V) : Prop where
  ab : a ≠ b
  left : Matching xs a b A
  right : Matching xs b a B
  sep : ∀ x, x ≠ a → x ≠ b → A x ≠ B x

theorem get_rules (hp : Packing xs) (hn : xs.length = 20) :
    ∃ a b A B, Rules xs a b A B := by
  obtain ⟨u,v,hu,hm⟩ := missing hp hn
  obtain ⟨A,hA⟩ := build_matching hp hn hm
  rw [edge_flip] at hm
  obtain ⟨B,hB⟩ := build_matching hp hn hm
  refine ⟨u,v,A,B,hu,hA,hB,?_⟩
  intro x hx hy he
  have s := (hA.step x hx hy).2.2.2.2
  have t := (hB.step x hy hx).2.2.2.2
  rw [he] at s
  exact hu (appe_unique hp (appe_swap (appe_flip s)) (appe_swap (appe_flip t)))

#print axioms get_rules
end Orchard


