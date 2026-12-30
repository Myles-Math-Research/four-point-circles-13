/- SPDX-License-Identifier: MIT -/
import searchRows
import exact

namespace Circles.Space
open Lean.Grind
open Ellipse (coord Aniso)
variable {K : Type} [Field K]

def paraboloid (p : Point K) : Vec K :=
  (p.1,p.2,p.1*p.1+p.2*p.2,1)
def eqn (c : Circle K) : Vec K :=
  (-(c.center.1+c.center.1),-(c.center.2+c.center.2),1,
    c.center.1*c.center.1+c.center.2*c.center.2-c.rsq)

theorem eqn_nonzero (c : Circle K) : eqn c ≠ (0,0,0,0) := by
  simp only [eqn]
  grind

theorem on_eqn [IsCharP K 0] (an : Aniso K) (p : Point K) (c : Circle K) :
    @On K (coord an) p c ↔ dot4 (eqn c) (paraboloid p) = 0 := by
  change (p.1-c.center.1)*(p.1-c.center.1) + (p.2-c.center.2)*(p.2-c.center.2) = c.rsq ↔ _
  simp only [eqn,paraboloid,dot4]
  grind

theorem from_eqn (an : Aniso K) {c d : Circle K} (he : eqn c = eqn d) : c = d := by
  have h2 : (1:K)+1 ≠ 0 := by
    intro he
    have h := an 1 1 (by grind)
    grind
  have cancel (x y : K) (h : -(x+x) = -(y+y)) : x = y := by
    have : (1+1)*(x-y) = 0 := by grind
    grind
  simp only [eqn,Prod.mk.injEq] at he
  have ce := Prod.ext (cancel _ _ he.1) (cancel _ _ he.2.1)
  have re : c.rsq = d.rsq := by grind
  cases c; cases d; grind

private theorem ratio_unique (an : Aniso K) (x y u v : K)
    (hne₁ : x ≠ 0 ∨ y ≠ 0) (hne₂ : u ≠ 0 ∨ v ≠ 0)
    (hx : x*(u*u+v*v) = u*(x*x+y*y)) (hy : y*(u*u+v*v) = v*(x*x+y*y)) :
    x=u ∧ y=v := by
  let R := x*x+y*y
  let S := u*u+v*v
  have hr : R ≠ 0 := by intro h; have := an _ _ h; grind
  have hs : S ≠ 0 := by intro h; have := an _ _ h; grind
  have h : R*S*S = S*R*R := by
    calc
      _ = (x*S)*(x*S) + (y*S)*(y*S) := by unfold R; grind
      _ = (u*R)*(u*R) + (v*R)*(v*R) := by change x*S = u*R at hx; change y*S = v*R at hy; rw [hx,hy]
      _ = _ := by unfold S; grind
  have he : R = S := by grind
  change x*S = u*R at hx
  change y*S = v*R at hy
  grind

theorem paraboloid_noThree (an : Aniso K) {p q r : Point K}
    (hp : p ≠ q) (hq : q ≠ r) (hr : p ≠ r) :
    NoThree (paraboloid p) (paraboloid q) (paraboloid r) := by
  intro h
  simp only [normal,dropA,dropB,dropX,dropY,paraboloid,d3,d2,Prod.mk.injEq] at h
  have hx : p.1-q.1 ≠ 0 ∨ p.2-q.2 ≠ 0 := by grind
  have hy : r.1-q.1 ≠ 0 ∨ r.2-q.2 ≠ 0 := by grind
  obtain ⟨h1,h2⟩ := ratio_unique an _ _ _ _ hx hy (by grind) (by grind)
  grind

theorem paraboloid_noLines (an : Aniso K) {n : Nat} {x : Fin n → Point K}
    (hx : Distinct x) : noLines (fun i => paraboloid (x i)) := by
  intro i j k h
  exact paraboloid_noThree an (fun e => h.1 (hx _ _ e)) (fun e => h.2.2 (hx _ _ e))
    (fun e => h.2.1 (hx _ _ e))

#print axioms paraboloid_noLines

theorem coincidence {x y z n m : Vec K} (h : NoThree x y z)
    (hn : n.2.2.1 = 1) (hm : m.2.2.1 = 1)
    (hx : dot4 n x = 0) (hy : dot4 n y = 0) (hz : dot4 n z = 0)
    (gx : dot4 m x = 0) (gy : dot4 m y = 0) (gz : dot4 m z = 0) : n = m := by
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp h
  have eq (k : Vec K) (u : dot4 k x = 0) (v : dot4 k y = 0) (t : dot4 k z = 0) :
      smul4 (d4 x y z w) k = smul4 (dot4 k w) (normal x y z) := by
    rw [cofactor_identity,u,v,t]
    simp only [smul4,sub4,Prod.mk.injEq]
    grind
  have f := eq n hx hy hz
  have g := eq m gx gy gz
  simp only [smul4,Prod.mk.injEq] at f g
  have he : dot4 n w = dot4 m w := by
    have e : (dot4 n w - dot4 m w) * (normal x y z).2.2.1 = 0 := by grind
    grind
  grind

variable {N : Nat}
private theorem extract {p : Fin N → Prop} {r : Nat} (hp : count p = r+1) :
    ∃ i, p i ∧ count (fun u => u ≠ i ∧ p u) = r := by
  by_cases h : ∃ i, p i
  · obtain ⟨i,hi⟩ := h
    have hi' := count_erase p i hi
    exact ⟨i,hi,by omega⟩
  · have := count_empty p fun i hi => h ⟨i,hi⟩
    omega

theorem support_four {p : Fin N → Prop} (hp : count p = 4) :
    ∃ q : Block (Fin N), distinct4 q ∧ ∀ u, p u ↔ member u q := by
  obtain ⟨i,hi,ti⟩ := extract hp
  obtain ⟨j,hj,tj⟩ := extract ti
  obtain ⟨k,hk,tk⟩ := extract tj
  obtain ⟨l,hl,tl⟩ := extract tk
  refine ⟨(i,j,k,l),by simp only [distinct4,distinct3]; grind, ?_⟩
  intro u
  simp only [member]
  constructor
  · intro hu
    by_cases h : u ≠ l ∧ u ≠ k ∧ u ≠ j ∧ u ≠ i ∧ p u
    · have := count_erase (fun v => v ≠ l ∧ v ≠ k ∧ v ≠ j ∧ v ≠ i ∧ p v) u h
      omega
    · grind
  · grind

variable [IsCharP K 0]
def names (an : Aniso K) (x : Fin 13 → Point K) (c : Circle K) (r : Fin 715) : Prop :=
  ∀ u, @On K (coord an) (x u) c ↔ member u (row r)

theorem names_exists (an : Aniso K) {x : Fin 13 → Point K} {c : Circle K}
    (h : count (fun u => @On K (coord an) (x u) c) = 4) : ∃ r, names an x c r := by
  obtain ⟨q,hq,qs⟩ := support_four h
  obtain ⟨r,rs⟩ := row_census.complete q hq
  exact ⟨r,fun u => (qs u).trans (rs u).symm⟩

theorem names_exact {an : Aniso K} {x : Fin 13 → Point K} {c : Circle K} {r : Fin 715}
    (h : names an x c r) : exactRow (fun i => paraboloid (x i)) (row r) :=
  ⟨eqn c, eqn_nonzero c,fun u => ((on_eqn an _ _).symm.trans (h u))⟩

theorem names_inj {an : Aniso K} {x : Fin 13 → Point K} {c d : Circle K}
    (hx : Distinct x) {r : Fin 715} (h : names an x c r) (g : names an x d r) :
    c = d := by
  have nt := paraboloid_noLines an hx _ _ _ (row_census.valid r).1
  have v {e : Circle K} (k : names an x e r) (u : Fin 13) (h : member u (row r)) :=
    (on_eqn an _ _).mp ((k u).mpr h)
  apply from_eqn an
  exact coincidence nt rfl rfl (v h _ (Or.inl rfl)) (v h _ (Or.inr (Or.inl rfl)))
    (v h _ (Or.inr (Or.inr (Or.inl rfl)))) (v g _ (Or.inl rfl))
    (v g _ (Or.inr (Or.inl rfl))) (v g _ (Or.inr (Or.inr (Or.inl rfl))))

/-- An arbitrary family of m distinct proper four-point circles injects into
    the 715-row exact-plane score. Vertical planes may enlarge this score. -/
theorem valid_score (an : Aniso K) {m : Nat} {x : Fin 13 → Point K} {c : Fin m → Circle K}
    (h : @Valid K (coord an) 13 m x c) :
    m ≤ Events.score near (fun r => zeroRow (fun i => paraboloid (x i)) (row r)) := by
  let rel := fun j r => names an x (c j) r
  have low (j : Fin m) : 1 ≤ count (rel j) := by
    obtain ⟨r,hr⟩ := names_exists an (h.2.2 j).2
    rw [← count_one r]
    exact count_mono (fun i hi => hi.symm ▸ hr)
  have hi (r : Fin 715) : count (fun j => rel j r) ≤
      bit (exactRow (fun i => paraboloid (x i)) (row r)) := by
    by_cases he : ∃ j, rel j r
    · obtain ⟨j,hj⟩ := he
      rw [bit_yes (names_exact hj)]
      exact count_at_most_one fun u v hu hv => h.2.1 u v (names_inj h.1 hu hv)
    · rw [count_empty (fun j => rel j r) (fun j hj => he ⟨j,hj⟩)]
      exact Nat.zero_le _
  have v := sum_mono low
  rw [sum_const,Nat.one_mul,sum_count_swap rel] at v
  rw [← count715 _ (paraboloid_noLines an h.1)]
  exact Nat.le_trans v (sum_mono hi)

#print axioms coincidence
#print axioms support_four
#print axioms valid_score
end Circles.Space

