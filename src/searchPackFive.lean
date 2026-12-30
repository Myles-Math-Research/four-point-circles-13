/- SPDX-License-Identifier: MIT
   Low-degree coprimality test by elimination of constant coefficients. -/
import searchPackRows
import searchFastRemain

namespace Circles.Space.Buckets.Pack
open Lean.Grind Classify.Twelve Retained TwoCenters
attribute [local instance] Lean.Grind.Ring.intCast

def drop (p q : P5.Z) : P5.Z :=
  (q.1*p.2.1-p.1*q.2.1,q.1*p.2.2.1-p.1*q.2.2.1,
   q.1*p.2.2.2.1-p.1*q.2.2.2.1,q.1*p.2.2.2.2-p.1*q.2.2.2.2,0)

def test (p q : P5.Z) : Nat → Bool
  | 0 => false
  | n+1 =>
    if p.1 == 0 && q.1 == 0 then false
    else if p.1 != 0 && p.2 == (0,0,0,0) then true
    else if q.1 != 0 && q.2 == (0,0,0,0) then true
    else if p == P5.zero || q == P5.zero then false
    else if p.1 == 0 || (q.1 != 0 && decide ((P5.leading q).1 ≤ (P5.leading p).1)) then
      test (drop p q) q n
    else test p (drop q p) n

def cop5 (p q : FreeFree.Z) : Bool :=
  p.length ≤ 5 && q.length ≤ 5 && test (Reduced.take5 p) (Reduced.take5 q) 9

def apart5 (u v : Row) : Bool := touch u.1 v.1 || cop5 u.2.2 v.2.2

def budget5 (l : List Row) : Nat := (greedy apart5 (active l)).length

variable {K : Type} [Field K] [IsCharP K 0] {t : K} {p q : P5.Z}

theorem drop_zero (hn : t ≠ 0) (hp : P5.eval t p = 0) (hq : P5.eval t q = 0) :
    P5.eval t (drop p q) = 0 := by
  have h : t*P5.eval t (drop p q) =
      (q.1:K)*P5.eval t p - (p.1:K)*P5.eval t q := by
    simp only [P5.eval,drop]
    grind
  grind

theorem impossible (hp : P5.eval t p = 0) (hz : (p.1 != 0 && p.2 == (0,0,0,0)) = true) : False := by
  obtain ⟨a,b,c,d,e⟩ := p
  simp at hz
  obtain ⟨ha,rfl,rfl,rfl,rfl⟩ := hz
  have hx : (a:K) ≠ 0 := by simpa [IsCharP.intCast_eq_zero_iff 0] using ha
  simp only [P5.eval] at hp
  grind

theorem test_sound (hp : P5.eval t p = 0) (hq : P5.eval t q = 0) (n : Nat) : test p q n = false := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [test]
    split
    · rfl
    rename_i h
    have hn : t ≠ 0 := by
      intro ht
      subst t
      have hx : (p.1 : K) = 0 := by simp only [P5.eval] at hp; grind
      have hy : (q.1 : K) = 0 := by simp only [P5.eval] at hq; grind
      simp [IsCharP.intCast_eq_zero_iff 0] at hx hy
      simp [hx,hy] at h
    split
    · rename_i he; exact (impossible hp he).elim
    split
    · rename_i he; exact (impossible hq he).elim
    split
    · rfl
    split
    · exact ih (drop_zero hn hp hq) hq
    · exact ih hp (drop_zero hn hq hp)

omit [IsCharP K 0] in
theorem take5 {u : FreeFree.Z} (hu : u.length ≤ 5) :
    P5.eval t (Reduced.take5 u) = ev u t := by
  match u with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
    simp [Reduced.take5,P5.eval,ev] <;> grind
  | _::_::_::_::_::_::_ => simp at hu

theorem cop5_sound {u v : FreeFree.Z} (hp : ev u t = 0) (hq : ev v t = 0)
    (h : cop5 u v = true) : False := by
  simp only [cop5,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  have e := test_sound ((take5 h.1.1).trans hp) ((take5 h.1.2).trans hq) 9
  exact Bool.noConfusion (e.symm.trans h.2)

theorem bound5 {D : Reduced} {f : V → V} {R : Block Idx → Bool}
    {P : Idx → Vec K} {l : List Row} {bad : FreeFree.Z}
    (hg : good D f bad R l = true) (hb : ev bad (D.arg t) ≠ 0)
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out t f) q) :
    count (fun i => R (row i) = true ∧ Events.single near (fun j => zeroRow P (row j)) i)
      ≤ budget5 l := by
  apply greedy_bound apart5 P (fun q => R q = true) (active l) Prod.fst
  · intro q ho hr hq
    have he := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hg).1
    have h : q ∈ (rows 13).filter R := List.mem_filter.mpr ⟨(rows_mem _).mpr ho,hr⟩
    rw [← he] at h
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp h
    refine ⟨r,List.mem_filter.mpr ⟨hm,?_⟩,rfl⟩
    change (!Free.constNz r.2.2) = true
    rw [Free.const_false (row_zero hg hb hz hm hq)]
    rfl
  · intro u hu v hv hh
    cases Bool.or_eq_true_iff.mp hh with
    | inl ht => exact Or.inl (touch_sound ht)
    | inr hc =>
      right
      intro h
      exact cop5_sound (row_zero hg hb hz (List.mem_filter.mp hu).1 h.1)
        (row_zero hg hb hz (List.mem_filter.mp hv).1 h.2) hc

#print axioms bound5
end Circles.Space.Buckets.Pack

