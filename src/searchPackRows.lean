/- SPDX-License-Identifier: MIT
   Polynomial identities for the free-parameter block checker. -/
import searchPacked

namespace Circles.Space.Buckets.Pack
open Lean.Grind Classify.Twelve Retained TwoCenters FreeFree
attribute [local instance] Lean.Grind.Ring.intCast

abbrev Cert := List Z × Z
abbrev Row := Block Idx × Cert

def prod : List Z → Z → Z
  | [],p => p
  | d::ds,p => mul d (prod ds p)

def compact : List Z → Z → Point
  | [],p => pack p
  | d::ds,p => times (pack d) (compact ds p)

theorem compact_ok (ds : List Z) (p : Z) : Fits (compact ds p) (prod ds p) := by
  induction ds with
  | nil => exact packed _
  | cons d ds ih => exact (packed d).times ih

def accept (D : Reduced) (f : V → V) (ds : List Z) (r : Row) : Bool :=
  r.2.1.all ds.contains && matchAt (det (D.rows f) r.1) (compact r.2.1 r.2.2)

def active (l : List Row) : List Row := l.filter fun r => !Free.constNz r.2.2

def sep (u v : Row) : Bool := Free.test (u.1,u.2.2) (v.1,v.2.2)

def budget (l : List Row) : Nat := (greedy sep (active l)).length

def good (D : Reduced) (f : V → V) (bad : Z) (R : Block Idx → Bool)
    (l : List Row) : Bool :=
  let ds := Free.known bad
  ((l.map Prod.fst) == ((rows 13).filter R)) && l.all (accept D f ds)

variable {K : Type} [Field K] {p bad : Z} {t : K} {D : Reduced} {f : V → V}
    {R : Block Idx → Bool} {P : Idx → Vec K} {l : List Row}

theorem prod_zero {ds : List Z} (hb : ev bad t ≠ 0)
    (hd : ds.all (Free.known bad).contains = true)
    (hp : ev (prod ds p) t = 0) : ev p t = 0 := by
  induction ds with
  | nil => exact hp
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff] at hd
    have hn := Free.known_sound hb d (List.contains_iff_mem.mp hd.1)
    rw [prod,eval_mul] at hp
    apply ih hd.2
    grind

theorem row_zero {r : Row} (hg : good D f bad R l = true) (hb : ev bad (D.arg t) ≠ 0)
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out t f) q)
    (hr : r ∈ l) (h : zeroRow P r.1) : ev r.2.2 (D.arg t) = 0 := by
  simp only [good,Bool.and_eq_true_iff,beq_iff_eq] at hg
  have hm : r.1 ∈ l.map Prod.fst := List.mem_map_of_mem hr
  rw [hg.1] at hm
  have hx := hz _ (List.mem_filter.mp hm).2 h
  have hz0 := (detAt_eval add sub mul (fun p => ev p (D.arg t)) (D.rows f)
    (fun a b => eval_add a b _) (fun a b => eval_sub a b _) (fun a b => eval_mul a b _) r.1).mp hx
  have he := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hg.2 r hr)
  exact prod_zero hb he.1 ((equal (detFits _ _) (compact_ok _ _) he.2 _).symm.trans hz0)

variable [IsCharP K 0]

theorem bound (hg : good D f bad R l = true) (hb : ev bad (D.arg t) ≠ 0)
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out t f) q) :
    count (fun i => R (row i) = true ∧ Events.single near (fun j => zeroRow P (row j)) i)
      ≤ budget l := by
  apply greedy_bound sep P (fun q => R q = true) (active l) Prod.fst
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
      have ha := Free.cop_sound (n:=u.2.2.length+v.2.2.length+1)
        (row_zero hg hb hz (List.mem_filter.mp hu).1 h.1)
        (row_zero hg hb hz (List.mem_filter.mp hv).1 h.2)
      exact Bool.noConfusion (ha.symm.trans hc)

#print axioms bound
end Circles.Space.Buckets.Pack

