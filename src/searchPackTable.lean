/- SPDX-License-Identifier: MIT
   Kernel replay interface for the 100 syncs with a free parameter. -/
import searchPackFive
import sourcesFixedTable

namespace Circles.Space.Buckets.Pack
open Lean.Grind Classify.Twelve Retained TwoCenters
attribute [local instance] Lean.Grind.Ring.intCast

abbrev Entry := Nat × MatchRow × List V

def verify (D : Reduced) (a b : Model × V) (s : List V) (l : List Row) : Bool :=
  D.k == 1 && b.1.free &&
  good D (Sync.value s) b.1.bad (fastRemain a.1 b.1 a.2 (Sync.value s)) l &&
  decide (a.1.level + b.1.level + budget5 l ≤ 53 + a.1.joint a.2)

def Checked (x : Entry) : Prop :=
  ∃ l, verify (atIndex x.1) x.2.1.a x.2.1.b x.2.2 l = true

def selected : List Entry := Sync.retained.filter (fun u => !(atIndex u.1).fixed)
def Replayed : Prop := ∀ x ∈ selected, Checked x

theorem insert {x : Entry} {l : List Entry} (h : Checked x)
    (hl : ∀ z ∈ l, Checked z) : ∀ z ∈ x::l, Checked z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hm
  · exact h
  · exact hl _ hm

theorem empty : ∀ z ∈ ([] : List Entry), Checked z := by simp

variable {K : Type} [Field K] [IsCharP K 0]

theorem checkedFreeKernel {i : Nat} {e : MatchRow} {s : List V} {P : Idx → Vec K} {y : K}
    (verified : Replayed) (h : (i,e,s) ∈ Sync.retained)
    (hf : (atIndex i).fixed = false)
    (ha : e.b.1.admissible y)
    (hz : ∀ q, eligible e s q = true → zeroRow P q →
      zeroRow ((atIndex i).out y (Sync.value s)) q) :
    e.a.1.level + e.b.1.level +
      count (fun r => eligible e s (row r) = true ∧
        Events.single near (fun j => zeroRow P (row j)) r) ≤ 53 + e.a.1.joint e.a.2 := by
  obtain ⟨l,hl⟩ := verified (i,e,s) (List.mem_filter.mpr ⟨h,by simpa using hf⟩)
  simp only [verify,Bool.and_eq_true_iff,beq_iff_eq,fastRemain_eq,decide_eq_true_eq] at hl
  obtain ⟨⟨⟨hk,he⟩,hg⟩,hn⟩ := hl
  have hb : ev e.b.1.bad ((atIndex i).arg y) ≠ 0 := by
    have hy : (atIndex i).arg y = y := by
      rw [Reduced.arg,hk]
      grind
    rw [hy]
    exact Model.free_bad_ne he ha
  exact Nat.le_trans (Nat.add_le_add_left (bound5 hg hb hz) _) hn

#print axioms checkedFreeKernel
end Circles.Space.Buckets.Pack

