-- SPDX-License-Identifier: MIT
import classifyCore

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty

def source (e : Edge) : Nat × List (Nat × Triple) :=
  (flag e,(U.filter fun t => (footprint t).contains e).map fun t => (tag t,t))

theorem row_in {r : Nat × List (Nat × Triple)} (e : Edge) (h : e ∈ slots)
    (he : source e = r) : r ∈ table :=
  List.mem_map.mpr ⟨e,h,he⟩

theorem separate (P Q : Panel) (hP : P ⊆ table) (A : List Triple) {C : List Triple}
    (h : C ∈ paths (P++Q) (fill A) A) :
    ∃ B ∈ paths P (fill A) A, C ∈ paths Q (fill B) B := by
  induction P generalizing A with
  | nil => exact ⟨A,List.mem_cons_self,h⟩
  | cons r rs ih =>
    obtain ⟨bit,opts⟩ := r
    have tail : rs ⊆ table := fun _ ht => hP (List.mem_cons_of_mem _ ht)
    rw [List.cons_append,paths] at h
    rw [paths]
    split at h
    · rename_i nz
      rw [ite_eq_left nz]
      exact ih tail _ h
    · rename_i hz
      rw [ite_eq_right hz]
      obtain ⟨⟨code,t⟩,hm,hit⟩ := List.mem_flatMap.mp h
      change C ∈ (if fill A &&& code == 0 then paths (rs ++ Q) (fill A ||| code) (t::A) else []) at hit
      -- Only panels with the correct block tag are allowed.
      have hc : code = tag t := by
        obtain ⟨e,_,eq⟩ := List.mem_map.mp (hP List.mem_cons_self)
        simp only [Prod.mk.injEq] at eq
        rw [← eq.2] at hm
        obtain ⟨u,_,he⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at he
        exact he.1.symm.trans (congrArg tag he.2)
      split at hit
      · rename_i hz'
        rw [Nat.or_comm,hc] at hit
        obtain ⟨B,hb,hen⟩ := ih tail (t :: A) hit
        refine ⟨B,List.mem_flatMap.mpr ⟨(code,t),hm,?_⟩,hen⟩
        change B ∈ (if fill A &&& code == 0 then paths rs (fill A ||| code) (t::A) else [])
        rw [ite_eq_left hz', Nat.or_comm, hc]
        exact hb
      · exact (List.not_mem_nil hit).elim

def Verified (P : Panel) (A : List Triple) : Prop :=
  ∀ C ∈ paths P (fill A) A, ∃ n, witness C n = true

def VerifiedAfter (P : Panel) (L : List (List Triple)) :=
  ∀ A ∈ L, Verified P A

theorem checked (P : Panel) (A : List Triple) (codes : List Nat)
    (h : allChecked (paths P (fill A) A) codes = true) : Verified P A :=
  fun _ hc => accepted h hc

theorem together (P Q : Panel) (hP : P ⊆ table) (A : List Triple)
    (h : VerifiedAfter Q (paths P (fill A) A)) : Verified (P++Q) A := by
  intro C hc
  obtain ⟨B,hb,hc'⟩ := separate P Q hP A hc
  exact h B hb C hc'

theorem covered (P : Panel) (hP : P ⊆ table)
    (ha : Verified P (star true)) (hb : Verified P (star false)) : Orchard.Covers20 := by
  intro xs hp hn
  obtain ⟨f,z,hf,hs⟩ := Orchard.normalize xs hp hn
  obtain ⟨C,hc,fit⟩ := path_exists hp hn hf P hP _ (star_fits z hs)
  have ok : Verified P (star z) := by cases z; exact hb; exact ha
  obtain ⟨n,h⟩ := ok C hc
  exact apply_witness hf fit h

#print axioms covered
end Classify.Twenty.Kernel
