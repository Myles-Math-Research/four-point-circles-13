/- SPDX-License-Identifier: MIT -/
import searchRooted
import searchTransfer
import auditRetained
import classifyPackCheck

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Audit.Screen

theorem kept18 (k : Nat) (hk : k ∈ retained18) :
    ∃ m : Model, m.level = 18 ∧ m.table = Classify.Keys.row 18 k := by
  simp only [retained18,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨.c18_1673,rfl,by decide +kernel⟩
  · exact ⟨.c18_2498,rfl,by decide +kernel⟩
  · exact ⟨.c18_2527,rfl,by decide +kernel⟩
  · exact ⟨.c18_2528,rfl,by decide +kernel⟩
  · exact ⟨.c18_2587,rfl,by decide +kernel⟩
  · exact ⟨.c18_2588,rfl,by decide +kernel⟩
  · exact ⟨.c18_4701,rfl,by decide +kernel⟩
  · exact ⟨.c18_5241,rfl,by decide +kernel⟩
  · exact ⟨.c18_5243,rfl,by decide +kernel⟩
  · exact ⟨.c18_5253,rfl,by decide +kernel⟩
  · exact ⟨.c18_6056,rfl,by decide +kernel⟩
  · exact ⟨.c18_8302,rfl,by decide +kernel⟩
  · exact ⟨.c18_9099,rfl,by decide +kernel⟩
  · exact ⟨.c18_9772,rfl,by decide +kernel⟩

theorem kept19 (k : Nat) (hk : k ∈ retained19) :
    ∃ m : Model, m.level = 19 ∧ m.table = Classify.Keys.row 19 k := by
  simp only [retained19,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact ⟨.c19_238,rfl,by decide +kernel⟩
  · exact ⟨.c19_488,rfl,by decide +kernel⟩
  · exact ⟨.c19_491,rfl,by decide +kernel⟩

variable {K : Type} [Field K]

def Filtered (K : Type) [Field K] (n : Nat) (keys keep : List Nat) : Prop :=
  ∀ k ∈ keys, ∀ p : V → Triple K, Audit.Forced.Full p (Classify.Keys.row n k) → k ∈ keep

theorem single {n : Nat} {keys keep : List Nat}
    (cover : Classify.Pack.Covers n keys)
    (len : ∀ k, (Classify.Keys.row n k).length = n)
    (valid : ∀ k ∈ keys, Packing (Classify.Keys.row n k))
    (ok : Filtered K n keys keep)
    (kept : ∀ k ∈ keep, ∃ m : Model, m.level = n ∧ m.table = Classify.Keys.row n k)
    {S : V → Triple K} (hs : separated S) (hl : (allLines S).length = n) :
    ∃ (m : Model) (f : V → V), m.level = (allLines S).length ∧
      Function.Injective f ∧ ∀ a b c, (a,b,c) ∈ m.table →
        _root_.Orchard.Appears (allLines S) (f a) (f b) (f c) := by
  obtain ⟨k,hk,f,hf,hm⟩ := cover _ (allLines_packing hs) hl
  have hp := valid k hk
  have full := full_transfer hs ((len k).trans hl.symm) (packing_nodup hp)
    (fun _ ht => (mem_blocks _ _ _).mp (hp.1 ht)) hf hm
  obtain ⟨m,h₁,h₂⟩ := kept k (ok k hk _ full)
  exact ⟨m,f,h₁.trans hl.symm,hf,by rw [h₂]; exact hm⟩

#print axioms kept18
#print axioms kept19
#print axioms single
end Circles.Space.Retained

