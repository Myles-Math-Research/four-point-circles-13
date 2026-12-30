-- SPDX-License-Identifier: MIT
import classifyPack

namespace Classify.Pack
open Classify.Twelve Classify.Twenty
open Orchard hiding V Triple
open Orchard.Orbit (Iso G)

def Match (xs : List Triple) (m : Nat) (keys : List Nat) : Prop :=
  ∃ key ∈ keys, ∃ f : V → V, Function.Injective f ∧
    ∀ a b c, (a,b,c) ∈ Keys.row m key → Appears xs (f a) (f b) (f c)

def Covers (m : Nat) (keys : List Nat) : Prop :=
  ∀ xs, Packing xs → xs.length=m → Match xs m keys

def Checked (g : G) (m : Nat) (keys : List Nat) : Prop :=
  ∀ xs, Packing xs → ∀ f : V → V, Iso g (leave xs) f → Match xs m keys

/-- Each witness contains a table index and a base-12 relabeling. -/
def relab (n : Nat) (i : V) : V :=
  ⟨((n >>> 14) / 12^i.val)%12,Nat.mod_lt _ (by decide)⟩

def step (rows : Array (List Triple)) (C : List Triple) (n : Nat) : Bool :=
  match rows[n % 16384]? with
  | none => false
  | some T =>
    let p := relab n
    let tr := ordinary C
    injCheck p && T.all fun (a,b,c) => tr.contains (sort3 (p a) (p b) (p c))

def batch (rows : Array (List Triple)) : List (List Triple) → List Nat → Bool
  | [],[] => true
  | C::Cs,n::ns => step rows C n && batch rows Cs ns
  | _,_ => false

/-- The decoder is outside the soundness argument. Any accepted string
    must give a verified witness for every computed path. -/
def decode (s : String) : List Nat :=
  let (_,_,ns) := s.toList.foldl (fun (i,v,ns) c =>
      let d := c.toNat - (if c.toNat > 92 then 49 else 48)
      let w := v ||| (d <<< i)
      if i = 54 then (0,0,w::ns) else (i+6,w,ns))
      ((0,0,[]) : Nat × Nat × List Nat)
  ns.reverse

def test (g : G) (m : Nat) (keys : List Nat) (ord : Nat) (s : String) :=
  batch (keys.map (Keys.row m)).toArray (paths (view g ord) 0 []) (decode s)

theorem accepted_step {rows : Array (List Triple)} {Cs : List (List Triple)}
    {ns : List Nat} (h : batch rows Cs ns = true)
    {C : List Triple} (hm : C ∈ Cs) : ∃ n, step rows C n = true := by
  induction Cs generalizing ns with
  | nil => simp at hm
  | cons x ys ih =>
    cases ns with
    | nil => simp [batch] at h
    | cons n ns =>
      rw [batch,Bool.and_eq_true_iff] at h
      rcases List.mem_cons.mp hm with rfl|hx
      · exact ⟨n,h.1⟩
      · exact ih h.2 hx

theorem sound_step {xs C : List Triple} {f : V → V}
    (hf : Function.Injective f) (hl : Fits xs f C)
    {m n : Nat} {keys : List Nat}
    (h : step (keys.map (Keys.row m)).toArray C n = true) : Match xs m keys := by
  unfold step at h
  split at h
  · contradiction
  next T ht =>
    have hm : T ∈ keys.map (Keys.row m) := by
      rw [List.getElem?_toArray] at ht
      exact List.mem_of_getElem? ht
    obtain ⟨key,hkey,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hi,hh⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨key,hkey,f ∘ relab n,hf.comp (inj_pass hi),?_⟩
    intro a b c hb
    have ok := List.all_eq_true.mp hh (a,b,c) hb
    exact transfer_sorted (f := f) (a := relab n a) (b := relab n b) (c := relab n c)
      hl (List.contains_iff_mem.mp ok)

theorem sound {g : G} {m : Nat} {keys : List Nat} (ord : Nat) (s : String)
    (h : test g m keys ord s = true) : Checked g m keys := by
  intro xs hp f iso
  obtain ⟨C,hc,hl⟩ := live_path hp iso.inj _ (prepared hp iso ord) [] (by simp)
  obtain ⟨n,hn⟩ := accepted_step h hc
  exact sound_step iso.inj hl hn

#print axioms sound

end Classify.Pack
