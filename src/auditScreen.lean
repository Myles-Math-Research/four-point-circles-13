-- SPDX-License-Identifier: MIT
import auditBatch
namespace Audit.Screen
open Lean.Grind Audit.Bridge
open Orchard (eval atom eval_basis eval_one eval_xor parity_zero row validRow total)
open Classify.Keys (digit unpack)

structure Sign (K : Type) [Field K] where
  bit : K → Bool
  neg : ∀ x y, x ≠ 0 → x + y = 0 → bit y = !(bit x)
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → bit (x*y) = xor (bit x) (bit y)

variable {K : Type} [Field K]

theorem det_rev (a b c : V K) : det a b c + det b a c = 0 := by
  simp only [det,cross,dot]
  grind
theorem det_rev2 (a b c : V K) : det a b c + det a c b = 0 := by
  simp only [det,cross,dot]
  grind
theorem product (a b c i j : V K) (h : det a b c = 0) :
    det a b i * det a c j = det a b j * det a c i := by
  have e : det a b i * det a c j - det a b j * det a c i =
      det a b c * det a i j := by
    simp only [det,cross,dot]
    grind
  rw [h] at e
  grind

def orient (s : Sign K) (p : I → V K) (a b c : I) :=
  s.bit (det (p a) (p b) (p c))

theorem opposite (s : Sign K) {x y : K} (nz : x ≠ 0) (e : x+y=0) :
    y ≠ 0 ∧ s.bit y = !(s.bit x) := by
  exact ⟨by grind, s.neg _ _ nz e⟩

theorem atom_sound (s : Sign K) (p : I → V K) (a b c : I)
    (hn : det (p a) (p b) (p c) ≠ 0) :
    eval (orient s p) (atom a b c) = orient s p a b c := by
  obtain ⟨h1,e1⟩ := opposite s hn (det_rev _ _ _)
  obtain ⟨h2,e2⟩ := opposite s hn (det_rev2 _ _ _)
  obtain ⟨h3,e3⟩ := opposite s h1 (det_rev2 _ _ _)
  obtain ⟨_,e4⟩ := opposite s h2 (det_rev _ _ _)
  obtain ⟨_,e5⟩ := opposite s h3 (det_rev _ _ _)
  unfold atom
  split <;> split <;> try split
  all_goals simp only [eval_xor, eval_basis, eval_one, orient, e1,e2,e3,e4,e5,
    Bool.true_xor, Bool.not_not]

theorem row_sound (s : Sign K) {p : I → V K} {T : List Row}
    (h : exactOn p T) (r : Orchard.Row) (hr : validRow T r) :
    eval (orient s p) (row r) = false := by
  obtain ⟨a,b,c,i,j⟩ := r
  obtain ⟨ht,_,hi,hj⟩ := hr
  have h1 : Orchard.Appears T a b c := by unfold Orchard.Appears; grind
  have h2 : Orchard.Appears T a c b := by unfold Orchard.Appears; grind
  have hai := mt (h a b c h1 i).mp hi
  have haj := mt (h a b c h1 j).mp hj
  have hci := mt (h a c b h2 i).mp (by grind)
  have hcj := mt (h a c b h2 j).mp (by grind)
  have prod := product _ _ _ (p i) (p j) ((h a b c h1 c).mpr (.inr (.inr rfl)))
  change eval _ ((atom a b i ^^^ atom a c j) ^^^ (atom a b j ^^^ atom a c i)) = false
  rw [eval_xor, eval_xor, eval_xor, atom_sound _ _ _ _ _ hai, atom_sound _ _ _ _ _ hcj,
      atom_sound _ _ _ _ _ haj, atom_sound _ _ _ _ _ hci]
  unfold orient
  rw [← s.mul _ _ hai hcj, ← s.mul _ _ haj hci, prod, Bool.xor_self]

theorem impossible {p : I → V K} {T : List Row} (s : Sign K) (h : exactOn p T)
    (rs : List Orchard.Row) (good : Orchard.check T rs = true) : False := by
  simp only [Orchard.check, Bool.and_eq_true_iff, beq_iff_eq] at good
  obtain ⟨ok,z⟩ := good
  have sound (u : List Orchard.Row) (hu : ∀ r ∈ u, decide (validRow T r) = true) :
      eval (orient s p) (total u) = false := by
    induction u with
    | nil => exact parity_zero _ _
    | cons r t ih =>
      have hr := _root_.of_decide_eq_true (hu r List.mem_cons_self)
      rw [total, eval_xor, row_sound s h r hr,
        ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))]
      rfl
  have bad := sound rs (List.all_eq_true.mp ok)
  rw [z, eval_one] at bad
  contradiction

def readRow (x : Nat) : Orchard.Row :=
  (digit (x >>> 16), digit (x >>> 12), digit (x >>> 8), digit (x >>> 4), digit x)

inductive Proof where
  | sign (length payload : Nat)
  | alg (frame data coeff : Nat) (weights : List Nat)
  | keep
abbrev Entry := Nat × Proof
def valid (n : Nat) : Entry → Bool
  | (key,.sign l v) => Orchard.check (Classify.Keys.row n key) (unpack readRow 20 l v)
  | (key,.alg a b c w) => Cert.valid n (key,a,b,c,w)
  | (_, .keep) => true
def kept : Entry → Bool
  | (_, .keep) => true
  | _ => false
def survivors (entries : List Entry) := (entries.filter kept).map Prod.fst

theorem screening [IsCharP K 0] {entries : List Entry} {n : Nat}
    (h : entries.all (valid n) = true) (s : Sign K) {key : Nat}
    (hk : key ∈ entries.map Prod.fst) {p : I → V K}
    (he : exactOn p (Classify.Keys.row n key)) :
    key ∈ survivors entries := by
  obtain ⟨⟨key,b⟩,hv,rfl⟩ := List.mem_map.mp hk
  have good := List.all_eq_true.mp h _ hv
  cases b with
  | sign l v => exact False.elim (impossible s he (unpack readRow 20 l v) good)
  | alg a b c w => exact False.elim (Cert.reject (Cert.decode (key,a,b,c,w)) good p he)
  | keep => exact List.mem_map.mpr ⟨(key,.keep),List.mem_filter.mpr ⟨hv,rfl⟩,rfl⟩
#print axioms screening

def Eliminate (n : Nat) (keys remain : List Nat) : Prop :=
  ∀ k ∈ keys, ∀ (K : Type) [Field K] [IsCharP K 0], Sign K →
    ∀ p : I → V K, exactOn p (Classify.Keys.row n k) → k ∈ remain

theorem checked {n : Nat} {keys remain : List Nat} (entries : List Entry)
    (h : entries.all (valid n) = true)
    (hk : entries.map Prod.fst = keys)
    (hr : (survivors entries).all (fun k => remain.contains k) = true) :
    Eliminate n keys remain := by
  subst keys
  intro key hx K _ _ s p hp
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hr _ (screening h s hx hp))

theorem empty {n : Nat} {remain : List Nat} : Eliminate n [] remain := by
  intro k hk
  contradiction

theorem step {n : Nat} {remain xs : List Nat} {ys : List (List Nat)}
    (A : Eliminate n xs remain) (B : Eliminate n ys.flatten remain) :
    Eliminate n (xs::ys).flatten remain := by
  intro k hk
  rw [List.flatten_cons,List.mem_append] at hk
  exact hk.elim (A k) (B k)

#print axioms checked
end Audit.Screen
