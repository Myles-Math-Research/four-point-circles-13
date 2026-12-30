-- SPDX-License-Identifier: MIT
import orchardOrbit

namespace Orchard.Orbit
open Classify.Twelve

def words : Nat → List V → List (List V)
  | 0, _ => [[]]
  | n+1, L => L.flatMap (fun x => (words n (L.erase x)).map (x :: ·))

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

theorem sum_same {A : Type} (L : List A) (f : A → Nat) (k : Nat)
    (h : ∀ x ∈ L, f x = k) : (L.map f).sum = L.length * k := by
  induction L with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons,List.sum_cons,h x List.mem_cons_self,
      ih (fun _ a => h _ (List.mem_cons_of_mem _ a)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem words_count (n : Nat) (L : List V) (len : L.length = n) :
    (words n L).length = fac n := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [words,List.length_flatMap,fac,← len]
    apply sum_same
    intro x hx
    rw [List.length_map]
    exact ih _ (by rw [List.length_erase_of_mem hx,len]; rfl)

theorem words_perm (n : Nat) (L : List V) (len : L.length = n)
    (u : List V) (hu : u ∈ words n L) : u.Perm L := by
  induction n generalizing u L with
  | zero =>
    have := List.eq_nil_of_length_eq_zero len
    simp [words] at hu
    rw [hu,this]
  | succ n ih =>
    rw [words] at hu
    obtain ⟨x,hx,hn⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    exact (List.Perm.cons x (ih _ (by rw [List.length_erase_of_mem hx,len]; rfl) _ hv)).trans
      (List.perm_cons_erase hx).symm

theorem words_nd (n : Nat) (L : List V) (nd : L.Nodup) : (words n L).Nodup := by
  induction n generalizing L with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne h => ne (List.cons.inj h).2) (ih _ (nd.erase x))
    · apply List.Pairwise.imp _ nd
      intro x y h u hu v hv he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact h (List.cons.inj he).1

def atVertex (L : List V) (x : V) := if h : x.val < L.length then L[x.val] else x

def relabels := (words 12 vs).map atVertex

theorem vs_len : vs.length = 12 := by decide +kernel

theorem relabel_len : relabels.length = 479001600 := by
  rw [relabels,List.length_map,words_count 12 vs vs_len]
  decide +kernel

theorem relabel_nd : relabels.Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (words_nd 12 vs vs_fixed)
  intro u v hu hv he eq
  have lu := (words_perm _ _ vs_len u hu).length_eq.trans vs_len
  have lv := (words_perm _ _ vs_len v hv).length_eq.trans vs_len
  apply he
  apply List.ext_getElem (lu.trans lv.symm)
  intro i hi hj
  have e := congrFun eq (⟨i,by omega⟩ : V)
  simpa [atVertex,hi,hj] using e

theorem relabel_onto (p : V → V) (hp : p ∈ relabels) :
    Function.Injective p ∧ Function.Surjective p := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have perm := words_perm _ _ vs_len u hu
  have nd := perm.nodup_iff.mpr vs_fixed
  have len := perm.length_eq.trans vs_len
  constructor
  · intro i j e
    have x : i.val < u.length := by rw [len]; exact i.isLt
    have y : j.val < u.length := by rw [len]; exact j.isLt
    simp only [atVertex, x,y,dite_true] at e
    exact Fin.ext (nd.getElem_inj.mp e)
  · intro y
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (perm.symm.subset (vs_mem y))
    exact ⟨⟨i,by omega⟩,by simpa [atVertex,hi] using e⟩

def Good (e : Nat) (g : G) : Prop :=
  g.length = e ∧ g.Nodup ∧ g ⊆ pairs ∧ ∀ u, degree u g % 2 = 1

def edgeMap (p : V → V) (e : Edge) : Edge :=
  if p e.1 < p e.2 then (p e.1,p e.2) else (p e.2,p e.1)

def canon (g : G) := pairs.filter g.contains

theorem edge_order (p : V → V) (e : Edge) (u v : V) :
    (edgeMap p e = (u,v) ∨ edgeMap p e = (v,u)) ↔
    ((p e.1=u ∧ p e.2=v) ∨ (p e.1=v ∧ p e.2=u)) := by
  unfold edgeMap
  split <;> simp only [Prod.mk.injEq] <;> grind

theorem connected_map (g : G) (p : V → V) (hp : Function.Injective p) (u v : V) :
    connected g u v = connected (g.map (edgeMap p)) (p u) (p v) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    have a := edge_order p e (p u) (p v)
    obtain ⟨x,y⟩ := e
    simp only [hp.eq_iff] at a
    rw [Bool.eq_iff_iff] at ih ⊢
    unfold connected at *
    simp only [List.map_cons,List.contains_cons, Bool.or_eq_true,
      beq_iff_eq, Prod.mk.injEq] at *
    grind

theorem degree_map (g : G) (p : V → V) (hp : Function.Injective p) (u : V) :
    degree (p u) (g.map (edgeMap p)) = degree u g := by
  have H : (touches (p u)) ∘ (edgeMap p) = touches u := by
    funext e
    unfold Function.comp touches edgeMap
    split <;> simp [hp.eq_iff,or_comm]
  unfold degree
  rw [List.filter_map,H,List.length_map]

theorem good_map {e : Nat} {g : G} (hg : Good e g) (p : V → V)
    (hin : Function.Injective p) (hon : Function.Surjective p) :
    Good e (g.map (edgeMap p)) := by
  obtain ⟨len,nd,sub,odd⟩ := hg
  refine ⟨(List.length_map _).trans len,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨a,b⟩ ⟨c,d⟩ ha hc ne eq
    have hab := (mem_pairs _ _).mp (sub ha)
    have hcd := (mem_pairs _ _).mp (sub hc)
    unfold edgeMap at eq
    simp only at eq
    split at eq <;> split at eq <;> simp only [Prod.mk.injEq,hin.eq_iff] at eq <;> grind
  · intro x hx
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp hx
    have hab := (mem_pairs _ _).mp (sub hm)
    have ne : p a ≠ p b := fun e => Fin.ne_of_lt hab (hin e)
    unfold edgeMap
    simp only
    split <;> rw [mem_pairs] <;> grind
  · intro x
    obtain ⟨y,rfl⟩ := hon x
    rw [degree_map _ _ hin]
    exact odd y

theorem canon_perm {e : Nat} {g : G} (hg : Good e g) : (canon g).Perm g := by
  apply (List.perm_ext_iff_of_nodup (pairs_nodup.filter _) hg.2.1).mpr
  intro x
  simp only [List.mem_filter, List.contains_iff_mem]
  exact ⟨And.right,fun h => ⟨hg.2.2.1 h,h⟩⟩

theorem canon_conn {e : Nat} {g : G} (hg : Good e g) (x y : V) :
    connected (canon g) x y = connected g x y := by
  rw [Bool.eq_iff_iff]
  simp only [connected,Bool.or_eq_true,List.contains_iff_mem,
    (canon_perm hg).mem_iff]

def labelled (g : G) (p : V → V) := canon (g.map (edgeMap p))

theorem labelled_valid {e : Nat} {g : G} (hg : Good e g)
    (p : V → V) (hp : p ∈ relabels) :
    (labelled g p).Sublist pairs ∧ Good e (labelled g p) ∧ Iso g (labelled g p) p := by
  obtain ⟨hin,hon⟩ := relabel_onto p hp
  have good := good_map hg p hin hon
  have h := canon_perm good
  refine ⟨List.filter_sublist,
    ⟨h.length_eq.trans good.1, h.nodup_iff.mpr good.2.1, ?_, ?_⟩,hin,hon,?_⟩
  · exact fun _ x => good.2.2.1 (h.subset x)
  · intro x
    unfold degree labelled
    rw [(h.filter _).length_eq]
    exact good.2.2.2 x
  · intro x y
    unfold labelled
    rw [canon_conn good]
    exact connected_map _ _ hin _ _

#print axioms labelled_valid
end Orchard.Orbit

