-- SPDX-License-Identifier: MIT
import orchardPerm
namespace Orchard.Orbit
open Classify.Twelve

def code (t : Certificate) := t.2.2.1
def weight (t : Certificate) := 479001600 / t.2.2.2

theorem valid_parts {e : Nat} {t : Certificate} (h : valid e t = true) :
    Good e t.1 ∧ (∀ i, i ∈ t.2.1) ∧ fingerprint t.1 = code t ∧
      cap t.1 [] t.2.1 = t.2.2.2 := by
  obtain ⟨g,L,k,b⟩ := t
  simp only [valid,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a,c⟩,d⟩,f⟩,m⟩,n⟩,q⟩ := h
  exact ⟨⟨a,c,fun _ i => d _ i,fun _ => f _ (vs_mem _)⟩,fun _ => m _ (vs_mem _),n,q⟩

def member (t : Certificate) (g : G) := fingerprint g == code t

theorem member_true {e : Nat} {t : Certificate} (ht : valid e t = true) {p : V → V}
    (hp : p ∈ relabels) : member t (labelled t.1 p) = true := by
  obtain ⟨good,_,key,_⟩ := valid_parts ht
  have h := (labelled_valid good p hp).2.2
  exact beq_iff_eq.mpr ((fingerprint_eq h).symm.trans key)

theorem one_mass {e : Nat} {t : Certificate} {D : List G} (ht : valid e t = true)
    (incl : ∀ p ∈ relabels, labelled t.1 p ∈ D) :
    weight t ≤ (D.filter (member t)).length := by
  obtain ⟨good,cover,_,bd⟩ := valid_parts ht
  have h : relabels.length ≤ (D.filter (member t)).length * cap t.1 [] t.2.1 := by
    apply bucket _ _ (labelled t.1)
    · intro p hp
      exact List.mem_filter.mpr ⟨incl p hp,member_true ht hp⟩
    · intro g _
      apply fibre_bound (h := g)
      · exact relabel_nd.filter _
      · intro p hp
        obtain ⟨hm,hg⟩ := List.mem_filter.mp hp
        rw [← of_decide_eq_true hg]
        exact (labelled_valid good p hm).2.2
      · exact fun _ hn => (List.not_mem_nil hn).elim
      · exact fun i => Or.inl (cover i)
  rw [relabel_len] at h
  have q : 479001600 / cap t.1 [] t.2.1 ≤ _ := Nat.div_le_div_right h
  rw [Nat.mul_div_cancel _ (cap_pos _ _ _),bd] at q
  exact q

theorem mass {e : Nat} {C : List Certificate} {D : List G}
    (hv : ∀ t ∈ C, valid e t = true) (hk : (C.map code).Nodup)
    (incl : ∀ t ∈ C, ∀ p ∈ relabels, labelled t.1 p ∈ D) :
    (C.map weight).sum ≤ D.length := by
  induction C generalizing D with
  | nil => exact Nat.zero_le _
  | cons t C ih =>
    rw [List.map_cons,List.sum_cons]
    rw [List.map_cons,List.nodup_cons] at hk
    have b := (List.filter_append_perm (member t) D).length_eq
    rw [List.length_append] at b
    rw [← b]
    apply Nat.add_le_add
    · exact one_mass (hv t List.mem_cons_self) (incl t List.mem_cons_self)
    · apply ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) hk.2
      intro u hu p hp
      have m := member_true (hv u (List.mem_cons_of_mem _ hu)) hp
      refine List.mem_filter.mpr ⟨incl u (List.mem_cons_of_mem _ hu) p hp,?_⟩
      have ne : code u ≠ code t := fun eq => hk.1 (List.mem_map.mpr ⟨u,hu,eq⟩)
      simp [member,beq_iff_eq.mp m,ne]

theorem coverage {e : Nat} {C : List Certificate} {D : List G}
    (hc : check e D.length C = true)
    (all : ∀ g, g.Sublist pairs → Good e g → g ∈ D) :
    ∀ h ∈ D, ∃ t ∈ C, ∃ p : V → V, Iso t.1 h p := by
  intro h hh
  simp only [check,Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨hv,hk⟩,size⟩ := hc
  apply Classical.byContradiction
  intro miss
  have bound : (C.map weight).sum ≤ (D.erase h).length := by
    apply mass hv hk
    intro t ht p hp
    obtain ⟨sorted,good,H⟩ := labelled_valid (valid_parts (hv t ht)).1 p hp
    have ne : labelled t.1 p ≠ h := by
      intro eq
      exact miss ⟨t,ht,p,eq ▸ H⟩
    exact List.mem_erase_of_ne ne |>.mpr (all _ sorted good)
  change (C.map weight).sum = D.length at size
  rw [size,List.length_erase_of_mem hh] at bound
  have := List.length_pos_of_mem hh
  omega

#print axioms coverage
end Orchard.Orbit

