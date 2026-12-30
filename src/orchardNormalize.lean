/- SPDX-License-Identifier: MIT -/
import orchardNormalizeBase

namespace Orchard
open Classify.Twelve hiding Triple V

def Normalized (xs : List Triple) : Prop :=
  ∃ (f : V → V) (z : Bool), Function.Injective f ∧
  ∀ a b c, (a,b,c) ∈ (StarA ++ if z then StarB1 else StarB2) →
    Appears xs (f a) (f b) (f c)

def lookup (L : List V) (hl : L.length = 12) (x : V) : V :=
  L[x.val]'(by rw [hl]; exact x.isLt)

theorem unique_lookup (L : List V) (hl : L.length = 12) (h : L.Nodup) :
    Function.Injective (lookup L hl) := by
  intro i j e
  exact Fin.ext (h.getElem_inj.mp e)

theorem outside (L : List V) (hl : L.length < 12) : ∃ x, x ∉ L := by
  apply Classical.byContradiction
  intro hn
  have hs : List.finRange 12 ⊆ L :=
    fun x _ => Classical.byContradiction (fun h => hn ⟨x,h⟩)
  have hh := (List.nodup_finRange _).length_le_of_subset hs
  rw [List.length_finRange] at hh
  omega

theorem overcrowd (L : List V) (hl : L.length = 13) (h : L.Nodup) : False := by
  have hs : L ⊆ List.finRange 12 := fun _ _ => List.mem_finRange _
  have hh := h.length_le_of_subset hs
  rw [List.length_finRange] at hh
  omega

variable {xs : List Triple} {a b : V} {A B : V → V}

theorem finish (a b c d e f g h i j k l : V)
    (hd : [a,b,c,d,e,f,g,h,i,j,k,l].Nodup)
    (A1 : Appears xs a c d) (A2 : Appears xs a e f) (A3 : Appears xs a g h)
    (A4 : Appears xs a i j) (A5 : Appears xs a k l)
    (B1 : Appears xs b d e) (B2 : Appears xs b h i) (B3 : Appears xs b j k)
    (close : (Appears xs b f g ∧ Appears xs b l c) ∨
             (Appears xs b f c ∧ Appears xs b l g)) : Normalized xs := by
  let L := [a,b,c,d,e,f,g,h,i,j,k,l]
  have hl : L.length = 12 := rfl
  rcases close with ⟨B4,B5⟩|⟨B4,B5⟩
  · refine ⟨lookup L hl,true,unique_lookup _ _ hd,?_⟩
    intro x y z hm
    simp [StarA,StarB1] at hm
    rcases hm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact A1
    · exact A2
    · exact A3
    · exact A4
    · exact A5
    · exact B1
    · exact B4
    · exact B2
    · exact B3
    · exact appe_swap B5
  · refine ⟨lookup L hl,false,unique_lookup _ _ hd,?_⟩
    intro x y z hm
    simp [StarA,StarB2] at hm
    rcases hm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact A1
    · exact A2
    · exact A3
    · exact A4
    · exact A5
    · exact B1
    · exact appe_swap B4
    · exact B2
    · exact B3
    · exact appe_swap B5

theorem Rules.go {u : V} (R : Rules xs a b A B) (ha : u ≠ a) (hb : u ≠ b) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ Appears xs a u v ∧
      (v ≠ u ∧ A u = v ∧ A v = u ∧ B u ≠ v ∧ B v ≠ u) := by
  obtain ⟨ha',hb',hne,inv,app⟩ := R.left.step u ha hb
  exact ⟨A u,ha',hb',app,hne,rfl,inv,(R.sep u ha hb).symm,
    fun e => R.sep _ ha' hb' (inv.trans e.symm)⟩

theorem Rules.back {u : V} (R : Rules xs a b A B) (ha : u ≠ a) (hb : u ≠ b) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ Appears xs b u v ∧
      (v ≠ u ∧ B u = v ∧ B v = u ∧ A u ≠ v ∧ A v ≠ u) := by
  obtain ⟨hb',ha',hne,inv,app⟩ := R.right.step u hb ha
  exact ⟨B u,ha',hb',app,hne,rfl,inv,R.sep u ha hb,
    fun e => R.sep _ ha' hb' (e.trans inv.symm)⟩

theorem clash {x y u : V} (F : V → V) (h : F x = u) (k : F y ≠ u) : x ≠ y := by
  intro p
  exact k ((congrArg F p.symm).trans h)

theorem pull {x y u v : V} (F : V → V) (h : F x = u) (k : F y = v) (e : u ≠ v) : x ≠ y := by
  intro p
  exact e (h.symm.trans ((congrArg F p).trans k))

/- The two alternating perfect matchings on the ten remaining points
    have cycle lengths 10 or 4+6. -/
set_option maxHeartbeats 4000000 in
theorem normalize : ∀ xs : List Triple, Packing xs → xs.length = 20 → Normalized xs := by
  intro xs hp hn
  obtain ⟨a,b,A,B,R⟩ := get_rules hp hn
  have neq := R.ab
  obtain ⟨x2,out2⟩ := outside [a,b] (by simp)
  simp only [List.mem_cons,List.not_mem_nil] at out2
  have p2 : x2 ≠ a := by grind
  have q2 : x2 ≠ b := by grind
  obtain ⟨x3,p3,q3,t2_3,r3⟩ := R.go p2 q2
  obtain ⟨x4,p4,q4,t3_4,r4⟩ := R.back p3 q3
  obtain ⟨x5,p5,q5,t4_5,r5⟩ := R.go p4 q4
  obtain ⟨x6,p6,q6,t5_6,r6⟩ := R.back p5 q5
  by_cases e6 : x6 = x2
  · subst x6
    obtain ⟨x6,out6⟩ := outside [a,b,x2,x3,x4,x5] (by simp)
    simp only [List.mem_cons,List.not_mem_nil] at out6
    have p6 : x6 ≠ a := by grind
    have q6 : x6 ≠ b := by grind
    obtain ⟨x7,p7,q7,t6_7,r7⟩ := R.go p6 q6
    obtain ⟨x8,p8,q8,t7_8,r8⟩ := R.back p7 q7
    obtain ⟨x9,p9,q9,t8_9,r9⟩ := R.go p8 q8
    obtain ⟨x10,p10,q10,t9_10,r10⟩ := R.back p9 q9
    by_cases e10 : x10 = x6
    · subst x10
      obtain ⟨x10,out10⟩ := outside [a,b,x2,x3,x4,x5,x6,x7,x8,x9] (by simp)
      simp only [List.mem_cons,List.not_mem_nil] at out10
      have p10 : x10 ≠ a := by grind
      have q10 : x10 ≠ b := by grind
      obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
      obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
      exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
      have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k0_12 : a ≠ x12 := Ne.symm (p12)
      have k1_12 : b ≠ x12 := Ne.symm (q12)
      have k2_6 : x2 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inl z))))
      have k3_6 : x3 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_6 : x4 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_6 : x5 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k2_10 : x2 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inl z))))
      have k3_10 : x3 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_10 : x4 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_10 : x5 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_10 : x6 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
      have k7_10 : x7 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
      have k8_10 : x8 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
      have k9_10 : x9 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k2_5 : x2 ≠ x5 := r6.1
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k6_9 : x6 ≠ x9 := r10.1
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_7 : x2 ≠ x7 := pull A r3.2.1 r7.2.2.1 k3_6
      have k2_9 : x2 ≠ x9 := pull B r6.2.2.1 r10.2.1 k5_6
      have k2_11 : x2 ≠ x11 := pull A r3.2.1 r11.2.2.1 k3_10
      have k3_5 : x3 ≠ x5 := clash A r3.2.2.1 r6.2.2.2.1
      have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
      have k3_8 : x3 ≠ x8 := pull A r3.2.2.1 r9.2.1 k2_9
      have k3_9 : x3 ≠ x9 := pull B r4.2.1 r10.2.1 k4_6
      have k3_11 : x3 ≠ x11 := pull A r3.2.2.1 r11.2.2.1 k2_10
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
      have k4_9 : x4 ≠ x9 := pull B r4.2.2.1 r10.2.1 k3_6
      have k4_11 : x4 ≠ x11 := pull A r5.2.1 r11.2.2.1 k5_10
      have k4_12 : x4 ≠ x12 := pull B r4.2.2.1 r12.2.2.1 k3_11
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_8 : x5 ≠ x8 := pull A r5.2.2.1 r9.2.1 k4_9
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
      have k5_12 : x5 ≠ x12 := pull B r6.2.1 r12.2.2.1 k2_11
      have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
      have k6_11 : x6 ≠ x11 := pull A r7.2.1 r11.2.2.1 k7_10
      have k7_9 : x7 ≠ x9 := clash A r7.2.2.1 r10.2.2.2.1
      have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
      have k2_8 : x2 ≠ x8 := Ne.symm (pull A r9.2.1 r3.2.1 (Ne.symm k3_9))
      have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
      have k8_12 : x8 ≠ x12 := pull B r8.2.2.1 r12.2.2.1 k7_11
      have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
      have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k6_11
      have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
      have k2_12 : x2 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.2.1 (Ne.symm k5_11))
      have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
      have k6_12 : x6 ≠ x12 := Ne.symm (pull B r12.2.2.1 r10.2.2.1 (Ne.symm k9_11))
      have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k8_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
             ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
             ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
             ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
             ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
             ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
             ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
             ⟨k8_9,k8_10,k8_11,k8_12⟩,
             ⟨k9_10,k9_11,k9_12⟩,
             ⟨k10_11,k10_12⟩,
             k11_12⟩
    obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
    obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
    have close : x12 = x6 := by
      apply Classical.byContradiction
      intro ne
      exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
      have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k0_12 : a ≠ x12 := Ne.symm (p12)
      have k1_12 : b ≠ x12 := Ne.symm (q12)
      have k2_6 : x2 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inl z))))
      have k3_6 : x3 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_6 : x4 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_6 : x5 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_10 : x6 ≠ x10 := Ne.symm (e10)
      have k6_12 : x6 ≠ x12 := Ne.symm (ne)
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k2_5 : x2 ≠ x5 := r6.1
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_7 : x2 ≠ x7 := pull A r3.2.1 r7.2.2.1 k3_6
      have k3_5 : x3 ≠ x5 := clash A r3.2.2.1 r6.2.2.2.1
      have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_8 : x5 ≠ x8 := pull B r6.2.1 r8.2.2.1 k2_7
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
      have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
      have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
      have k7_10 : x7 ≠ x10 := pull B r8.2.1 r10.2.2.1 k8_9
      have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
      have k2_8 : x2 ≠ x8 := Ne.symm (pull B r8.2.2.1 r6.2.2.1 (Ne.symm k5_7))
      have k3_8 : x3 ≠ x8 := Ne.symm (pull B r8.2.2.1 r4.2.1 (Ne.symm k4_7))
      have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
      have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
      have k8_12 : x8 ≠ x12 := pull B r8.2.2.1 r12.2.2.1 k7_11
      have k2_9 : x2 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.1 (Ne.symm k3_8))
      have k3_9 : x3 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.2.1 (Ne.symm k2_8))
      have k4_9 : x4 ≠ x9 := Ne.symm (pull A r9.2.2.1 r5.2.1 (Ne.symm k5_8))
      have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
      have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k10_11
      have k2_10 : x2 ≠ x10 := Ne.symm (pull B r10.2.2.1 r6.2.2.1 (Ne.symm k5_9))
      have k3_10 : x3 ≠ x10 := Ne.symm (pull B r10.2.2.1 r4.2.1 (Ne.symm k4_9))
      have k4_10 : x4 ≠ x10 := Ne.symm (pull B r10.2.2.1 r4.2.2.1 (Ne.symm k3_9))
      have k5_10 : x5 ≠ x10 := Ne.symm (pull B r10.2.2.1 r6.2.1 (Ne.symm k2_9))
      have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
      have k2_11 : x2 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.1 (Ne.symm k3_10))
      have k3_11 : x3 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.2.1 (Ne.symm k2_10))
      have k4_11 : x4 ≠ x11 := Ne.symm (pull A r11.2.2.1 r5.2.1 (Ne.symm k5_10))
      have k5_11 : x5 ≠ x11 := Ne.symm (pull A r11.2.2.1 r5.2.2.1 (Ne.symm k4_10))
      have k6_11 : x6 ≠ x11 := Ne.symm (pull A r11.2.2.1 r7.2.1 (Ne.symm k7_10))
      have k2_12 : x2 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.2.1 (Ne.symm k5_11))
      have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
      have k4_12 : x4 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.2.1 (Ne.symm k3_11))
      have k5_12 : x5 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.1 (Ne.symm k2_11))
      have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k8_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
             ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
             ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
             ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
             ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
             ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
             ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
             ⟨k8_9,k8_10,k8_11,k8_12⟩,
             ⟨k9_10,k9_11,k9_12⟩,
             ⟨k10_11,k10_12⟩,
             k11_12⟩
    subst x12
    apply finish a b x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    · have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k2_6 : x2 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inl z))))
      have k3_6 : x3 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_6 : x4 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_6 : x5 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_10 : x6 ≠ x10 := Ne.symm (e10)
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k2_5 : x2 ≠ x5 := r6.1
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k6_11 : x6 ≠ x11 := r12.1
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_7 : x2 ≠ x7 := pull A r3.2.1 r7.2.2.1 k3_6
      have k2_11 : x2 ≠ x11 := pull B r6.2.2.1 r12.2.1 k5_6
      have k3_5 : x3 ≠ x5 := clash A r3.2.2.1 r6.2.2.2.1
      have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
      have k3_10 : x3 ≠ x10 := pull A r3.2.2.1 r11.2.1 k2_11
      have k3_11 : x3 ≠ x11 := pull B r4.2.1 r12.2.1 k4_6
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
      have k4_9 : x4 ≠ x9 := pull B r4.2.2.1 r10.2.1 k3_10
      have k4_11 : x4 ≠ x11 := pull B r4.2.2.1 r12.2.1 k3_6
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_8 : x5 ≠ x8 := pull A r5.2.2.1 r9.2.1 k4_9
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k5_10 : x5 ≠ x10 := pull A r5.2.2.1 r11.2.1 k4_11
      have k5_11 : x5 ≠ x11 := pull B r6.2.1 r12.2.1 k2_6
      have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
      have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
      have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
      have k7_10 : x7 ≠ x10 := pull A r7.2.2.1 r11.2.1 k6_11
      have k7_11 : x7 ≠ x11 := clash A r7.2.2.1 r12.2.2.2.1
      have k2_8 : x2 ≠ x8 := Ne.symm (pull B r8.2.2.1 r6.2.2.1 (Ne.symm k5_7))
      have k3_8 : x3 ≠ x8 := Ne.symm (pull B r8.2.2.1 r4.2.1 (Ne.symm k4_7))
      have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
      have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
      have k2_9 : x2 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.1 (Ne.symm k3_8))
      have k3_9 : x3 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.2.1 (Ne.symm k2_8))
      have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
      have k2_10 : x2 ≠ x10 := Ne.symm (pull A r11.2.1 r3.2.1 (Ne.symm k3_11))
      have k4_10 : x4 ≠ x10 := Ne.symm (pull A r11.2.1 r5.2.1 (Ne.symm k5_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11⟩,
             ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11⟩,
             ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11⟩,
             ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11⟩,
             ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11⟩,
             ⟨k6_7,k6_8,k6_9,k6_10,k6_11⟩,
             ⟨k7_8,k7_9,k7_10,k7_11⟩,
             ⟨k8_9,k8_10,k8_11⟩,
             ⟨k9_10,k9_11⟩,
             k10_11⟩
    · exact t2_3
    · exact t4_5
    · exact t6_7
    · exact t8_9
    · exact t10_11
    · exact t3_4
    · exact t7_8
    · exact t9_10
    · exact Or.inr ⟨t5_6, t11_12⟩
  obtain ⟨x7,p7,q7,t6_7,r7⟩ := R.go p6 q6
  obtain ⟨x8,p8,q8,t7_8,r8⟩ := R.back p7 q7
  by_cases e8 : x8 = x2
  · subst x8
    obtain ⟨x8,out8⟩ := outside [a,b,x2,x3,x4,x5,x6,x7] (by simp)
    simp only [List.mem_cons,List.not_mem_nil] at out8
    have p8 : x8 ≠ a := by grind
    have q8 : x8 ≠ b := by grind
    obtain ⟨x9,p9,q9,t8_9,r9⟩ := R.go p8 q8
    obtain ⟨x10,p10,q10,t9_10,r10⟩ := R.back p9 q9
    obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
    obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
    have close : x12 = x8 := by
      apply Classical.byContradiction
      intro ne
      exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
      have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k0_12 : a ≠ x12 := Ne.symm (p12)
      have k1_12 : b ≠ x12 := Ne.symm (q12)
      have k2_8 : x2 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inl z))))
      have k3_8 : x3 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_8 : x4 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_8 : x5 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_8 : x6 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
      have k7_8 : x7 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
      have k2_6 : x2 ≠ x6 := Ne.symm (e6)
      have k8_12 : x8 ≠ x12 := Ne.symm (ne)
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k2_7 : x2 ≠ x7 := r8.1
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
      have k2_9 : x2 ≠ x9 := pull A r3.2.1 r9.2.2.1 k3_8
      have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
      have k3_6 : x3 ≠ x6 := pull A r3.2.2.1 r7.2.1 k2_7
      have k3_7 : x3 ≠ x7 := clash A r3.2.2.1 r8.2.2.2.1
      have k3_9 : x3 ≠ x9 := pull A r3.2.2.1 r9.2.2.1 k2_8
      have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_9 : x4 ≠ x9 := pull A r5.2.1 r9.2.2.1 k5_8
      have k4_10 : x4 ≠ x10 := pull B r4.2.2.1 r10.2.2.1 k3_9
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
      have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
      have k6_10 : x6 ≠ x10 := pull B r6.2.2.1 r10.2.2.1 k5_9
      have k6_12 : x6 ≠ x12 := pull B r6.2.2.1 r12.2.2.1 k5_11
      have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
      have k7_10 : x7 ≠ x10 := pull B r8.2.1 r10.2.2.1 k2_9
      have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
      have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
      have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
      have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
      have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k10_11
      have k2_10 : x2 ≠ x10 := Ne.symm (pull B r10.2.2.1 r8.2.2.1 (Ne.symm k7_9))
      have k3_10 : x3 ≠ x10 := Ne.symm (pull B r10.2.2.1 r4.2.1 (Ne.symm k4_9))
      have k5_10 : x5 ≠ x10 := Ne.symm (pull B r10.2.2.1 r6.2.1 (Ne.symm k6_9))
      have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
      have k2_11 : x2 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.1 (Ne.symm k3_10))
      have k3_11 : x3 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.2.1 (Ne.symm k2_10))
      have k4_11 : x4 ≠ x11 := Ne.symm (pull A r11.2.2.1 r5.2.1 (Ne.symm k5_10))
      have k6_11 : x6 ≠ x11 := Ne.symm (pull A r11.2.2.1 r7.2.1 (Ne.symm k7_10))
      have k2_12 : x2 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.2.1 (Ne.symm k7_11))
      have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
      have k4_12 : x4 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.2.1 (Ne.symm k3_11))
      have k5_12 : x5 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.1 (Ne.symm k6_11))
      have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k2_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
             ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
             ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
             ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
             ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
             ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
             ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
             ⟨k8_9,k8_10,k8_11,k8_12⟩,
             ⟨k9_10,k9_11,k9_12⟩,
             ⟨k10_11,k10_12⟩,
             k11_12⟩
    subst x12
    apply finish a b x8 x9 x10 x11 x2 x3 x4 x5 x6 x7
    · have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k2_8 : x2 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inl z))))
      have k3_8 : x3 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_8 : x4 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_8 : x5 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_8 : x6 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
      have k7_8 : x7 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
      have k2_6 : x2 ≠ x6 := Ne.symm (e6)
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k2_7 : x2 ≠ x7 := r8.1
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k8_11 : x8 ≠ x11 := r12.1
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
      have k2_9 : x2 ≠ x9 := pull A r3.2.1 r9.2.2.1 k3_8
      have k2_11 : x2 ≠ x11 := pull B r8.2.2.1 r12.2.1 k7_8
      have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
      have k3_6 : x3 ≠ x6 := pull A r3.2.2.1 r7.2.1 k2_7
      have k3_7 : x3 ≠ x7 := clash A r3.2.2.1 r8.2.2.2.1
      have k3_9 : x3 ≠ x9 := pull A r3.2.2.1 r9.2.2.1 k2_8
      have k3_10 : x3 ≠ x10 := pull A r3.2.2.1 r11.2.1 k2_11
      have k3_11 : x3 ≠ x11 := pull B r4.2.1 r12.2.1 k4_8
      have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_9 : x4 ≠ x9 := pull A r5.2.1 r9.2.2.1 k5_8
      have k4_10 : x4 ≠ x10 := pull B r4.2.2.1 r10.2.2.1 k3_9
      have k4_11 : x4 ≠ x11 := pull B r4.2.2.1 r12.2.1 k3_8
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k5_10 : x5 ≠ x10 := pull A r5.2.2.1 r11.2.1 k4_11
      have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
      have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
      have k6_10 : x6 ≠ x10 := pull B r6.2.2.1 r10.2.2.1 k5_9
      have k6_11 : x6 ≠ x11 := pull B r6.2.2.1 r12.2.1 k5_8
      have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
      have k7_10 : x7 ≠ x10 := pull A r7.2.2.1 r11.2.1 k6_11
      have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
      have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
      have k9_11 : x9 ≠ x11 := clash A r9.2.2.1 r12.2.2.2.1
      have k2_10 : x2 ≠ x10 := Ne.symm (pull A r11.2.1 r3.2.1 (Ne.symm k3_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_8,k0_9,k0_10,k0_11,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7⟩,
             ⟨k1_8,k1_9,k1_10,k1_11,k1_2,k1_3,k1_4,k1_5,k1_6,k1_7⟩,
             ⟨k8_9,k8_10,k8_11,(Ne.symm k2_8),(Ne.symm k3_8),(Ne.symm k4_8),(Ne.symm k5_8),(Ne.symm k6_8),(Ne.symm k7_8)⟩,
             ⟨k9_10,k9_11,(Ne.symm k2_9),(Ne.symm k3_9),(Ne.symm k4_9),(Ne.symm k5_9),(Ne.symm k6_9),(Ne.symm k7_9)⟩,
             ⟨k10_11,(Ne.symm k2_10),(Ne.symm k3_10),(Ne.symm k4_10),(Ne.symm k5_10),(Ne.symm k6_10),(Ne.symm k7_10)⟩,
             ⟨(Ne.symm k2_11),(Ne.symm k3_11),(Ne.symm k4_11),(Ne.symm k5_11),(Ne.symm k6_11),(Ne.symm k7_11)⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7⟩,
             ⟨k3_4,k3_5,k3_6,k3_7⟩,
             ⟨k4_5,k4_6,k4_7⟩,
             ⟨k5_6,k5_7⟩,
             k6_7⟩
    · exact t8_9
    · exact t10_11
    · exact t2_3
    · exact t4_5
    · exact t6_7
    · exact t9_10
    · exact t3_4
    · exact t5_6
    · exact Or.inr ⟨t11_12, t7_8⟩
  obtain ⟨x9,p9,q9,t8_9,r9⟩ := R.go p8 q8
  obtain ⟨x10,p10,q10,t9_10,r10⟩ := R.back p9 q9
  by_cases e10 : x10 = x2
  · subst x10
    obtain ⟨x10,out10⟩ := outside [a,b,x2,x3,x4,x5,x6,x7,x8,x9] (by simp)
    simp only [List.mem_cons,List.not_mem_nil] at out10
    have p10 : x10 ≠ a := by grind
    have q10 : x10 ≠ b := by grind
    obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
    obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
    exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
    have k0_1 : a ≠ b := neq
    have k0_2 : a ≠ x2 := Ne.symm (p2)
    have k1_2 : b ≠ x2 := Ne.symm (q2)
    have k0_3 : a ≠ x3 := Ne.symm (p3)
    have k1_3 : b ≠ x3 := Ne.symm (q3)
    have k0_4 : a ≠ x4 := Ne.symm (p4)
    have k1_4 : b ≠ x4 := Ne.symm (q4)
    have k0_5 : a ≠ x5 := Ne.symm (p5)
    have k1_5 : b ≠ x5 := Ne.symm (q5)
    have k0_6 : a ≠ x6 := Ne.symm (p6)
    have k1_6 : b ≠ x6 := Ne.symm (q6)
    have k0_7 : a ≠ x7 := Ne.symm (p7)
    have k1_7 : b ≠ x7 := Ne.symm (q7)
    have k0_8 : a ≠ x8 := Ne.symm (p8)
    have k1_8 : b ≠ x8 := Ne.symm (q8)
    have k0_9 : a ≠ x9 := Ne.symm (p9)
    have k1_9 : b ≠ x9 := Ne.symm (q9)
    have k0_10 : a ≠ x10 := Ne.symm (p10)
    have k1_10 : b ≠ x10 := Ne.symm (q10)
    have k0_11 : a ≠ x11 := Ne.symm (p11)
    have k1_11 : b ≠ x11 := Ne.symm (q11)
    have k0_12 : a ≠ x12 := Ne.symm (p12)
    have k1_12 : b ≠ x12 := Ne.symm (q12)
    have k2_10 : x2 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inl z))))
    have k3_10 : x3 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    have k4_10 : x4 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    have k5_10 : x5 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    have k6_10 : x6 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
    have k7_10 : x7 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
    have k8_10 : x8 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
    have k9_10 : x9 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
    have k2_6 : x2 ≠ x6 := Ne.symm (e6)
    have k2_8 : x2 ≠ x8 := Ne.symm (e8)
    have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
    have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
    have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
    have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
    have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
    have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
    have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
    have k2_9 : x2 ≠ x9 := r10.1
    have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
    have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
    have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
    have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
    have k2_7 : x2 ≠ x7 := pull B r10.2.2.1 r8.2.1 (Ne.symm k8_9)
    have k2_11 : x2 ≠ x11 := pull A r3.2.1 r11.2.2.1 k3_10
    have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
    have k3_6 : x3 ≠ x6 := pull A r3.2.2.1 r7.2.1 k2_7
    have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
    have k3_8 : x3 ≠ x8 := pull A r3.2.2.1 r9.2.1 k2_9
    have k3_9 : x3 ≠ x9 := clash A r3.2.2.1 r10.2.2.2.1
    have k3_11 : x3 ≠ x11 := pull A r3.2.2.1 r11.2.2.1 k2_10
    have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
    have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
    have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
    have k4_9 : x4 ≠ x9 := pull B r4.2.2.1 r10.2.1 (Ne.symm k2_3)
    have k4_11 : x4 ≠ x11 := pull A r5.2.1 r11.2.2.1 k5_10
    have k4_12 : x4 ≠ x12 := pull B r4.2.2.1 r12.2.2.1 k3_11
    have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
    have k5_8 : x5 ≠ x8 := pull A r5.2.2.1 r9.2.1 k4_9
    have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
    have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
    have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
    have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
    have k6_11 : x6 ≠ x11 := pull A r7.2.1 r11.2.2.1 k7_10
    have k6_12 : x6 ≠ x12 := pull B r6.2.2.1 r12.2.2.1 k5_11
    have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
    have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
    have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
    have k8_12 : x8 ≠ x12 := pull B r8.2.2.1 r12.2.2.1 k7_11
    have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
    have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k2_11
    have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
    have k2_12 : x2 ≠ x12 := Ne.symm (pull B r12.2.2.1 r10.2.2.1 (Ne.symm k9_11))
    have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
    have k5_12 : x5 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.1 (Ne.symm k6_11))
    have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k8_11))
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
    exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
           ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
           ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
           ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
           ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
           ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
           ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
           ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
           ⟨k8_9,k8_10,k8_11,k8_12⟩,
           ⟨k9_10,k9_11,k9_12⟩,
           ⟨k10_11,k10_12⟩,
           k11_12⟩
  obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
  obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
  have close : x12 = x2 := by
    apply Classical.byContradiction
    intro ne
    exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
    have k0_1 : a ≠ b := neq
    have k0_2 : a ≠ x2 := Ne.symm (p2)
    have k1_2 : b ≠ x2 := Ne.symm (q2)
    have k0_3 : a ≠ x3 := Ne.symm (p3)
    have k1_3 : b ≠ x3 := Ne.symm (q3)
    have k0_4 : a ≠ x4 := Ne.symm (p4)
    have k1_4 : b ≠ x4 := Ne.symm (q4)
    have k0_5 : a ≠ x5 := Ne.symm (p5)
    have k1_5 : b ≠ x5 := Ne.symm (q5)
    have k0_6 : a ≠ x6 := Ne.symm (p6)
    have k1_6 : b ≠ x6 := Ne.symm (q6)
    have k0_7 : a ≠ x7 := Ne.symm (p7)
    have k1_7 : b ≠ x7 := Ne.symm (q7)
    have k0_8 : a ≠ x8 := Ne.symm (p8)
    have k1_8 : b ≠ x8 := Ne.symm (q8)
    have k0_9 : a ≠ x9 := Ne.symm (p9)
    have k1_9 : b ≠ x9 := Ne.symm (q9)
    have k0_10 : a ≠ x10 := Ne.symm (p10)
    have k1_10 : b ≠ x10 := Ne.symm (q10)
    have k0_11 : a ≠ x11 := Ne.symm (p11)
    have k1_11 : b ≠ x11 := Ne.symm (q11)
    have k0_12 : a ≠ x12 := Ne.symm (p12)
    have k1_12 : b ≠ x12 := Ne.symm (q12)
    have k2_6 : x2 ≠ x6 := Ne.symm (e6)
    have k2_8 : x2 ≠ x8 := Ne.symm (e8)
    have k2_10 : x2 ≠ x10 := Ne.symm (e10)
    have k2_12 : x2 ≠ x12 := Ne.symm (ne)
    have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
    have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
    have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
    have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
    have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
    have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
    have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
    have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
    have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
    have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
    have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
    have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
    have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
    have k3_6 : x3 ≠ x6 := pull B r4.2.1 r6.2.2.1 k4_5
    have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
    have k3_9 : x3 ≠ x9 := pull A r3.2.2.1 r9.2.2.1 k2_8
    have k3_11 : x3 ≠ x11 := pull A r3.2.2.1 r11.2.2.1 k2_10
    have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
    have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
    have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
    have k4_10 : x4 ≠ x10 := pull B r4.2.2.1 r10.2.2.1 k3_9
    have k4_12 : x4 ≠ x12 := pull B r4.2.2.1 r12.2.2.1 k3_11
    have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
    have k5_8 : x5 ≠ x8 := pull B r6.2.1 r8.2.2.1 k6_7
    have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
    have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
    have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
    have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
    have k6_10 : x6 ≠ x10 := pull B r6.2.2.1 r10.2.2.1 k5_9
    have k6_12 : x6 ≠ x12 := pull B r6.2.2.1 r12.2.2.1 k5_11
    have k2_7 : x2 ≠ x7 := Ne.symm (pull A r7.2.2.1 r3.2.1 (Ne.symm k3_6))
    have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
    have k7_10 : x7 ≠ x10 := pull B r8.2.1 r10.2.2.1 k8_9
    have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
    have k3_8 : x3 ≠ x8 := Ne.symm (pull B r8.2.2.1 r4.2.1 (Ne.symm k4_7))
    have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
    have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
    have k8_12 : x8 ≠ x12 := pull B r8.2.2.1 r12.2.2.1 k7_11
    have k2_9 : x2 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.1 (Ne.symm k3_8))
    have k4_9 : x4 ≠ x9 := Ne.symm (pull A r9.2.2.1 r5.2.1 (Ne.symm k5_8))
    have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
    have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k10_11
    have k3_10 : x3 ≠ x10 := Ne.symm (pull B r10.2.2.1 r4.2.1 (Ne.symm k4_9))
    have k5_10 : x5 ≠ x10 := Ne.symm (pull B r10.2.2.1 r6.2.1 (Ne.symm k6_9))
    have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
    have k2_11 : x2 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.1 (Ne.symm k3_10))
    have k4_11 : x4 ≠ x11 := Ne.symm (pull A r11.2.2.1 r5.2.1 (Ne.symm k5_10))
    have k6_11 : x6 ≠ x11 := Ne.symm (pull A r11.2.2.1 r7.2.1 (Ne.symm k7_10))
    have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
    have k5_12 : x5 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.1 (Ne.symm k6_11))
    have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k8_11))
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
    exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
           ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
           ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
           ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
           ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
           ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
           ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
           ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
           ⟨k8_9,k8_10,k8_11,k8_12⟩,
           ⟨k9_10,k9_11,k9_12⟩,
           ⟨k10_11,k10_12⟩,
           k11_12⟩
  subst x12
  apply finish a b x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  · have k0_1 : a ≠ b := neq
    have k0_2 : a ≠ x2 := Ne.symm (p2)
    have k1_2 : b ≠ x2 := Ne.symm (q2)
    have k0_3 : a ≠ x3 := Ne.symm (p3)
    have k1_3 : b ≠ x3 := Ne.symm (q3)
    have k0_4 : a ≠ x4 := Ne.symm (p4)
    have k1_4 : b ≠ x4 := Ne.symm (q4)
    have k0_5 : a ≠ x5 := Ne.symm (p5)
    have k1_5 : b ≠ x5 := Ne.symm (q5)
    have k0_6 : a ≠ x6 := Ne.symm (p6)
    have k1_6 : b ≠ x6 := Ne.symm (q6)
    have k0_7 : a ≠ x7 := Ne.symm (p7)
    have k1_7 : b ≠ x7 := Ne.symm (q7)
    have k0_8 : a ≠ x8 := Ne.symm (p8)
    have k1_8 : b ≠ x8 := Ne.symm (q8)
    have k0_9 : a ≠ x9 := Ne.symm (p9)
    have k1_9 : b ≠ x9 := Ne.symm (q9)
    have k0_10 : a ≠ x10 := Ne.symm (p10)
    have k1_10 : b ≠ x10 := Ne.symm (q10)
    have k0_11 : a ≠ x11 := Ne.symm (p11)
    have k1_11 : b ≠ x11 := Ne.symm (q11)
    have k2_6 : x2 ≠ x6 := Ne.symm (e6)
    have k2_8 : x2 ≠ x8 := Ne.symm (e8)
    have k2_10 : x2 ≠ x10 := Ne.symm (e10)
    have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
    have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
    have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
    have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
    have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
    have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
    have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
    have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
    have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
    have k2_11 : x2 ≠ x11 := r12.1
    have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
    have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
    have k2_9 : x2 ≠ x9 := pull B r12.2.2.1 r10.2.1 (Ne.symm k10_11)
    have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
    have k3_6 : x3 ≠ x6 := pull B r4.2.1 r6.2.2.1 k4_5
    have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
    have k3_8 : x3 ≠ x8 := pull A r3.2.2.1 r9.2.1 k2_9
    have k3_9 : x3 ≠ x9 := pull A r3.2.2.1 r9.2.2.1 k2_8
    have k3_10 : x3 ≠ x10 := pull A r3.2.2.1 r11.2.1 k2_11
    have k3_11 : x3 ≠ x11 := clash A r3.2.2.1 r12.2.2.2.1
    have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
    have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
    have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
    have k4_9 : x4 ≠ x9 := pull B r4.2.2.1 r10.2.1 k3_10
    have k4_10 : x4 ≠ x10 := pull B r4.2.2.1 r10.2.2.1 k3_9
    have k4_11 : x4 ≠ x11 := pull B r4.2.2.1 r12.2.1 (Ne.symm k2_3)
    have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
    have k5_8 : x5 ≠ x8 := pull A r5.2.2.1 r9.2.1 k4_9
    have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
    have k5_10 : x5 ≠ x10 := pull A r5.2.2.1 r11.2.1 k4_11
    have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
    have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
    have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
    have k6_10 : x6 ≠ x10 := pull B r6.2.2.1 r10.2.2.1 k5_9
    have k6_11 : x6 ≠ x11 := pull B r6.2.2.1 r12.2.1 (Ne.symm k2_5)
    have k2_7 : x2 ≠ x7 := Ne.symm (pull A r7.2.2.1 r3.2.1 (Ne.symm k3_6))
    have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
    have k7_10 : x7 ≠ x10 := pull A r7.2.2.1 r11.2.1 k6_11
    have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
    have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
    have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
    have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
    exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11⟩,
           ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11⟩,
           ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11⟩,
           ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11⟩,
           ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11⟩,
           ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11⟩,
           ⟨k6_7,k6_8,k6_9,k6_10,k6_11⟩,
           ⟨k7_8,k7_9,k7_10,k7_11⟩,
           ⟨k8_9,k8_10,k8_11⟩,
           ⟨k9_10,k9_11⟩,
           k10_11⟩
  · exact t2_3
  · exact t4_5
  · exact t6_7
  · exact t8_9
  · exact t10_11
  · exact t3_4
  · exact t7_8
  · exact t9_10
  · exact Or.inl ⟨t5_6, t11_12⟩

#print axioms normalize
end Orchard

