/- SPDX-License-Identifier: MIT -/
import searchAnchors
import searchSpan

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

variable {K : Type} [Field K] {P Q : Idx → Vec K} {i j : Idx}
    {pr : Vec K → Triple K} {f : Idx → Idx}

theorem back (h : NormalizedPair P i j) (hf : LabelMap f) (hd : det_map Q P f) :
    noLines Q := by
  intro u v w ht
  have e : distinct3 (f u) (f v) (f w) := by
    simp only [distinct3,Ne,hf.eq]
    exact ht
  obtain ⟨z,hz⟩ := nonzero_extension h.lines h.highA e
  obtain ⟨x,rfl⟩ := hf.onto z
  exact (noThree_iff _ _ _).mpr ⟨Q x,fun bad => hz ((hd _ _ _ _).mp bad)⟩

theorem Marked.occupied (A : Marked P i j pr) {u v w : V}
    (ht : distinct3 u v w) (h : A.m.occupied u v w = true) :
    d3 (pr (P (A.labels.index u))) (pr (P (A.labels.index v))) (pr (P (A.labels.index w))) = 0 := by
  have e : change (fun x => pr (P (A.labels.index x))) A.pt A.mat :=
    ⟨A.mat_ne,fun x => ⟨_,A.scale_ne x,A.image x⟩⟩
  apply (e.same_lines u v w).mp
  apply (A.allowed.2 u v w ht).mpr
  simp only [Model.occupied,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at h
  rcases h with h|h
  · left
    unfold sort3 at h
    unfold _root_.Orchard.Appears
    split at h <;> split at h <;> first | grind | split at h <;> grind
  · exact Or.inr ⟨h.1.1,h.1.2,h.2⟩

theorem outside_det (h : noLines Q) {q : Block Idx} (hq : exactRow Q q)
    {u v w z : Idx} (ht : distinct3 u v w)
    (hu : member u q) (hv : member v q) (hw : member w q) (hz : ¬member z q) :
    d4 (Q u) (Q v) (Q w) (Q z) ≠ 0 := by
  obtain ⟨n,hn,he⟩ := hq
  change ∀ k, dot4 n (Q k) = 0 ↔ member k q at he
  have p := plane_iff (h _ _ _ ht) hn ((he _).mpr hu) ((he _).mpr hv) ((he _).mpr hw) (Q z)
  exact fun eq => hz ((he z).mp (p.mpr eq))

theorem down_spec (x : Idx) (h : x ≠ 12) : (down x).castSucc = x := by
  revert x
  decide +kernel

theorem avoid_true {z : Idx} {q : Block Idx} (h : ¬member z q) : avoid z q = true := by
  simp only [avoid,bne_iff_ne,Bool.and_eq_true]
  unfold member at h
  grind

variable (T : Twins P i j)

theorem Twins.allowed_triple (h : NormalizedPair P i j) (hq : noLines Q)
    (ho : f 12 = i) (hl : ∀ u : V, f u.castSucc = T.left.labels.index u)
    (hd : det_map Q P f) {q : Block Idx} (he : exactRow Q q)
    (h₀ : ¬member 12 q) (h₁ : ¬member T.left.root.castSucc q)
    {u v w : Idx} (ht : distinct3 u v w)
    (hu : member u q) (hv : member v q) (hw : member w q) :
    forbidden T.left.m T.right.m T.sync (down u) (down v) (down w) = false := by
  have inv (x : Idx) (hx : member x q) : (down x).castSucc = x :=
    down_spec x (fun g => h₀ (g ▸ hx))
  have e (x : Idx) (hx : member x q) : T.left.labels.index (down x) = f x :=
    (hl _).symm.trans (congrArg f (inv _ hx))
  have g (x : Idx) (hx : member x q) : T.right.labels.index (T.sync (down x)) = f x := by
    refine (T.agree _ ?_).trans (e _ hx)
    intro eq
    have a := inv _ hx
    rw [eq] at a
    exact h₁ (a.symm ▸ hx)
  have u₀ := inv _ hu
  have v₀ := inv _ hv
  have w₀ := inv _ hw
  have tr : distinct3 (down u) (down v) (down w) := by
    unfold distinct3 at ht ⊢
    grind
  have trs : distinct3 (T.sync (down u)) (T.sync (down v)) (T.sync (down w)) := by
    simp only [distinct3,Ne,T.inj.eq_iff]
    exact tr
  apply Bool.eq_false_iff.mpr
  intro z
  rcases (Bool.or_eq_true _ _).mp z with a|b
  · have p := T.left.occupied tr a
    rw [e _ hu,e _ hv,e _ hw] at p
    apply outside_det hq he ht hu hv hw h₀
    rw [hd,ho,h.centerA,d4_a]
    exact p
  · have p := T.right.occupied trs b
    rw [g _ hu,g _ hv,g _ hw] at p
    apply outside_det hq he ht hu hv hw h₁
    rw [hd,hl,T.left.opposite,h.centerB,d4_b]
    rw [p]
    grind


theorem Twins.allowed (h : NormalizedPair P i j) (hq : noLines Q)
    (ho : f 12 = i) (hl : ∀ u : V, f u.castSucc = T.left.labels.index u)
    (hd : det_map Q P f) (q : Block Idx) (ord : ordered q)
    (h₀ : ¬member 12 q) (h₁ : ¬member T.left.root.castSucc q)
    (he : exactRow Q q) : remain T.left.m T.right.m T.left.root T.sync q = true := by
  have avoid₀ := avoid_true h₀
  have avoid₁ := avoid_true h₁
  have ht := ordered_distinct ord
  have hm : ∀ {u v w}, distinct3 u v w → member u q → member v q → member w q →
      forbidden T.left.m T.right.m T.sync (down u) (down v) (down w) = false :=
    fun {u v w} => T.allowed_triple h hq ho hl hd he h₀ h₁ (u:=u) (v:=v) (w:=w)
  have m₁ : member q.1 q := Or.inl rfl
  have m₂ : member q.2.1 q := Or.inr (Or.inl rfl)
  have m₃ : member q.2.2.1 q := Or.inr (Or.inr (Or.inl rfl))
  have m₄ : member q.2.2.2 q := Or.inr (Or.inr (Or.inr rfl))
  have a := hm ht.1 m₁ m₂ m₃
  have b := hm ⟨ht.1.1,ht.2.1.symm,ht.2.2.1.symm⟩ m₁ m₂ m₄
  have c := hm ⟨ht.1.2.1,ht.2.1.symm,ht.2.2.2.symm⟩ m₁ m₃ m₄
  have d := hm ⟨ht.1.2.2,ht.2.2.1.symm,ht.2.2.2.symm⟩ m₂ m₃ m₄
  simp only [remain,avoid₀,avoid₁,a,b,c,d,Bool.not_false,Bool.and_self]

theorem Twins.tail_count (h : NormalizedPair P i j) (hf : LabelMap f)
    (ho : f 12 = i) (hl : ∀ u : V, f u.castSucc = T.left.labels.index u)
    (hd : det_map Q P f) {n : Nat}
    (cnt : count (fun r => remain T.left.m T.right.m T.left.root T.sync (row r) = true ∧
      Events.single near (fun s => zeroRow Q (row s)) r) ≤ n) :
    planes Q + T.left.m.joint T.left.root ≤ T.left.m.level + T.right.m.level + n := by
  have hq := back h hf hd
  have v := (relabel hf hq h.lines hd).2
  have b := union_count hq 12 T.left.root.castSucc
    (fun q => remain T.left.m T.right.m T.left.root T.sync q = true) n
    (T.allowed h hq ho hl hd) cnt
  rw [through_map hf h.lines hq hd,v 12,v T.left.root.castSucc,ho,hl,T.left.opposite,
    T.left.joint h,T.left.level,T.right.level] at b
  exact b

theorem Twins.tail_bound (h : NormalizedPair P i j) (hf : LabelMap f)
    (ho : f 12 = i) (hl : ∀ u : V, f u.castSucc = T.left.labels.index u)
    (hd : det_map Q P f) (B : List (List (Block Idx)))
    (cover : ∀ q, ordered q → remain T.left.m T.right.m T.left.root T.sync q = true →
      zeroRow Q q → ∃ L ∈ B, q ∈ L)
    (sep : ∀ L ∈ B, L.Pairwise (Buckets.apart Q)) :
    planes Q + T.left.m.joint T.left.root ≤ T.left.m.level + T.right.m.level + B.length := by
  have cnt := Buckets.bound Q (fun q => remain T.left.m T.right.m T.left.root T.sync q = true) B cover sep
  exact T.tail_count h hf ho hl hd (n := B.length) cnt

#print axioms back
#print axioms Twins.allowed_triple
#print axioms Twins.tail_count
#print axioms Twins.tail_bound
end Circles.Space.Retained

