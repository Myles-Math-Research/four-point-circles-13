/- SPDX-License-Identifier: MIT
  Exact census for the ellipse, independent of any universal upper bound. -/
import searchLift
import exactIsolate

namespace Circles.Ellipse
open Lean.Grind Circles.Space

def toQuad (q : Block (Fin 13)) : Quad := ⟨q.1,q.2.1,q.2.2.1,q.2.2.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witness_table :
    ((rows 13).map toQuad).filter (fun q => decide (q.a+q.b+q.c+q.d=0)) = zeroQuads := by
  decide +kernel

theorem witness_complete (q : Quad) (h : q.good) : ∃ j, witness j = q := by
  have hmem : q ∈ zeroQuads := by
    rw [← witness_table, List.mem_filter, List.mem_map]
    exact ⟨⟨(q.a,q.b,q.c,q.d), (rows_mem _).mpr h.2, rfl⟩, decide_eq_true h.1⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hmem
  exact ⟨j,hj⟩

variable {K : Type} [Field K] [IsCharP K 0]

/-- The fourth label completing a triple may coincide with one of its
    members. The polynomial factorization still gives the exact support. -/
theorem forced_incidence (an : Aniso K) (r : Seed K) (q : Quad)
    (h : q.a + q.b + q.c + q.d = 0) (i : Fin 13) :
    @On K (coord an) (p r i) (quadCircle r q) ↔ q.has i := by
  have hzero : ∀ p : Point K, ∀ c : Circle K, @On K (coord an) p c ↔ residual p c = 0 := by
    intro p c
    exact (show ∀ x y : K, x = y ↔ x-y = 0 by grind)
      ((p.1-c.center.1)*(p.1-c.center.1) + (p.2-c.center.2)*(p.2-c.center.2)) c.rsq
  have hf : residual (p r i) (quadCircle r q) =
      -48 * det (axis r i) (axis r q.a) * det (axis r i) (axis r q.b) *
        det (axis r i) (axis r q.c) * det (axis r i) (axis r q.d) := by
    apply factor
    · rw [← axis_add, ← axis_add, ← axis_add, h, axis_zero]
    · exact pw_unit r _
  rw [hzero,hf]
  unfold Quad.has
  rw [← det_zero r i q.a, ← det_zero r i q.b, ← det_zero r i q.c, ← det_zero r i q.d]
  grind

theorem from_four (an : Aniso K) (r : Seed K) (c : Circle K)
    {q : Quad} (ho : q.a < q.b ∧ q.b < q.c ∧ q.c < q.d)
    (ht : ∀ i, q.has i → @On K (coord an) (p r i) c) :
    q.good ∧ c = quadCircle r q := by
  let t : Quad := ⟨q.a,q.b,q.c,-(q.a+q.b+q.c)⟩
  have hz : t.a + t.b + t.c + t.d = 0 := by
    simp only [t]
    grind
  have eq : c = quadCircle r t := by
    have hnt := paraboloid_noLines an (p_inj r) q.a q.b q.c
      (show distinct3 q.a q.b q.c by unfold distinct3; omega)
    have hu (i : Fin 13) (h : q.has i) :=
      (on_eqn an _ _).mp (ht i h)
    have hv (i : Fin 13) (h : t.has i) :=
      (on_eqn an _ _).mp ((forced_incidence an r t hz i).mpr h)
    apply from_eqn an
    exact coincidence hnt rfl rfl
      (hu _ (Or.inl rfl)) (hu _ (Or.inr (Or.inl rfl))) (hu _ (Or.inr (Or.inr (Or.inl rfl))))
      (hv _ (Or.inl rfl)) (hv _ (Or.inr (Or.inl rfl))) (hv _ (Or.inr (Or.inr (Or.inl rfl))))
  have hd : t.has q.d := by
    apply (forced_incidence an r t hz _).mp
    rw [← eq]
    exact ht _ (Or.inr (Or.inr (Or.inr rfl)))
  have he : q.d = t.d := by
    change q.d = q.a ∨ q.d = q.b ∨ q.d = q.c ∨ q.d = t.d at hd
    omega
  have e : q = t := by
    exact (show ∀ q : Quad, ∀ d, q.d = d → q = ⟨q.a,q.b,q.c,d⟩ from by
      intro q d h; rw [← h]) q t.d he
  rw [← e] at hz eq
  exact ⟨⟨hz,ho⟩,eq⟩

/-- Any four-point circle is one of the 55 listed circles, and conversely. -/
theorem all_circles (an : Aniso K) (r : Seed K) (c : Circle K) :
    count (fun i => @On K (coord an) (p r i) c) = 4 ↔
      ∃ j : Fin 55, c = quadCircle r (witness j) := by
  constructor
  · intro h
    obtain ⟨rowID,hh⟩ := names_exists an h
    obtain ⟨hg,he⟩ := from_four an r c (q:=toQuad (row rowID)) (row_ordered rowID)
      (fun i hi => (hh i).mpr hi)
    obtain ⟨j,hj⟩ := witness_complete _ hg
    exact ⟨j, by rw [hj,he]⟩
  · rintro ⟨j,rfl⟩
    exact (count_eq (on_iff an r _ (witness_good j))).trans (Quad.four (witness_good j))


theorem exact_ellipse [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] (hc : Complete K) :
    ∃ (x : Fin 13 → Point K) (C : Fin 55 → Circle K),
      @Valid K (coord aniso) 13 55 x C ∧
      ∀ d, count (fun i => @On K (coord aniso) (x i) d) = 4 ↔ ∃ j, d = C j := by
  obtain ⟨r,_,_,hv⟩ := isolated_witness hc
  exact ⟨p r,fun j => quadCircle r (witness j),hv,all_circles aniso r⟩

#print axioms exact_ellipse
#print axioms witness_table
#print axioms from_four
#print axioms all_circles
end Circles.Ellipse
