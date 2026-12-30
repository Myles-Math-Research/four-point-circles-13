import EllipseIndex
import CirclesCount

namespace Circles

/-- The following concrete list was obtained by enumerating increasing
    quadruples of residues with zero sum. Only its checked properties below
    are used, including distinctness. No claim of exhaustiveness is needed. -/
def zeroQuads : List Quad := [
  ⟨0, 1, 2, 10⟩,
  ⟨0, 1, 3, 9⟩,
  ⟨0, 1, 4, 8⟩,
  ⟨0, 1, 5, 7⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 4, 7⟩,
  ⟨0, 2, 5, 6⟩,
  ⟨0, 3, 4, 6⟩,
  ⟨0, 3, 11, 12⟩,
  ⟨0, 4, 10, 12⟩,
  ⟨0, 5, 9, 12⟩,
  ⟨0, 5, 10, 11⟩,
  ⟨0, 6, 8, 12⟩,
  ⟨0, 6, 9, 11⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 9, 10⟩,
  ⟨1, 2, 3, 7⟩,
  ⟨1, 2, 4, 6⟩,
  ⟨1, 2, 11, 12⟩,
  ⟨1, 3, 4, 5⟩,
  ⟨1, 3, 10, 12⟩,
  ⟨1, 4, 9, 12⟩,
  ⟨1, 4, 10, 11⟩,
  ⟨1, 5, 8, 12⟩,
  ⟨1, 5, 9, 11⟩,
  ⟨1, 6, 7, 12⟩,
  ⟨1, 6, 8, 11⟩,
  ⟨1, 6, 9, 10⟩,
  ⟨1, 7, 8, 10⟩,
  ⟨2, 3, 9, 12⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 4, 8, 12⟩,
  ⟨2, 4, 9, 11⟩,
  ⟨2, 5, 7, 12⟩,
  ⟨2, 5, 8, 11⟩,
  ⟨2, 5, 9, 10⟩,
  ⟨2, 6, 7, 11⟩,
  ⟨2, 6, 8, 10⟩,
  ⟨2, 7, 8, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 8, 11⟩,
  ⟨3, 4, 9, 10⟩,
  ⟨3, 5, 6, 12⟩,
  ⟨3, 5, 7, 11⟩,
  ⟨3, 5, 8, 10⟩,
  ⟨3, 6, 7, 10⟩,
  ⟨3, 6, 8, 9⟩,
  ⟨4, 5, 6, 11⟩,
  ⟨4, 5, 7, 10⟩,
  ⟨4, 5, 8, 9⟩,
  ⟨4, 6, 7, 9⟩,
  ⟨5, 6, 7, 8⟩,
  ⟨6, 10, 11, 12⟩,
  ⟨7, 9, 11, 12⟩,
  ⟨8, 9, 10, 12⟩]

def witness (j : Fin 55) : Quad := zeroQuads.get ⟨j.val, j.isLt⟩

theorem witness_good : ∀ j, (witness j).good := by decide +kernel

def Quad.key (q : Quad) : Nat := ((q.a.val * 13 + q.b.val) * 13 + q.c.val) * 13 + q.d.val

theorem witness_step : ∀ j : Fin 54, (witness j.castSucc).key < (witness j.succ).key := by
  decide +kernel

theorem witness_lt (i j : Fin 55) (h : i < j) : (witness i).key < (witness j).key := by
  obtain ⟨n, hn⟩ := j
  change i.val < n at h
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep := witness_step ⟨n, by omega⟩
    change (witness ⟨n, by omega⟩).key < (witness ⟨n+1, hn⟩).key at hstep
    by_cases eq : i = ⟨n, by omega⟩
    · rw [eq]
      exact hstep
    · have he : i.val ≠ n := fun e => eq (Fin.ext e)
      exact Nat.lt_trans (ih (by omega) (by omega)) hstep

theorem witness_distinct : Distinct witness := by
  intro i j h
  have hn : ¬ i < j := fun e => (Nat.ne_of_lt (witness_lt i j e)) (congrArg Quad.key h)
  have hm : ¬ j < i := fun e => (Nat.ne_of_lt (witness_lt j i e)) (congrArg Quad.key h.symm)
  omega

theorem Quad.four {q : Quad} (g : q.good) : count q.has = 4 := by
  obtain ⟨-,ab,bc,cd⟩ := g
  have add : ∀ i : Fin 13, bit (q.has i) =
      bit (i = q.a) + bit (i = q.b) + bit (i = q.c) + bit (i = q.d) := by
    intro i
    unfold Quad.has
    by_cases ha : i = q.a
    · rw [bit_yes (Or.inl ha), bit_yes ha, bit_no (p := i = q.b) (by omega),
          bit_no (p := i = q.c) (by omega), bit_no (p := i = q.d) (by omega)]
    by_cases hb : i = q.b
    · rw [bit_yes (Or.inr (Or.inl hb)), bit_no ha, bit_yes hb,
          bit_no (p := i = q.c) (by omega), bit_no (p := i = q.d) (by omega)]
    by_cases hc : i = q.c
    · rw [bit_yes (Or.inr (Or.inr (Or.inl hc))), bit_no ha, bit_no hb,
          bit_yes hc, bit_no (p := i = q.d) (by omega)]
    by_cases hd : i = q.d
    · rw [bit_yes (Or.inr (Or.inr (Or.inr hd))), bit_no ha, bit_no hb, bit_no hc, bit_yes hd]
    · rw [bit_no (p := i = q.a ∨ i = q.b ∨ i = q.c ∨ i = q.d) (by omega),
          bit_no ha, bit_no hb, bit_no hc, bit_no hd]
  unfold count
  rw [sum_eq add, sum_add, sum_add, sum_add]
  change count (fun i => i = q.a) + count (fun i => i = q.b) +
    count (fun i => i = q.c) + count (fun i => i = q.d) = 4
  rw [count_one, count_one, count_one, count_one]

theorem Quad.ext_has {q r : Quad} (gq : q.good) (gr : r.good)
    (h : ∀ i, q.has i ↔ r.has i) : q = r := by
  obtain ⟨-,ab,bc,cd⟩ := gq
  obtain ⟨-,ef,fg,gh⟩ := gr
  have ha := (h q.a).mp (Or.inl rfl)
  have hb := (h q.b).mp (Or.inr (Or.inl rfl))
  have hc := (h q.c).mp (Or.inr (Or.inr (Or.inl rfl)))
  have hd := (h q.d).mp (Or.inr (Or.inr (Or.inr rfl)))
  have he := (h r.a).mpr (Or.inl rfl)
  have hf := (h r.b).mpr (Or.inr (Or.inl rfl))
  have hg := (h r.c).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hh := (h r.d).mpr (Or.inr (Or.inr (Or.inr rfl)))
  unfold Quad.has at ha hb hc hd he hf hg hh
  have a : q.a = r.a := by clear hb hc hd hf hg hh; omega
  have b : q.b = r.b := by clear ha hc hd he hg hh; omega
  have c : q.c = r.c := by clear ha hb hd he hf hh; omega
  have d : q.d = r.d := by clear ha hb hc he hf hg; omega
  cases q; cases r; simp_all only

theorem ellipse_lower {K : Type} [Coord K] (p : Fin 13 → Point K) (qCircle : Quad → Circle K)
    (hp : Distinct p) (hr : ∀ q, q.good → (qCircle q).rsq ≠ 0)
    (hon : ∀ q, q.good → ∀ i, On (p i) (qCircle q) ↔ q.has i) : Lower K 55 := by
  refine ⟨p, fun j => qCircle (witness j), hp, ?_, ?_⟩
  · intro j k eq
    apply witness_distinct
    apply Quad.ext_has (witness_good j) (witness_good k)
    intro i
    change qCircle (witness j) = qCircle (witness k) at eq
    rw [← hon (witness j) (witness_good j), ← hon (witness k) (witness_good k), eq]
  · intro j
    exact ⟨hr _ (witness_good j), (count_eq (hon _ (witness_good j))).trans
      (Quad.four (witness_good j))⟩

#print axioms witness_good
#print axioms witness_distinct
#print axioms ellipse_lower
end Circles
