import CirclesPencil
import orchardClassified

/- Converting arbitrary real coordinates to the finite packing convention.
   This module targets Lean 4.36, which supplies List.finRange in core. -/
namespace Circles.Orientation
open Coord Inversion Classify.Twelve
variable {K : Type} [Coord K] {n m : Nat}

theorem line_det_iff {a b N : Point K} (h : a ≠ b) (ha : dot a N = 1) (hb : dot b N = 1)
    (z : Point K) : _root_.Orchard.det a b z = 0 ↔ dot z N = 1 := by
  let δ := a.1 * b.2 - b.1 * a.2
  have h₂ : δ * N.2 = a.1 - b.1 := cross_mul ha hb
  have h₁ : δ * N.1 = b.2 - a.2 := by
    unfold dot at ha hb
    rw [add_comm] at ha hb
    have v := cross_mul hb ha
    rw [mul_comm b.2 a.1, mul_comm a.2 b.1] at v
    exact v
  have hd : δ ≠ 0 := by
    intro he
    rw [he,zero_mul] at h₁ h₂
    exact h (Prod.ext ((sub_eq_zero_iff _ _).mp h₂.symm) ((sub_eq_zero_iff _ _).mp h₁.symm).symm)
  let w := diff z a
  have hv : (b.1-a.1) * w.2 + δ * dot w N = (b.2-a.2) * w.1 := by
    rw [dot_comm]
    unfold dot
    rw [mul_add, ← mul_assoc, ← mul_assoc δ N.2, h₁, h₂,
        add_comm ((b.2-a.2)*w.1), ← add_assoc, ← add_mul, sub_sub_chain, sub_self,
        zero_mul, zero_add]
  change (b.1-a.1) * w.2 - (b.2-a.2) * w.1 = 0 ↔ _
  rw [sub_eq_zero_iff, ← hv]
  have he : dot w N = dot z N - 1 := by rw [show w = diff z a from rfl, Lift.dot_sub, ha]
  constructor
  · intro e
    have hz := add_cancel_left ((add_zero _).trans e)
    have hs := cancel_left hd (hz.symm.trans (mul_zero _).symm)
    exact (sub_eq_zero_iff _ _).mp (he.symm.trans hs)
  · intro e
    rw [he, e, sub_self, mul_zero, add_zero]

noncomputable def test (p : Prop) : Bool := @decide p (Classical.propDecidable p)
theorem test_iff (p : Prop) : test p = true ↔ p := by
  unfold test; exact @decide_eq_true_iff p (Classical.propDecidable p)

noncomputable def indices (p : Fin n → Prop) : List (Fin n) :=
  (List.finRange n).filter (fun i => test (p i))

theorem mem_indices {p : Fin n → Prop} {i : Fin n} : i ∈ indices p ↔ p i := by
  simp [indices,List.mem_finRange,test_iff]

theorem nodup_indices (p : Fin n → Prop) : (indices p).Nodup :=
  (List.nodup_finRange n).filter _

theorem indices_count (p : Fin n → Prop) : (indices p).length = count p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : count p = bit (p 0) + count (fun i => p i.succ) := rfl
    rw [h, ← ih]
    unfold indices
    rw [List.finRange_succ, List.filter_cons, List.filter_map]
    by_cases e : p 0
    · rw [ite_eq_left ((test_iff _).mpr e), List.length_cons, List.length_map, bit_yes e, Nat.add_comm]
      rfl
    · rw [ite_eq_right (fun ht => e ((test_iff _).mp ht)), List.length_map, bit_no e, Nat.zero_add]
      rfl

/-- Labels are a bijection to exactly the selected twelve points. -/
structure Label (p : Fin n → Prop) where
  index : V → Fin n
  inj : Distinct index
  mem : ∀ i, p (index i)
  onto : ∀ a, p a → ∃ i, index i = a

theorem label_exists {p : Fin n → Prop} (hp : count p = 12) : Nonempty (Label p) := by
  have h := (indices_count p).trans hp
  let f (i : V) := (indices p).get (i.cast h.symm)
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i j he
    unfold f at he
    rw [List.get_eq_getElem, List.get_eq_getElem, List.Nodup.getElem_inj (nodup_indices p)] at he
    exact Fin.ext he
  · intro i
    exact mem_indices.mp (List.get_mem _ _)
  · intro a ha
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (mem_indices.mpr ha)
    exact ⟨i.cast h, hi⟩

theorem Label.count_reindex {p : Fin n → Prop} (e : Label p) (r : Fin n → Prop) :
    count (fun i => r (e.index i)) = count (fun a => p a ∧ r a) := by
  let L := indices (fun i => r (e.index i))
  have hn : (L.map e.index).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} hne he => hne (e.inj i j he))
      (nodup_indices _))
  have h : (L.map e.index).Perm (indices (fun a => p a ∧ r a)) := by
    apply (List.perm_ext_iff_of_nodup hn (nodup_indices _)).mpr
    intro a
    rw [List.mem_map, mem_indices]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨e.mem i,(mem_indices (p := fun i => r (e.index i))).mp hi⟩
    · rintro ⟨hp,hr⟩
      obtain ⟨i,rfl⟩ := e.onto _ hp
      exact ⟨i,mem_indices.mpr hr,rfl⟩
  have hh := h.length_eq
  rw [List.length_map] at hh
  exact (indices_count _).symm.trans (hh.trans (indices_count _))

def marked (t : Triple) (i : V) := i = t.1 ∨ i = t.2.1 ∨ i = t.2.2

theorem triple_exists (r : V → Prop) (h : count r = 3) :
    ∃ t : Triple, t ∈ blocks ∧ ∀ i, r i ↔ marked t i := by
  have hl := (indices_count r).trans h
  have hp : (indices r).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have ht : ∃ a b c, indices r = [a,b,c] := by
    generalize indices r = L at hl ⊢
    cases L with
    | nil => simp at hl
    | cons a as =>
      cases as with
      | nil => simp at hl
      | cons b bs =>
        cases bs with
        | nil => simp at hl
        | cons c cs =>
          cases cs with
          | nil => exact ⟨a,b,c,rfl⟩
          | cons => simp at hl
  obtain ⟨a,b,c,he⟩ := ht
  rw [he] at hp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
  refine ⟨(a,b,c), (mem_blocks _ _ _).mpr ⟨hp.1 b (Or.inl rfl), hp.2.1 c rfl⟩,?_⟩
  intro i
  rw [← mem_indices (p := r) (i := i), he]
  simp [marked]

end Circles.Orientation

namespace Circles.Orientation
open Classify.Twelve
variable {K : Type} [Coord K] {n m : Nat}

theorem block_info {t : Triple} (ht : t ∈ blocks) :
    (sides t).Nodup ∧ ∀ e ∈ sides t, e.1 ≠ e.2 ∧ marked t e.1 ∧ marked t e.2 := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ha,hb⟩ := (mem_blocks _ _ _).mp ht
  have hab := Fin.ne_of_lt ha
  have hbc := Fin.ne_of_lt hb
  have hac := Fin.ne_of_lt (Fin.lt_trans ha hb)
  constructor
  · simp [sides,hab,hbc]
  · intro e he
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [marked,hab,hbc,hac]

theorem table {p : Fin n → Prop} {s : Fin m → Prop} {r : Fin n → Fin m → Prop}
    (sys : TripleSystem p s r) (e : Label p) :
    ∃ T : List Triple, Packing T ∧ T.length = count s ∧
      (∀ t ∈ T, ∃ j, s j ∧ ∀ i, r (e.index i) j ↔ marked t i) ∧
      (∀ j, s j → ∃ t ∈ T, ∀ i, r (e.index i) j ↔ marked t i) := by
  have ht : ∀ j, ∃ t, s j → t ∈ blocks ∧ ∀ i, r (e.index i) j ↔ marked t i := by
    intro j
    by_cases hj : s j
    · have hc := (e.count_reindex (fun i => r i j)).trans (sys.three j hj)
      obtain ⟨t,h⟩ := triple_exists _ hc
      exact ⟨t,fun _ => h⟩
    · exact ⟨(0,0,0),fun hs => False.elim (hj hs)⟩
  obtain ⟨t,ht⟩ := Classical.skolem.mp ht
  let T := (indices s).map t
  have all : T ⊆ blocks := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact (ht j (mem_indices.mp hj)).1
  refine ⟨T,⟨all,?_⟩,(List.length_map _).trans (indices_count s),?_,?_⟩
  · unfold used
    rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    refine ⟨fun a ha => (block_info (all ha)).1,?_⟩
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (nodup_indices s)
    intro j k hj hk hne E hE F hF he
    subst F
    have sj := mem_indices.mp hj
    have sk := mem_indices.mp hk
    have i₁ := (block_info (ht j sj).1).2 E hE
    have i₂ := (block_info (ht k sk).1).2 E hF
    exact hne (sys.linear (e.index E.1) (e.index E.2) j k (e.mem _) (e.mem _)
      (fun h => i₁.1 (e.inj _ _ h)) sj sk
      (((ht j sj).2 _).mpr i₁.2.1) (((ht j sj).2 _).mpr i₁.2.2)
      (((ht k sk).2 _).mpr i₂.2.1) (((ht k sk).2 _).mpr i₂.2.2))
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact ⟨j,mem_indices.mp hj,(ht j (mem_indices.mp hj)).2⟩
  · intro j hj
    exact ⟨t j,List.mem_map.mpr ⟨j,mem_indices.mpr hj,rfl⟩,(ht j hj).2⟩

/-- Any selected system of exact triples yields a packing in the concrete
    enumerator's convention, on the same set of relabelled points. -/
theorem from_lines {x : Fin n → Point K} {N : Fin m → Point K}
    {p : Fin n → Prop} {s : Fin m → Prop}
    (hp : count p = 12) (hx : UniqueOn x p) (hn : UniqueOn N s)
    (ht : ∀ j, s j → count (fun i => p i ∧ dot (x i) (N j) = 1) = 3) :
    ∃ (e : Label p) (T : List Triple), Packing T ∧ T.length = count s ∧
      Distinct (fun i => x (e.index i)) ∧ _root_.Orchard.Realizes (fun i => x (e.index i)) T := by
  obtain ⟨e⟩ := label_exists hp
  obtain ⟨T,hT,hl,hr,_⟩ := table (TripleSystem.of_lines hp hx hn ht) e
  have hd : Distinct (fun i => x (e.index i)) :=
    fun i j he => e.inj _ _ (hx _ _ (e.mem i) (e.mem j) he)
  refine ⟨e,T,hT,hl,hd,?_⟩
  intro a b c hab i
  have helper (a b c : V) (h : (a,b,c) ∈ T) :
      a ≠ b ∧ ∃ j, ∀ i, dot (x (e.index i)) (N j) = 1 ↔ i = a ∨ i = b ∨ i = c := by
    obtain ⟨j,_,hj⟩ := hr _ h
    exact ⟨Fin.ne_of_lt ((mem_blocks _ _ _).mp (hT.1 h)).1,j,hj⟩
  rcases hab with he | he
  · obtain ⟨hne,j,hj⟩ := helper a b c he
    exact (line_det_iff (fun he => hne (hd a b he)) ((hj a).mpr (Or.inl rfl))
      ((hj b).mpr (Or.inr (Or.inl rfl))) _).trans (hj i)
  · obtain ⟨hne,j,hj⟩ := helper b a c he
    apply (line_det_iff (fun he => hne (hd b a he.symm)) ((hj a).mpr (Or.inr (Or.inl rfl)))
      ((hj b).mpr (Or.inl rfl)) _).trans
    rw [hj,or_left_comm]

/-- Exclusion of the twenty-line packings. -/
def Classified20 : Prop :=
  ∀ xs, Packing xs → xs.length = 20 → _root_.Orchard.Claim xs

theorem orchard19 (sign : _root_.Orchard.Sign K) (closed : Classified20) : Circles.Orchard K 19 := by
  intro n m x p N s hp hx hn ht
  obtain ⟨e,T,pack,hL,hd,hr⟩ := from_lines hp hx hn ht
  have hu := (Classify.Twelve.leave_claim T pack).2.2.1
  have he : T.length ≠ 20 := fun h => closed T pack h K sign _ hd hr
  omega

theorem upper_of_classified (sign : _root_.Orchard.Sign K) (closed : Classified20) :
    Upper K 61 := upper61 (orchard19 sign closed)

theorem two_high_of_classified (sign : _root_.Orchard.Sign K) (closed : Classified20)
    {x : Fin 13 → Point K} {c : Fin m → Circle K} (h : Valid x c) (hm : 56 ≤ m) :
    2 ≤ count (fun i => 18 ≤ degree x c i) :=
  two_high_anchors (orchard19 sign closed) h hm

theorem orchard19_of_cover (sign : _root_.Orchard.Sign K)
    (cover : _root_.Orchard.Covers20) : Circles.Orchard K 19 :=
  orchard19 sign (_root_.Orchard.classified cover)

theorem upper_of_cover (sign : _root_.Orchard.Sign K)
    (cover : _root_.Orchard.Covers20) : Upper K 61 :=
  upper61 (orchard19_of_cover sign cover)

#print axioms orchard19_of_cover
#print axioms upper_of_cover
#print axioms line_det_iff
#print axioms table
#print axioms from_lines
#print axioms upper_of_classified
#print axioms two_high_of_classified
end Circles.Orientation
