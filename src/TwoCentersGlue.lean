/- SPDX-License-Identifier: MIT
   Two high centers determine all spatial rows up to a common projectivity
   and a nonzero scalar per row. Representatives on a ray can differ. -/
import TwoCentersMove
import TwoCentersData

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained Classify.Twelve
open ExactNormalize (Frame pivot rep)

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx}

def labels (i : Idx) (e : Others i) (r : Idx) : Idx :=
  if h : r.val < 12 then e.index ⟨r.val,h⟩ else i

theorem labels_ext (i : Idx) (e : Others i) (r : V) : labels i e r.castSucc = e.index r := by
  simp [labels,r.isLt]

theorem labels_ok (i : Idx) (e : Others i) : LabelMap (labels i e) := by
  have inj : Function.Injective (labels i e) := by
    intro u v h
    unfold labels at h
    split at h <;> split at h
    · have eq := congrArg (fun t : V => t.val) (e.inj _ _ h)
      exact Fin.ext eq
    · exact False.elim (e.mem _ h)
    · exact False.elim (e.mem _ h.symm)
    · apply Fin.ext
      have hu : u.val < 13 := u.isLt
      have hv : v.val < 13 := v.isLt
      omega
  exact ⟨fun _ _ a => inj a,onto_finite inj⟩

def join (sel : Bool) (L R : Triple K) : Vec K :=
  (L.1 * pivot sel R, L.2.1 * pivot sel R, L.2.2 * pivot sel R, R.2.2 * pivot sel L)

theorem join_good {F G : Frame K} (hf : F.valid) (hg : G.valid) {p : Vec K}
    {k l : K} (hk : k ≠ 0) (hl : l ≠ 0) (sel : Bool) (hp : pivot sel (dropA p) = 1) :
    let L := MarkFormula.mark F k (dropA p)
    let R := MarkFormula.mark G l (dropB p)
    MarkFormula.Packed F G p (join sel L R) ∧
      pivot sel (dropA (join sel L R)) ≠ 0 := by
  let L := MarkFormula.mark F k (dropA p)
  let R := MarkFormula.mark G l (dropB p)
  have lne : pivot sel L ≠ 0 := MarkFormula.pivot_ne hf hk sel _ hp
  have rne : pivot sel R ≠ 0 := MarkFormula.pivot_ne hg hl sel _ hp
  have hn : pivot sel (dropA (join sel L R)) ≠ 0 := by
    cases sel <;> simp only [pivot,join,dropA] at lne rne ⊢ <;> grind
  refine ⟨Or.inr (Or.inr ⟨k,l,pivot sel R,pivot sel L,sel,hk,hl,hp,hn,?_,?_⟩),hn⟩
  · change dropA (join sel L R) = ExactNormalize.scalar _ L
    simp only [join,dropA,ExactNormalize.scalar,Prod.mk.injEq]
    grind
  · change dropB (join sel L R) = ExactNormalize.scalar _ R
    unfold L R
    rw [MarkFormula.formula F hf, MarkFormula.formula G hg]
    cases sel <;> simp only [join,pivot,dropA,dropB,ExactNormalize.scalar,Prod.mk.injEq] <;> grind

def raw (m : Model) (r : V) (t : K) (i j k : Nat) (u : V) : Triple K :=
  let p := m.points t
  MarkFormula.raw (p r) (p (m.pivot r i)) (p (m.pivot r j)) (p (m.pivot r k)) (p u)

def select (m : Model) (r : V) (u : V) : Bool :=
  !( ((m.blocks r)[1]?.getD []).contains u )

def leftRaw (e : MatchRow) (x : K) (u : V) : Triple K :=
  raw e.a.1 e.a.2 x 0 1 2 u

def rightRaw (e : MatchRow) (y : K) (v : V) : Triple K :=
  raw e.b.1 e.b.2 y (e.sigma[0]?.getD 0) (e.sigma[1]?.getD 0) (e.sigma[2]?.getD 0) v

def array (e : MatchRow) (x y : K) (f : V → V) (u : Idx) : Vec K :=
  if h : u.val < 12 then
    let v : V := ⟨u.val,h⟩
    if v = e.a.2 then b
    else join (select e.a.1 e.a.2 v) (leftRaw e x v) (rightRaw e y (f v))
  else a

theorem external {e : MatchRow} {u : V} (h : u ≠ e.a.2) (x y : K) (f : V → V) :
    array e x y f u.castSucc =
      join (select e.a.1 e.a.2 u) (leftRaw e x u) (rightRaw e y (f u)) := by
  simp [array,u.isLt,h]

def base (m : Model) (r : V) (k : Fin 3) : m.Dir r :=
  ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_trans (by decide) (m.four r))⟩

def index (T : Twins P i j) (k : Fin 3) : Idx :=
  T.leftView.idx (base T.left.m T.left.root k)

theorem independent (h : NormalizedPair P i j) (T : Twins P i j) :
    Valid (P (index T 0)) (P (index T 1)) (P j) (P i) (P (index T 2)) := by
  have diff (s t : Fin 3) (hs : s ≠ t) : d4 (P (index T s)) (P (index T t)) (P j) (P i) ≠ 0 := by
    let r := T.left.root
    have hn := T.left.hits (base T.left.m r s)
    have hm := T.left.hits (base T.left.m r t)
    intro e
    have hh := (T.left_axis h _ _).mpr e
    exact hs (Fin.ext ((Model.same_group T.left.allowed.2 _ _ hn hm).mp hh))
  exact ⟨diff 0 1 (by decide), diff 2 1 (by decide), diff 0 2 (by decide)⟩

theorem ray_eq {p q : Vec K} (hp : target p) (hq : target q) :
    d2 (direction p) (direction q) = 0 ↔ direction p = direction q := by
  simp only [target,d2,direction,Prod.mk.injEq] at hp hq ⊢
  grind

variable {proj : Vec K → Triple K}
def context (A : Marked P i j proj) (l m n : A.Slot) : Frame K :=
  let h (s : A.Slot) := (proj (P (A.labels.index (A.point s)))).2.2
  ⟨A.mat,A.scale A.root,A.scale (A.point l),A.scale (A.point m),A.scale (A.point n),
    h l,h m,h n⟩

theorem context_valid (A : Marked P i j proj) (l m n : A.Slot) :
    (context A l m n).valid :=
  ⟨A.mat_ne,A.scale_ne _,A.scale_ne _,A.scale_ne _,A.scale_ne _⟩

theorem marked_raw (A : Marked P i j proj) (l m n : A.Slot)
    (op : proj (P j) = (0,0,1)) (hp : ∀ q : Vec K, ((proj q).1,(proj q).2.1) = direction q)
    (hl : direction (P (A.labels.index (A.point l))) = (1,0))
    (hm : direction (P (A.labels.index (A.point m))) = (0,1))
    (hn : direction (P (A.labels.index (A.point n))) = (1,1)) (u : V) :
    raw A.m A.root A.param l.val m.val n.val u =
      MarkFormula.mark (context A l m n) (A.scale u) (proj (P (A.labels.index u))) := by
  rw [← hp] at hl hm hn
  simp only [Prod.mk.injEq] at hl hm hn
  unfold raw
  dsimp only
  rw [A.image,A.image,A.image,A.image,A.image,A.opposite,op]
  simp only [context, MarkFormula.mark, Marked.point] at hl hm hn ⊢
  have w (q : Triple K) (x y : K) (hx : q.1 = x) (hy : q.2.1 = y) : q = (x,y,q.2.2) := by
    rw [← hx,← hy]
  have h1 := w _ _ _ hl.1 hl.2
  have h2 := w _ _ _ hm.1 hm.2
  have h3 := w _ _ _ hn.1 hn.2
  conv => lhs; rw [h1,h2,h3]

variable {T : Twins P i j} {e : MatchRow}

abbrev Arranged (T : Twins P i j) :=
  Ready P i j (index T 0) (index T 1) (index T 2)

def F (T : Twins P i j) :=
  let s := base T.left.m T.left.root
  context T.left (s 0) (s 1) (s 2)

def G (H : T.Pairing) :=
  let s := base T.left.m T.left.root
  context T.right (H.perm (s 0)) (H.perm (s 1)) (H.perm (s 2))

theorem F_ok (T : Twins P i j) : (F T).valid := context_valid _ _ _ _
theorem G_ok (H : T.Pairing) : (G H).valid := context_valid _ _ _ _

theorem choose_pivot (h : Arranged T) {u : V} (hu : u ≠ T.left.root) :
    pivot (select T.left.m T.left.root u) (dropA (P (T.left.labels.index u))) = 1 := by
  let s := base T.left.m T.left.root 1
  have h1 := h.all _ (T.left.labels.mem u) (T.left.ne hu)
  have h2 : target (P (T.left.labels.index (T.left.point s))) := h.all _ (T.leftView.avoid s).1 (T.leftView.avoid s).2
  have iff : u ∈ T.left.bag s ↔ direction (P (T.left.labels.index u)) = (0,1) := by
    rw [T.left.has_iff (T.left.hits s),T.left_axis h.toNormalizedPair,h.centerB,h.centerA,
        d4_ba,ray_eq h2 h1]
    change (_ ∧ direction (P (index T 1)) = _) ↔ _
    rw [h.right]
    exact ⟨fun z => z.2.symm,fun z => ⟨hu,z.symm⟩⟩
  have sel : select T.left.m T.left.root u = !(T.left.bag s).contains u := by
    unfold select Marked.bag
    rw [List.getElem?_eq_getElem (show 1 < (T.left.m.blocks T.left.root).length from s.isLt)]
    rfl
  rw [sel]
  by_cases hy : u ∈ T.left.bag s
  · have hh := (iff.mp hy)
    simp only [List.contains_iff_mem.mpr hy,Bool.not_true,pivot,dropA]
    exact congrArg Prod.snd hh
  · have hh := h1.resolve_right (mt iff.mpr hy)
    simp [hy,pivot,dropA,hh]

theorem right_base (H : T.Pairing) (h : Arranged T) (k : Fin 3) :
    direction (P (H.rightView.idx (base T.left.m T.left.root k))) = direction (P (index T k)) := by
  let s := base T.left.m T.left.root k
  have hx := h.all _ (T.leftView.avoid s).1 (T.leftView.avoid s).2
  have hy := h.all _ (H.rightView.avoid s).1 (H.rightView.avoid s).2
  have he := H.linked h.toNormalizedPair s
  rw [h.centerA,h.centerB,d4_ba,ray_eq hx hy] at he
  exact he.symm

theorem left_raw (H : T.Pairing) (h : Arranged T) (he : e.Valid H) (u : V) :
    leftRaw e T.left.param u =
    MarkFormula.mark (F T) (T.left.scale u) (dropA (P (T.left.labels.index u))) := by
  unfold leftRaw
  rw [he.1]
  let s := base T.left.m T.left.root
  have op : dropA (P j) = (0,0,1) := by rw [h.centerB]; rfl
  exact marked_raw T.left (s 0) (s 1) (s 2) op (fun _ => rfl) h.left h.right h.third u

theorem right_raw (H : T.Pairing) (h : Arranged T) (he : e.Valid H) (u : V) (hu : u ≠ T.left.root) :
    rightRaw e T.right.param (T.sync u) =
    MarkFormula.mark (G H) (T.right.scale (T.sync u)) (dropB (P (T.left.labels.index u))) := by
  let s := base T.left.m T.left.root
  have hp (k : Fin 3) : e.sigma[k.val]?.getD 0 = (H.perm (s k)).val := by
    change e.sigma[(s k).val]?.getD 0 = _
    rw [he.2.2.1]
    rfl
  have op : dropB (P i) = (0,0,1) := by rw [h.centerA]; rfl
  have t := marked_raw T.right (H.perm (s 0)) (H.perm (s 1)) (H.perm (s 2)) op
    (fun _ => rfl) ((right_base H h 0).trans h.left) ((right_base H h 1).trans h.right)
    ((right_base H h 2).trans h.third) (T.sync u)
  rw [T.agree u hu] at t
  have u0 : e.sigma[0]?.getD 0 = (H.perm (s 0)).val := hp 0
  have u1 : e.sigma[1]?.getD 0 = (H.perm (s 1)).val := hp 1
  have u2 : e.sigma[2]?.getD 0 = (H.perm (s 2)).val := hp 2
  unfold rightRaw
  rw [he.2.1,u0,u1,u2]
  exact t

def inferred (e : MatchRow) (T : Twins P i j) :=
  array e T.left.param T.right.param T.sync

theorem pack_noncenter (H : T.Pairing) (h : Arranged T) (he : e.Valid H)
    (u : V) (hu : u ≠ T.left.root) :
    MarkFormula.Packed (F T) (G H) (P (T.left.labels.index u)) (inferred e T u.castSucc) ∧
      pivot (select e.a.1 e.a.2 u) (dropA (inferred e T u.castSucc)) ≠ 0 := by
  have hu' : u ≠ e.a.2 := by rw [he.1]; exact hu
  unfold inferred
  rw [external hu',left_raw H h he,right_raw H h he u hu,he.1]
  exact join_good (F_ok T) (G_ok H) (T.left.scale_ne _) (T.right.scale_ne _) _ (choose_pivot h hu)

theorem pack_all (H : T.Pairing) (h : Arranged T) (he : e.Valid H) (u : Idx) :
    MarkFormula.Packed (F T) (G H) (P (labels i T.left.labels u)) (inferred e T u) := by
  by_cases hu : u.val < 12
  · let v : V := ⟨u.val,hu⟩
    change MarkFormula.Packed _ _ (P (labels i T.left.labels v.castSucc)) (inferred e T v.castSucc)
    rw [labels_ext]
    by_cases hr : v = T.left.root
    · refine Or.inr (Or.inl ⟨?_,?_⟩)
      · rw [hr,T.left.opposite,h.centerB]
      · simp [inferred,array,hr,he.1,T.left.root.isLt]
    exact (pack_noncenter H h he v hr).1
  · refine Or.inl ⟨?_,?_⟩
    · simp [labels,hu,h.centerA]
    · simp [inferred,array,hu]

structure Realizes (e : MatchRow) (T : Twins P i j) : Prop where
  det : det_map (inferred e T) P (labels i T.left.labels)
  lines : noLines (inferred e T)
  piv : ∀ u : V, u ≠ e.a.2 →
    pivot (select e.a.1 e.a.2 u) (dropA (inferred e T u.castSucc)) ≠ 0

theorem arranged_replay (H : T.Pairing) (h : Arranged T) (he : e.Valid H) :
    Realizes e T := by
  have hf := F_ok T
  have hg := G_ok H
  have pk := pack_all H h he
  refine ⟨fun u v w z => MarkFormula.determinant hf hg (pk u) (pk v) (pk w) (pk z),?_,?_⟩
  · intro u v w distinct
    have rows (s : Idx) := MarkFormula.row_valid hf hg (pk s)
    apply ExactNormalize.noncollinear (MarkFormula.valid hf) (MarkFormula.valid hg)
      (rows u) (rows v) (rows w)
    apply h.lines
    simp only [distinct3,Ne,(labels_ok i T.left.labels).eq]
    exact distinct
  · intro u hu
    rw [he.1] at hu
    exact (pack_noncenter H h he u hu).2

theorem original_replay (H : T.Pairing) (h : NormalizedPair P i j) (he : e.Valid H) :
    Realizes e T := by
  let x := P (index T 0)
  let y := P (index T 1)
  let c := P (index T 2)
  have ok : Valid x y b a c := by
    have hm := independent h T
    rw [h.centerA,h.centerB] at hm
    exact hm
  let Q := fun r => deposit x y b a c (P r)
  let T' : Twins Q i j := moveTwins ok T
  let H' : T'.Pairing := ⟨H.perm,H.inj,H.onto,H.maps⟩
  have he' : e.Valid H' :=
    ⟨he.1,he.2.1,he.2.2.1,he.2.2.2⟩
  have prep := prepare h.lines h.ne h.highA h.highB (independent h T)
  rw [h.centerA,h.centerB] at prep
  have hh : Arranged T' := prep.2.2
  have r := arranged_replay H' hh he'
  have hd : det_map P Q id := prep.1
  exact ⟨fun u v w z =>
    (r.det u v w z).trans (hd _ _ _ _).symm,r.lines,r.piv⟩

theorem Realizes.count (h : NormalizedPair P i j) (a : Realizes e T) :
    planes (inferred e T) = planes P :=
  (relabel (labels_ok i T.left.labels) a.lines h.lines a.det).1

#print axioms original_replay
#print axioms Realizes.count

end Circles.TwoCenters
