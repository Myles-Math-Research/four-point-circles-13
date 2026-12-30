-- SPDX-License-Identifier: MIT
import orchardNormalize
namespace Classify.Twenty
open Classify.Twelve
open Orchard hiding Triple V

def star (z:Bool) := StarA ++ if z then StarB1 else StarB2
def U := blocks ++ pairs.map (fun e => (e.1,e.1,e.2))
def footprint (t : Triple) :=
  if t.1 = t.2.1 then [(t.1,t.1),(t.1,t.2.2),(t.2.2,t.2.2)] else sides t
def slots := vs.flatMap fun a => (vs.filter fun b => a≤b).map fun b => (a,b)
def flag (e : Edge) : Nat := 2^(e.1.val*12+e.2.val)
def tag (t : Triple) := ((footprint t).map flag).foldr (· ||| ·) 0
def fill (ts : List Triple) := (ts.map tag).foldr (· ||| ·) 0
abbrev Panel := List (Nat × List (Nat × Triple))
def table : Panel :=
  slots.map fun e => (flag e, (U.filter (fun t => (footprint t).contains e)).map (fun t => (tag t,t)))
def paths : Panel → Nat → List Triple → List (List Triple)
  | [],_,acc => [acc]
  | (bit,opts)::rs,m,acc =>
    if m &&& bit != 0 then paths rs m acc
    else opts.flatMap fun (code,t) =>
       if m &&& code == 0 then paths rs (m ||| code) (t :: acc) else []

/- A row (a,a,b) denotes an uncovered pair a<b. Its footprint contains
   the edge (a,b) and the two required unmatched-vertex slots (a,a),(b,b).
   Ordinary rows are the triples with three distinct increasing labels. -/
def holds (xs : List Triple) (f : V → V) (t : Triple) : Prop :=
  if t.1 = t.2.1 then edge (f t.1) (f t.2.2) ∈ leave xs
  else Appears xs (f t.1) (f t.2.1) (f t.2.2)

variable {xs : List Triple} {f : V → V} {a b c d : V}

theorem onto (hf : Function.Injective f) (x : V) : ∃ y, f y = x := by
  apply Classical.byContradiction
  intro h
  apply overcrowd (x :: vs.map f) (by simp [vs])
  apply List.nodup_cons.mpr
  refine ⟨fun hm => ?_,?_⟩
  · obtain ⟨y,_,hy⟩ := List.mem_map.mp hm
    exact h ⟨y,hy⟩
  · exact List.Pairwise.map f (fun _ _ ne eq => ne (hf eq)) (List.nodup_finRange _)

theorem miss_unique (hp : Packing xs) (hn : xs.length = 20)
    (h : edge a b ∈ leave xs) (k : edge a c ∈ leave xs) : b = c := by
  by_cases e : c=a
  · subst c
    have m := (mem_pairs a a).mp (by simpa [edge] using (List.mem_filter.mp k).1)
    exact (Fin.lt_irrefl a m).elim
  by_cases l : c=b
  · exact l.symm
  obtain ⟨u,hu⟩ := mate hp hn h e l
  exact (no_appe hp k hu).elim

theorem missing_at (hp : Packing xs) (hn : xs.length = 20) (a : V) :
    ∃ b, b ≠ a ∧ edge a b ∈ leave xs := by
  obtain ⟨⟨i,j⟩,h⟩ := List.length_eq_one_iff.mp (degree_one hp hn a)
  obtain ⟨hm,ht⟩ := List.mem_filter.mp
    (show (i,j) ∈ (leave xs).filter (touches a) by rw [h]; simp)
  have hl := (mem_pairs i j).mp (List.mem_filter.mp hm).1
  simp [touches] at ht
  rcases ht with rfl|rfl
  · exact ⟨j,(Fin.ne_of_lt hl).symm,by simpa [edge,hl]⟩
  · exact ⟨i,Fin.ne_of_lt hl,by rw [edge_flip]; simpa [edge,hl]⟩

theorem inU (i j k : V) : (i,j,k) ∈ U ↔ (i<j ∧ j<k) ∨ (i=j ∧ j<k) := by
  rw [U,List.mem_append,mem_blocks,List.mem_map]
  constructor
  · rintro (h|⟨⟨a,b⟩,hm,he⟩)
    · exact Or.inl h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact Or.inr ⟨rfl,(mem_pairs _ _).mp hm⟩
  · rintro (h|⟨rfl,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(_,k),(mem_pairs _ _).mpr h,rfl⟩

theorem slot_exists (hp : Packing xs) (hn : xs.length = 20) (hf : Function.Injective f)
    (e : Edge) (he : e ∈ slots) :
    ∃ t ∈ U, holds xs f t ∧ e ∈ footprint t := by
  obtain ⟨i,j⟩ := e
  have le : i ≤ j := by simpa [slots,vs,List.mem_finRange] using he
  by_cases eq : i=j
  · subst j
    obtain ⟨b,hb,hm⟩ := missing_at hp hn (f i)
    obtain ⟨k,rfl⟩ := onto hf b
    have hi : i ≠ k := fun e => hb (congrArg f e.symm)
    rcases Fin.lt_or_le i k with h|h
    · exact ⟨(i,i,k),(inU _ _ _).mpr (Or.inr ⟨rfl,h⟩),by simp [holds,hm],by simp [footprint]⟩
    · have hk : k<i := by grind
      rw [edge_flip] at hm
      exact ⟨(k,k,i),(inU _ _ _).mpr (Or.inr ⟨rfl,hk⟩),by simp [holds,hm],by simp [footprint]⟩
  have lt : i < j := by grind
  by_cases hij : edge (f i) (f j) ∈ used xs
  · obtain ⟨c,hc⟩ := used_appe hij
    obtain ⟨k,rfl⟩ := onto hf c
    obtain ⟨_,ni,nj,_⟩ := appe_info hp hc
    have ki : k ≠ i := fun e => ni (congrArg f e.symm)
    have kj : k ≠ j := fun e => nj (congrArg f e.symm)
    rcases Fin.lt_or_le k i with h|h
    · refine ⟨(k,i,j),(inU _ _ _).mpr (Or.inl ⟨h,lt⟩),?_,by simp [footprint,sides,ki]⟩
      simpa [holds,ki] using appe_flip (appe_swap hc)
    rcases Fin.lt_or_le j k with h'|h'
    · refine ⟨(i,j,k),(inU _ _ _).mpr (Or.inl ⟨lt,h'⟩),?_,by simp [footprint,sides,eq]⟩
      simpa [holds,eq] using hc
    · refine ⟨(i,k,j),(inU _ _ _).mpr (Or.inl ⟨by grind,by grind⟩),?_,by simp [footprint,sides,ki.symm]⟩
      simpa [holds,ki.symm] using appe_swap hc
  · have h : edge (f i) (f j) ∈ leave xs :=
      List.mem_filter.mpr ⟨edge_lt _ _ (fun e => eq (hf e)), by simp [hij]⟩
    exact ⟨(i,i,j),(inU _ _ _).mpr (Or.inr ⟨rfl,lt⟩),by simp [holds,h],by simp [footprint]⟩


def marker (i k : V) := if i<k then (i,i,k) else (k,k,i)
def ordered (i j k : V) := if k<i then (k,i,j) else if j<k then (i,j,k) else (i,k,j)

def resolved (xs : List Triple) (f : V → V) (t : Triple) (i j : V) : Prop :=
  if i=j then ∃ k, k ≠ i ∧ edge (f i) (f k) ∈ leave xs ∧ t = marker i k
  else (edge (f i) (f j) ∈ leave xs ∧ t = (i,i,j)) ∨
    ∃ k, Appears xs (f i) (f j) (f k) ∧ t = ordered i j k

theorem resolve {t : Triple} {i j : V} (ht : t ∈ U) (hh : holds xs f t)
    (he : (i,j) ∈ footprint t) : resolved xs f t i j := by
  obtain ⟨a,b,c⟩ := t
  rcases (inU a b c).mp ht with ⟨ab,bc⟩|⟨rfl,ac⟩
  · have ac := Fin.lt_trans ab bc
    have na := Fin.ne_of_lt ab
    have nb := Fin.ne_of_lt bc
    have nc := Fin.ne_of_lt ac
    simp only [holds,na,ite_false] at hh
    simp [footprint,na,sides] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [resolved,ite_eq_right na]
      exact Or.inr ⟨c,hh,by unfold ordered; split <;> grind⟩
    · rw [resolved,ite_eq_right nc]
      exact Or.inr ⟨b,appe_swap hh,by unfold ordered; split <;> grind⟩
    · rw [resolved,ite_eq_right nb]
      exact Or.inr ⟨a,appe_swap (appe_flip hh),by unfold ordered; split <;> grind⟩
  · have na := Fin.ne_of_lt ac
    simp [holds] at hh
    simp [footprint] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [resolved,ite_eq_left rfl]
      exact ⟨c,na.symm,hh,by simp [marker,ac]⟩
    · rw [resolved,ite_eq_right na]
      exact Or.inl ⟨hh,rfl⟩
    · rw [resolved,ite_eq_left rfl]
      exact ⟨a,na,by rw [edge_flip]; exact hh,by unfold marker; split <;> grind⟩

theorem shared {s t : Triple} {e : Edge} (hp : Packing xs) (hn : xs.length=20)
    (hf : Function.Injective f)
    (hs : s ∈ U) (ht : t ∈ U) (ps : holds xs f s) (pt : holds xs f t)
    (es : e ∈ footprint s) (et : e ∈ footprint t) : s = t := by
  obtain ⟨i,j⟩ := e
  have a := resolve hs ps es
  have b := resolve ht pt et
  unfold resolved at a b
  by_cases h : i=j
  · rw [ite_eq_left h] at a b
    obtain ⟨x,_,hx,rfl⟩ := a
    obtain ⟨y,_,hy,rfl⟩ := b
    rw [hf (miss_unique hp hn hx hy)]
  · rw [ite_eq_right h] at a b
    rcases a with ⟨ha,rfl⟩|⟨x,hx,rfl⟩ <;> rcases b with ⟨hb,rfl⟩|⟨y,hy,rfl⟩
    · rfl
    · exact (no_appe hp ha hy).elim
    · exact (no_appe hp hb hx).elim
    · rw [hf (appe_unique hp hx hy)]

def slotID (e : Edge) := e.1.val*12+e.2.val
theorem slotID_inj (i j : Edge) (h : slotID i = slotID j) : i = j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  change a.val*12+b.val = c.val*12+d.val at h
  have ac : a=c := by apply Fin.ext; omega
  have bd : b=d := by apply Fin.ext; omega
  rw [ac,bd]

theorem bit_mem (L : List Edge) (n : Nat) :
    ((L.map flag).foldr (· ||| ·) 0).testBit n = true ↔ ∃ e ∈ L, slotID e = n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih]
    simp [flag,slotID,Nat.testBit_two_pow]

theorem tag_hit {e : Edge} {t : Triple} (he : e ∈ footprint t) :
    tag t &&& flag e ≠ 0 := by
  intro h
  have hm : (tag t).testBit (slotID e) = true := (bit_mem _ _).mpr ⟨e,he,rfl⟩
  have hb := congrArg (fun m : Nat => m.testBit (slotID e)) h
  simp only [Nat.testBit_and,hm] at hb
  simp [flag,slotID] at hb

theorem tag_shared {s t : Triple} (hp : Packing xs) (hn : xs.length=20)
    (hf : Function.Injective f)
    (hs : s ∈ U) (ht : t ∈ U) (ps : holds xs f s) (pt : holds xs f t)
    (ne : s ≠ t) : tag s &&& tag t = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and,Nat.zero_testBit]
  by_cases h : (tag s).testBit n = true ∧ (tag t).testBit n = true
  · obtain ⟨x,hx,ex⟩ := (bit_mem _ _).mp h.1
    obtain ⟨y,hy,ey⟩ := (bit_mem _ _).mp h.2
    rw [slotID_inj x y (ex.trans ey.symm)] at hx
    exact (ne (shared hp hn hf hs ht ps pt hx hy)).elim
  · exact Bool.eq_false_iff.mpr (fun a => h (Bool.and_eq_true_iff.mp a))

theorem free_fill (A : List Triple) (c : Nat) :
    fill A &&& c = 0 ↔ ∀ t ∈ A, tag t &&& c = 0 := by
  induction A with
  | nil => simp [fill]
  | cons a A ih =>
    change (tag a ||| fill A) &&& c = 0 ↔ _
    rw [Nat.and_or_distrib_right,Nat.or_eq_zero_iff,ih,List.forall_mem_cons]

def Fits (xs : List Triple) (f : V → V) (L : List Triple) : Prop :=
  ∀ t ∈ L, t ∈ U ∧ holds xs f t

theorem path_exists (hp : Packing xs) (hn : xs.length=20) (hf : Function.Injective f)
    (P : Panel) (hP : P ⊆ table) (A : List Triple) (ha : Fits xs f A) :
    ∃ C ∈ paths P (fill A) A, Fits xs f C := by
  induction P generalizing A with
  | nil => exact ⟨A,List.mem_cons_self,ha⟩
  | cons r rs ih =>
    obtain ⟨bit,opts⟩ := r
    have hr := hP List.mem_cons_self
    have sub : rs ⊆ table := fun _ h => hP (List.mem_cons_of_mem _ h)
    rw [paths]
    split
    · exact ih sub A ha
    rename_i free
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hr
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨t,ht,pt,et⟩ := slot_exists hp hn hf e he
    have avail : fill A &&& tag t = 0 := by
      apply (free_fill _ _).mpr
      intro b hb
      have ne : b ≠ t := by
        intro same
        subst b
        have hh : fill A &&& flag e = 0 := by simpa using free
        exact tag_hit et ((free_fill _ _).mp hh _ hb)
      exact tag_shared hp hn hf (ha b hb).1 ht (ha b hb).2 pt ne
    have hi : Fits xs f (t :: A) := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact ⟨ht,pt⟩
      · exact ha b h
    obtain ⟨C,hc,hh⟩ := ih sub _ hi
    refine ⟨C,List.mem_flatMap.mpr ⟨(tag t,t),?_,?_⟩,hh⟩
    · exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht,List.contains_iff_mem.mpr et⟩, rfl⟩
    · change C ∈ (if fill A &&& tag t == 0 then paths rs (fill A ||| tag t) (t::A) else [])
      rw [ite_eq_left (by simp [avail]),Nat.or_comm]
      exact hc

theorem star_valid : ∀ z : Bool, (star z).all
    (fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by decide +kernel

theorem star_fits (z : Bool)
    (n : ∀ a b c, (a,b,c) ∈ star z → Appears xs (f a) (f b) (f c)) :
    Fits xs f (star z) := by
  rintro ⟨i,j,k⟩ ht
  have h := of_decide_eq_true (List.all_eq_true.mp (star_valid z) _ ht)
  refine ⟨(inU _ _ _).mpr (Or.inl h),?_⟩
  have ne : i≠j := Fin.ne_of_lt h.1
  simpa [holds,ne] using n _ _ _ ht

/- Verification of the compact relabeling witnesses. A code specifies
   a representative and the twelve digits of its vertex permutation. -/
def repr (n : Nat) := reps20[n%5]'(show n%5 < 5 from Nat.mod_lt _ (by decide))
def perm (n : Nat) (i : V) : V :=
  ⟨((n/5)/(12^i.val))%12, Nat.mod_lt _ (by decide)⟩
def injCheck (p : V → V) :=
  vs.all fun i => vs.all fun j => decide (p i ≠ p j ∨ i=j)

def sort3 (a b c : V) := if a<b then ordered a b c else ordered b a c

def ordinary (L : List Triple) := L.filter (fun t => t.1 != t.2.1)

def witness (L : List Triple) (n : Nat) : Bool :=
  let p := perm n
  let tr := ordinary L
  injCheck p && (repr n).all fun (a,b,c) => tr.contains (sort3 (p a) (p b) (p c))

def allChecked : List (List Triple) → List Nat → Bool
  | [],[] => true
  | L::Ls, c::cs => witness L c && allChecked Ls cs
  | _,_ => false

theorem accepted {Ls : List (List Triple)} {cs : List Nat} (h : allChecked Ls cs = true)
    {L : List Triple} (hm : L ∈ Ls) : ∃ n, witness L n = true := by
  induction Ls generalizing cs with
  | nil => simp at hm
  | cons a Ls ih =>
    cases cs with
    | nil => simp [allChecked] at h
    | cons c cs =>
      rw [allChecked,Bool.and_eq_true_iff] at h
      rcases List.mem_cons.mp hm with rfl | hx
      · exact ⟨c,h.1⟩
      · exact ih h.2 hx

theorem inj_pass {p : V → V} (h : injCheck p = true) : Function.Injective p := by
  intro i j eq
  have t := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) j (List.mem_finRange _)
  exact (of_decide_eq_true t).resolve_left (fun ne => ne eq)

theorem transfer {L : List Triple} (hl : Fits xs f L)
    (h : (a,b,c) ∈ ordinary L) : Appears xs (f a) (f b) (f c) := by
  obtain ⟨hm,ha⟩ := List.mem_filter.mp h
  have he : a≠b := by simpa using ha
  simpa [holds,he] using (hl _ hm).2

theorem transfer_ord {L : List Triple} (hl : Fits xs f L)
    (h : ordered a b c ∈ ordinary L) : Appears xs (f a) (f b) (f c) := by
  unfold ordered at h
  split at h
  · exact appe_swap (appe_flip (transfer hl h))
  split at h
  · exact transfer hl h
  · exact appe_swap (transfer hl h)

theorem transfer_sorted {L : List Triple} (hl : Fits xs f L)
    (h : sort3 a b c ∈ ordinary L) : Appears xs (f a) (f b) (f c) := by
  unfold sort3 at h
  split at h
  · exact transfer_ord hl h
  · exact appe_flip (transfer_ord hl h)

theorem apply_witness {L : List Triple} (hf : Function.Injective f) (hl : Fits xs f L)
    {n : Nat} (h : witness L n = true) :
    ∃ T ∈ reps20, ∃ g : V → V, Function.Injective g ∧
      ∀ a b c, (a,b,c) ∈ T → Appears xs (g a) (g b) (g c) := by
  obtain ⟨hi,hm⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨repr n, List.getElem_mem _, f ∘ perm n, hf.comp (inj_pass hi), ?_⟩
  intro a b c ht
  have hh := List.all_eq_true.mp hm (a,b,c) ht
  exact transfer_sorted (f := f) (a := perm n a) (b := perm n b) (c := perm n c) hl (List.contains_iff_mem.mp hh)

end Classify.Twenty
