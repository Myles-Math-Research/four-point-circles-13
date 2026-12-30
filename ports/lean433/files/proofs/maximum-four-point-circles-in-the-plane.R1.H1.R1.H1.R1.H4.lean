import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/- SPDX-License-Identifier: MIT -/

namespace CompatInterface
noncomputable section

abbrev I := Fin 13
abbrev J := Fin 12
abbrev V := ℝ × ℝ × ℝ × ℝ
abbrev U := ℝ × ℝ × ℝ
def D (p q r : U) :=
  p.1*(q.2.1*r.2.2-q.2.2*r.2.1)-q.1*(p.2.1*r.2.2-p.2.2*r.2.1)+r.1*(p.2.1*q.2.2-p.2.2*q.2.1)
def G (a b c : U) :=
  (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
def X (p : V) : U := (p.2.1,p.2.2.1,p.2.2.2)
def Y (p : V) : U := (p.1,p.2.2.1,p.2.2.2)
def Z (p : V) : U := (p.1,p.2.1,p.2.2.2)
def W (p : V) : U := (p.1,p.2.1,p.2.2.1)
def N (p q r : V) : V :=
  (-D (X p) (X q) (X r),D (Y p) (Y q) (Y r),-D (Z p) (Z q) (Z r),D (W p) (W q) (W r))
def dot (n p : V) := n.1*p.1+n.2.1*p.2.1+n.2.2.1*p.2.2.1+n.2.2.2*p.2.2.2
def C {n : Nat} (p : Fin n → Prop) :=
  (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card
def E (P : I → V) (S : I → Prop) :=
  C S = 4 ∧ ∃ n : V, n ≠ (0,0,0,0) ∧ ∀ u, dot n (P u) = 0 ↔ S u
def Regular (P : I → V) := ∀ a b c, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → N (P a) (P b) (P c) ≠ (0,0,0,0)
def exact (p : J → U) (i j k : J) := i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∀ l, G (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
def sep (p : J → U) := ∀ i j, i ≠ j → ∀ r : ℝ, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)
def Full (P : I → V) {m : Nat} (s : I → Fin m → Prop) :=
  (∀ t, E P (fun u => s u t)) ∧
  (∀ t v, (∀ u, s u t ↔ s u v) → t = v) ∧
  (∀ S, E P S → ∃ t, ∀ u, s u t ↔ S u)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem C_filter {m : Nat} (p : Fin m → Prop) [DecidablePred p] :
    C p = (Finset.univ.filter p).card := by
  have hd : (fun i => Classical.propDecidable (p i)) = (inferInstance : DecidablePred p) :=
    Subsingleton.elim _ _
  unfold C
  rw [hd]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem zeros (a b c : V) : dot (N a b c) a = 0 ∧ dot (N a b c) b = 0 ∧
    dot (N a b c) c = 0 := by
  simp only [dot,N,D,X,Y,Z,W]
  constructor
  · ring
  constructor <;> ring

def vscale (r : ℝ) (p : V) : V := (r*p.1,r*p.2.1,r*p.2.2.1,r*p.2.2.2)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem relation (a b c d n : V) :
    vscale (dot (N a b c) d) n = -vscale (dot n a) (N b c d) + vscale (dot n b) (N a c d) -
      vscale (dot n c) (N a b d) + vscale (dot n d) (N a b c) := by
  apply Prod.ext
  · simp only [vscale,dot,N,D,X,Y,Z,W,Prod.fst_add,Prod.fst_sub,Prod.fst_neg]; ring
  apply Prod.ext
  · simp only [vscale,dot,N,D,X,Y,Z,W,Prod.fst_add,Prod.fst_sub,Prod.fst_neg,
      Prod.snd_add,Prod.snd_sub,Prod.snd_neg]; ring
  apply Prod.ext <;> simp only [vscale,dot,N,D,X,Y,Z,W,Prod.fst_add,Prod.fst_sub,Prod.fst_neg,
      Prod.snd_add,Prod.snd_sub,Prod.snd_neg] <;> ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem scale_zero {v : V} (hv : v ≠ (0,0,0,0)) (r : ℝ) : vscale r v = 0 ↔ r = 0 := by
  obtain ⟨x,y,z,w⟩ := v
  change (r*x,r*y,r*z,r*w) = ((0,0,0,0) : V) ↔ _
  simp only [Ne,Prod.mk.injEq,mul_eq_zero] at *
  tauto

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem sameZero {a b c n : V} (hn : n ≠ (0,0,0,0)) (hN : N a b c ≠ (0,0,0,0))
    (ha : dot n a = 0) (hb : dot n b = 0) (hc : dot n c = 0) (d : V) :
    dot (N a b c) d = 0 ↔ dot n d = 0 := by
  have h0 (v : V) : vscale 0 v = 0 := by simp [vscale]
  have he := relation a b c d n
  rw [ha,hb,hc,h0,h0,h0,neg_zero,zero_add,sub_zero,zero_add] at he
  rw [← scale_zero hn,← scale_zero hN,he]

end
end CompatInterface

namespace CompatInterface
noncomputable section

def eliminate (c : V → ℝ) (omitC : V → U) (a b : V) : U :=
  (c a*(omitC b).1-c b*(omitC a).1,c a*(omitC b).2.1-c b*(omitC a).2.1,
   c a*(omitC b).2.2-c b*(omitC a).2.2)

set_option maxHeartbeats 1000000 in
theorem pivotX (a b c d : V) :
    let F := eliminate (fun u => u.1) X a
    G (F b) (F c) (F d) = (a.1^2) * dot (N a b c) d := by
  simp only [eliminate,G,dot,N,D,X,Y,Z,W]
  ring

set_option maxHeartbeats 1000000 in
theorem pivotY (a b c d : V) :
    let F := eliminate (fun u => u.2.1) Y a
    G (F b) (F c) (F d) = -(a.2.1^2) * dot (N a b c) d := by
  simp only [eliminate,G,dot,N,D,X,Y,Z,W]
  ring

set_option maxHeartbeats 1000000 in
theorem pivotZ (a b c d : V) :
    let F := eliminate (fun u => u.2.2.1) Z a
    G (F b) (F c) (F d) = (a.2.2.1^2) * dot (N a b c) d := by
  simp only [eliminate,G,dot,N,D,X,Y,Z,W]
  ring

set_option maxHeartbeats 1000000 in
theorem pivotW (a b c d : V) :
    let F := eliminate (fun u => u.2.2.2) W a
    G (F b) (F c) (F d) = -(a.2.2.2^2) * dot (N a b c) d := by
  simp only [eliminate,G,dot,N,D,X,Y,Z,W]
  ring


def projects (a : V) (F : V → U) := ∀ b c d, G (F b) (F c) (F d) = 0 ↔ dot (N a b c) d = 0

set_option maxHeartbeats 1000000 in
theorem pivot {a : V} (ha : a ≠ (0,0,0,0)) : ∃ F, projects a F := by
  by_cases h0 : a.1 = 0
  swap
  · refine ⟨eliminate (fun u => u.1) X a,?_⟩
    intro b c d
    rw [pivotX]
    simp [mul_eq_zero,h0]
  by_cases h1 : a.2.1 = 0
  swap
  · refine ⟨eliminate (fun u => u.2.1) Y a,?_⟩
    intro b c d
    rw [pivotY]
    simp [mul_eq_zero,h1]
  by_cases h2 : a.2.2.1 = 0
  swap
  · refine ⟨eliminate (fun u => u.2.2.1) Z a,?_⟩
    intro b c d
    rw [pivotZ]
    simp [mul_eq_zero,h2]
  have h3 : a.2.2.2 ≠ 0 := fun e => ha (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 e)))
  refine ⟨eliminate (fun u => u.2.2.2) W a,?_⟩
  intro b c d
  rw [pivotW]
  simp [mul_eq_zero,h3]

set_option maxHeartbeats 1000000 in
theorem label_nonzero (P : I → V) (h : Regular P) (a : I) : P a ≠ (0,0,0,0) := by
  have ex : ∀ a : I, ∃ b c : I, a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide +kernel
  obtain ⟨b,c,hbc⟩ := ex a
  intro he
  apply h a b c hbc
  simp [he,N,D,X,Y,Z,W]

set_option maxHeartbeats 1000000 in
theorem normal_zero (n : V) (h : ∀ d, dot n d = 0) : n = (0,0,0,0) := by
  have h0 := h (1,0,0,0)
  have h1 := h (0,1,0,0)
  have h2 := h (0,0,1,0)
  have h3 := h (0,0,0,1)
  simp [dot] at h0 h1 h2 h3
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

def proj (P : I → V) (a : I) (F : V → U) (j : J) := F (P (a.succAbove j))

set_option maxHeartbeats 1000000 in
theorem sepImage {P : I → V} {a : I} {F : V → U} (reg : Regular P)
    (hf : projects (P a) F) : sep (proj P a F) := by
  intro i j h r eq
  apply reg a (a.succAbove i) (a.succAbove j)
    ⟨(Fin.succAbove_ne a i).symm,(Fin.succAbove_ne a j).symm,
      fun e => h (Fin.succAbove_right_injective e)⟩
  apply normal_zero
  intro d
  rw [← hf]
  unfold proj at eq
  rw [eq]
  simp only [G]
  ring

set_option maxHeartbeats 1000000 in
theorem support {P : I → V} {a : I} {F : V → U} (reg : Regular P)
    (hf : projects (P a) F) {S : I → Prop} (e : E P S) (sa : S a)
    {i j : J} (si : S (a.succAbove i)) (sj : S (a.succAbove j)) (h : i ≠ j) :
    ∀ l, G (proj P a F i) (proj P a F j) (proj P a F l) = 0 ↔ S (a.succAbove l) := by
  obtain ⟨_,n,hn,hs⟩ := e
  have hN := reg a (a.succAbove i) (a.succAbove j)
    ⟨(Fin.succAbove_ne a i).symm,(Fin.succAbove_ne a j).symm,
      fun e => h (Fin.succAbove_right_injective e)⟩
  intro l
  unfold proj
  rw [hf,sameZero hn hN ((hs a).mpr sa) ((hs _).mpr si) ((hs _).mpr sj),hs]

end
end CompatInterface

namespace CompatInterface
noncomputable section

abbrev Tri := J × J × J
def onRow (q : Tri) (l : J) : Prop := l=q.1 ∨ l=q.2.1 ∨ l=q.2.2
def stk (a : I) (q : Tri) (u : I) : Prop :=
    u = a ∨ u = a.succAbove q.1 ∨ u = a.succAbove q.2.1 ∨ u = a.succAbove q.2.2
def eligible (p : J → U) (q : Tri) :=
    q.1 < q.2.1 ∧ q.2.1 < q.2.2 ∧ exact p q.1 q.2.1 q.2.2

set_option maxHeartbeats 1000000 in
theorem stk_a (a : I) (q : Tri) : stk a q a := Or.inl rfl
set_option maxHeartbeats 1000000 in
theorem stk_on (a : I) (q : Tri) (l : J) : stk a q (a.succAbove l) ↔ onRow q l := by
  simp [stk,onRow,Fin.succAbove_ne,Fin.succAbove_right_injective.eq_iff]

set_option maxHeartbeats 1000000 in
theorem set_of_on {a : I} {S : I → Prop} (ha : S a) {q : Tri}
    (h : ∀ l, S (a.succAbove l) ↔ onRow q l) : ∀ u, S u ↔ stk a q u := by
  intro u
  by_cases hu : u = a
  · subst u; exact iff_of_true ha (stk_a a q)
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hu
    exact (h l).trans (stk_on a q l).symm

set_option maxHeartbeats 1000000 in
theorem sorted (x y z : J) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ q : Tri, q.1 < q.2.1 ∧ q.2.1 < q.2.2 ∧
      ∀ l, (l = x ∨ l = y ∨ l = z) ↔ onRow q l := by
  have h : (x<y ∧ y<z) ∨ (x<z ∧ z<y) ∨ (y<x ∧ x<z) ∨ (y<z ∧ z<x) ∨
      (z<x ∧ x<y) ∨ (z<y ∧ y<x) := by
    simp only [Ne,Fin.lt_def,← Fin.val_inj] at xy xz yz ⊢
    omega
  rcases h with h|h|h|h|h|h
  · exact ⟨(x,y,z),h.1,h.2,fun _ => Iff.rfl⟩
  · exact ⟨(x,z,y),h.1,h.2,fun l => by simp only [onRow]; tauto⟩
  · exact ⟨(y,x,z),h.1,h.2,fun l => by simp only [onRow]; tauto⟩
  · exact ⟨(y,z,x),h.1,h.2,fun l => by simp only [onRow]; tauto⟩
  · exact ⟨(z,x,y),h.1,h.2,fun l => by simp only [onRow]; tauto⟩
  · exact ⟨(z,y,x),h.1,h.2,fun l => by simp only [onRow]; tauto⟩

set_option maxHeartbeats 1000000 in
theorem triple {a : I} {S : I → Prop} (h : C S = 4) (ha : S a) :
    ∃ q : Tri, q.1 < q.2.1 ∧ q.2.1 < q.2.2 ∧ ∀ l, S (a.succAbove l) ↔ onRow q l := by
  classical
  let F := Finset.univ.filter S
  have hf (u : I) : u ∈ F ↔ S u := by simp [F]
  have hc : F.card = 4 := (C_filter S).symm.trans h
  have he : (F.erase a).card = 3 := by rw [Finset.card_erase_of_mem ((hf a).mpr ha),hc]
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp he
  have hr (u : I) : u ≠ a ∧ S u ↔ u=x ∨ u=y ∨ u=z := by
    rw [← hf,← Finset.mem_erase,eq]
    simp
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ((hr x).mpr (Or.inl rfl)).1
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ((hr y).mpr (Or.inr (Or.inl rfl))).1
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ((hr z).mpr (Or.inr (Or.inr rfl))).1
  obtain ⟨q,hx,hy,hq⟩ := sorted i j k (fun e => xy (congrArg a.succAbove e))
    (fun e => xz (congrArg a.succAbove e)) (fun e => yz (congrArg a.succAbove e))
  refine ⟨q,hx,hy,fun l => Iff.trans ?_ (hq l)⟩
  simpa [Fin.succAbove_ne,Fin.succAbove_right_injective.eq_iff] using hr (a.succAbove l)

variable {P : I → V} {a : I} {F : V → U}

set_option maxHeartbeats 1000000 in
theorem fromCol (reg : Regular P) (hf : projects (P a) F)
    {S : I → Prop} (e : E P S) (ha : S a) :
    ∃ q : Tri, eligible (proj P a F) q ∧ ∀ u, S u ↔ stk a q u := by
  obtain ⟨⟨i,j,k⟩,h1,h2,hq⟩ := triple e.1 ha
  change i < j at h1
  change j < k at h2
  have hi := (hq i).mpr (Or.inl rfl)
  have hj := (hq j).mpr (Or.inr (Or.inl rfl))
  exact ⟨(i,j,k),⟨h1,h2,h1.ne,(lt_trans h1 h2).ne,h2.ne,
    fun l => (support reg hf e ha hi hj h1.ne l).trans (hq l)⟩,set_of_on ha hq⟩

set_option maxHeartbeats 1000000 in
theorem toCol_exact (reg : Regular P) (hf : projects (P a) F) {q : Tri}
    (hq : exact (proj P a F) q.1 q.2.1 q.2.2) : E P (stk a q) := by
  classical
  obtain ⟨i,j,k⟩ := q
  obtain ⟨ij,ik,jk,hg⟩ := hq
  have hai (l : J) := (Fin.succAbove_ne a l).symm
  have hinj : ∀ {i j : J}, i ≠ j → a.succAbove i ≠ a.succAbove j :=
    fun h e => h (Fin.succAbove_right_injective e)
  constructor
  · rw [C_filter,Finset.card_eq_four]
    refine ⟨a,a.succAbove i,a.succAbove j,a.succAbove k,hai i,hai j,hai k,
      hinj ij,hinj ik,hinj jk,?_⟩
    ext u
    simp [stk]
  · let n := N (P a) (P (a.succAbove i)) (P (a.succAbove j))
    refine ⟨n,reg _ _ _ ⟨hai i,hai j,hinj ij⟩,?_⟩
    apply set_of_on (q:=(i,j,k)) (S:= fun u => dot n (P u) = 0)
      (zeros (P a) (P (a.succAbove i)) (P (a.succAbove j))).1
    exact fun l => (hf _ _ _).symm.trans (hg l)

set_option maxHeartbeats 1000000 in
theorem toCol (reg : Regular P) (hf : projects (P a) F) {q : Tri}
    (hq : eligible (proj P a F) q) : E P (stk a q) :=
  toCol_exact reg hf (q:=q) hq.2.2

end
end CompatInterface

namespace CompatInterface
noncomputable section

def edges (q : Tri) : List (J × J) := [(q.1,q.2.1),(q.1,q.2.2),(q.2.1,q.2.2)]

set_option maxHeartbeats 1200000 in
theorem rank {q : Tri} {p : J → U} (h : eligible p q) :
    ∀ l, onRow q l → q.1 ≤ l ∧ l ≤ q.2.2 := by
  intro l hl
  have a := h.1
  have b := h.2.1
  rcases hl with rfl|rfl|rfl
  · exact ⟨le_rfl,(lt_trans a b).le⟩
  · exact ⟨a.le,b.le⟩
  · exact ⟨(lt_trans a b).le,le_rfl⟩

set_option maxHeartbeats 1200000 in
theorem same_row {p : J → U} {q r : Tri} (h : eligible p q) (h' : eligible p r)
    (he : ∀ l, onRow q l ↔ onRow r l) : q=r := by
  have h1 := rank h _ ((he r.1).mpr (Or.inl rfl))
  have h2 := rank h' _ ((he q.1).mp (Or.inl rfl))
  have h3 := rank h _ ((he r.2.2).mpr (Or.inr (Or.inr rfl)))
  have h4 := rank h' _ ((he q.2.2).mp (Or.inr (Or.inr rfl)))
  have e1 := le_antisymm h1.1 h2.1
  have e3 := le_antisymm h4.2 h3.2
  have hm := (he q.2.1).mp (Or.inr (Or.inl rfl))
  have e2 : q.2.1 = r.2.1 := by
    rcases hm with hm|hm|hm
    · exact (h.1.ne (e1.trans hm.symm)).elim
    · exact hm
    · exact (h.2.1.ne (hm.trans e3.symm)).elim
  exact Prod.ext e1 (Prod.ext e2 e3)

set_option maxHeartbeats 1200000 in
theorem edgeInfo {q : Tri} {p : J → U} (h : eligible p q) {x : J × J} (hx : x ∈ edges q) :
    onRow q x.1 ∧ onRow q x.2 ∧ x.1 ≠ x.2 := by
  have ij := h.1.ne
  have ik := (lt_trans h.1 h.2.1).ne
  have jk := h.2.1.ne
  simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> simp [onRow,ij,ik,jk]

variable {P : I → V} {a : I} {F : V → U}

set_option maxHeartbeats 1200000 in
theorem edgeSupport (reg : Regular P) (hf : projects (P a) F)
    {q : Tri} (h : eligible (proj P a F) q) {x : J × J} (hx : x ∈ edges q) :
    ∀ l, G (proj P a F x.1) (proj P a F x.2) (proj P a F l) = 0 ↔ onRow q l := by
  obtain ⟨hu,hv,huv⟩ := edgeInfo h hx
  have hh := support reg hf (toCol reg hf h) (stk_a a q)
    ((stk_on a q x.1).mpr hu) ((stk_on a q x.2).mpr hv) huv
  exact fun l => (hh l).trans (stk_on a q l)

set_option maxHeartbeats 1200000 in
theorem no_repeat (reg : Regular P) (hf : projects (P a) F)
    {T : List Tri} (hd : T.Nodup) (ht : ∀ q ∈ T, eligible (proj P a F) q) :
    (T.flatMap edges).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro q hq
    have h := ht q hq
    have ij := h.1.ne
    have jk := h.2.1.ne
    change (edges q).Nodup
    simp [edges,jk]
    exact ⟨fun e => ij (congrArg Prod.fst e),fun e => ij (congrArg Prod.fst e)⟩
  · apply List.Pairwise.imp_of_mem _ hd
    intro q r hq hr ne x hx y hy eq
    subst y
    exact ne (same_row (ht q hq) (ht r hr) fun l =>
      (edgeSupport reg hf (ht q hq) hx l).symm.trans (edgeSupport reg hf (ht r hr) hy l))

set_option maxHeartbeats 1200000 in
theorem list_of_full (reg : Regular P) (hf : projects (P a) F)
    {m : Nat} {s : I → Fin m → Prop} (hs : Full P s) :
    ∃ T : List Tri, T.length = C (s a) ∧
      (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ exact (proj P a F) i j k) ∧
      (T.flatMap edges).Nodup := by
  classical
  let p := proj P a F
  let A := Finset.univ.filter (eligible p)
  let B := Finset.univ.filter (s a)
  have ha (q : Tri) : q ∈ A ↔ eligible p q := by simp [A]
  have hb (t : Fin m) : t ∈ B ↔ s a t := by simp [B]
  have ex (q : Tri) (hq : q ∈ A) := hs.2.2 _ (toCol reg hf ((ha q).mp hq))
  let f (q : Tri) (hq : q ∈ A) := Classical.choose (ex q hq)
  have spec (q : Tri) (hq : q ∈ A) : ∀ u, s u (f q hq) ↔ stk a q u :=
    Classical.choose_spec (ex q hq)
  have hc : A.card = B.card := by
    apply Finset.card_bij f
    · exact fun q hq => (hb _).mpr ((spec q hq a).mpr (stk_a a q))
    · intro q hq r hr e
      apply same_row ((ha q).mp hq) ((ha r).mp hr)
      intro l
      rw [← stk_on a q l,← stk_on a r l,← spec q hq,← spec r hr,e]
    · intro t ht
      obtain ⟨q,hq,eq⟩ := fromCol reg hf (hs.1 t) ((hb _).mp ht)
      have hx := (ha q).mpr hq
      exact ⟨q,hx,hs.2.1 _ _ fun u => (spec q hx u).trans (eq u).symm⟩
  refine ⟨A.toList,?_,?_,?_⟩
  · rw [Finset.length_toList,hc,C_filter]
  · exact fun i j k => Finset.mem_toList.trans (ha _)
  · exact no_repeat reg hf A.nodup_toList fun q hq => (ha q).mp (Finset.mem_toList.mp hq)

end
end CompatInterface

namespace CompatInterface

set_option maxHeartbeats 1600000 in
theorem swap_last (a b c d : V) : dot (N a b c) d = -dot (N a b d) c := by
  simp only [dot,N,D,X,Y,Z,W]
  ring

theorem separate_third {P : I → V} (reg : Regular P) (a b c : I)
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ n : V, dot n (P a) = 0 ∧ dot n (P b) = 0 ∧ dot n (P c) ≠ 0 := by
  have nz : ¬ ∀ d, dot (N (P a) (P b) (P c)) d = 0 :=
    fun e => reg a b c h (normal_zero _ e)
  obtain ⟨d,hd⟩ := Classical.not_forall.mp nz
  obtain ⟨ha,hb,_⟩ := zeros (P a) (P b) d
  refine ⟨N (P a) (P b) d,ha,hb,?_⟩
  rw [swap_last]
  exact neg_ne_zero.mpr hd

theorem project_all {P : I → V} (i : I) (reg : Regular P)
    {m : Nat} {s : I → Fin m → Prop} (hs : Full P s) :
    ∃ (p : J → U) (e : J → I) (T : List Tri),
      sep p ∧ Function.Injective e ∧ (∀ a, e a ≠ i) ∧ T.length = C (s i) ∧
      (∀ a b c, (a,b,c) ∈ T ↔ a<b ∧ b<c ∧ exact p a b c) ∧
      (T.flatMap fun (a,b,c) => [(a,b),(a,c),(b,c)]).Nodup ∧
      ∀ a b c, exact p a b c → E P (fun u => u=i ∨ u=e a ∨ u=e b ∨ u=e c) := by
  obtain ⟨F,hf⟩ := pivot (label_nonzero P reg i)
  obtain ⟨T,hlen,hmem,hd⟩ := list_of_full reg hf hs
  refine ⟨proj P i F,i.succAbove,T,sepImage reg hf,
    (fun {_ _} eq => Fin.succAbove_right_injective eq),Fin.succAbove_ne i,hlen,hmem,?_,?_⟩
  · have eq : (show Tri → List (J × J) from
        fun (a,b,c) => [(a,b),(a,c),(b,c)]) = edges := by
      funext q
      rcases q with ⟨a,b,c⟩
      rfl
    rw [eq]
    exact hd
  · intro a b c h
    exact toCol_exact reg hf (q:=(a,b,c)) h

end CompatInterface

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1.H4 :=
  fun _ i _ reg _ _ s hs hd hc _ _ =>
    ⟨CompatInterface.separate_third reg,
      CompatInterface.project_all i reg (s:=s) ⟨hs,hd,hc⟩⟩
