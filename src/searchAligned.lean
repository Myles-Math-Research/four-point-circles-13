/- SPDX-License-Identifier: MIT -/
import searchRooted
import CirclesDirections

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve
open Circles.ExactNormalize (Matrix3 det3 rep vol)
open Circles.Ratios (Projective Noncollapsed bracket)

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx}

structure Marked (P : Idx → Vec K) (i j : Idx) (project : Vec K → Triple K) where
  m : Model
  labels : Others i
  root : V
  param : K
  mat : Matrix3 K
  scale : V → K
  opposite : labels.index root = j
  mem : root ∈ m.roots
  level : valence P i = m.level
  allowed : m.admissible param
  mat_ne : det3 mat ≠ 0
  scale_ne : ∀ u, scale u ≠ 0
  image : ∀ u, m.points param u = rep mat (scale u) (project (P (labels.index u)))

def Marked.pt {pr : Vec K → Triple K} (A : Marked P i j pr) := A.m.points A.param

theorem Marked.ne {pr : Vec K → Triple K} (A : Marked P i j pr) {x : V} (hx : x ≠ A.root) :
    A.labels.index x ≠ j := by
  exact fun he => hx (A.labels.inj _ _ (he.trans A.opposite.symm))

theorem Coverage.mark [IsCharP K 0] (cover : Coverage K) (h : noLines P) (hi : High P i)
    (hj : j ≠ i) (pr : Vec K → Triple K) (e : Others i)
    (C : Chart P i e (fun u => pr (P (e.index u)))) : Nonempty (Marked P i j pr) := by
  obtain ⟨m,hl,s,hs,g,hg,hr,t,M,ht,⟨hm,hp⟩,_⟩ := cover.center h C hi hj
  obtain ⟨w,hw⟩ := Classical.skolem.mp hp
  exact ⟨⟨m,reindex e hg,s,t,M,w,hr,hs,hl,ht,hm,fun u => (hw u).1,fun u => (hw u).2⟩⟩

/-- The label permutation sends the marked root to the opposite root, and
    identifies the other eleven entries by their original spatial labels. -/
structure Twins (P : Idx → Vec K) (i j : Idx) where
  left : Marked P i j dropA
  right : Marked P j i dropB
  sync : V → V
  inj : Function.Injective sync
  anchor : sync left.root = right.root
  agree : ∀ u, u ≠ left.root → right.labels.index (sync u) = left.labels.index u

theorem sync_exists (A : Marked P i j dropA) (B : Marked P j i dropB) :
    Nonempty (Twins P i j) := by
  have ex (u : V) : ∃ v, (u=A.root → v=B.root) ∧ (u≠A.root → B.labels.index v=A.labels.index u) := by
    by_cases hu : u=A.root
    · exact ⟨B.root,fun _ => rfl,fun f => False.elim (f hu)⟩
    · obtain ⟨v,hv⟩ := B.labels.onto _ (A.ne hu)
      exact ⟨v,fun f => False.elim (hu f),fun _ => hv⟩
  obtain ⟨g,hg⟩ := Classical.skolem.mp ex
  have ar := (hg A.root).1 rfl
  have eq (u : V) (hu : g u = B.root) : u=A.root := by
    by_cases hx : u=A.root
    · exact hx
    · have hq := (hg u).2 hx
      rw [hu,B.opposite] at hq
      exact False.elim (A.labels.mem u hq.symm)
  refine ⟨⟨A,B,g,?_,ar,fun u => (hg u).2⟩⟩
  intro u v he
  by_cases hu : u=A.root
  · exact hu.trans (eq v (he.symm.trans ((congrArg g hu).trans ar))).symm
  by_cases hv : v=A.root
  · exact (eq u (he.trans ((congrArg g hv).trans ar))).trans hv.symm
  exact A.labels.inj u v (((hg u).2 hu).symm.trans ((congrArg B.labels.index he).trans ((hg v).2 hv)))

theorem Coverage.twins [IsCharP K 0] (cover : Coverage K) (h : NormalizedPair P i j) :
    Nonempty (Twins P i j) := by
  obtain ⟨e⟩ := others_exist i
  obtain ⟨f⟩ := others_exist j
  obtain ⟨A⟩ := cover.mark h.lines h.highA h.ne.symm dropA e (h.chartA e)
  obtain ⟨B⟩ := cover.mark h.lines h.highB h.ne dropB f (h.chartB f)
  exact sync_exists A B

#print axioms Coverage.twins
end Circles.Space.Retained

