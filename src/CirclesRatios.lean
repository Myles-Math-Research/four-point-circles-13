import CirclesCharts
import exact
import exactNormalize

/- Signed determinants and cross ratios for the matched direction pencils.
   The brackets use exactly the order [i,b][c,a] and [i,a][c,b]. -/
namespace Circles.Ratios
open Lean.Grind General Ellipse ExactNormalize
variable {K I : Type} [Field K]

def det2 (v w : Point K) : K := v.1*w.2 - v.2*w.1
def norm2 (v : Point K) : K := v.1*v.1 + v.2*v.2
def transform (d v : Point K) : Point K := (det2 d v, d.1*v.1+d.2*v.2)
def flip (v : Point K) : Point K := (v.1, 0-v.2)
def times (k : K) (v : Point K) : Point K := (k*v.1,k*v.2)

theorem det_times (v w : Point K) (s t : K) :
    det2 (times s v) (times t w) = s*t*det2 v w := by
  simp only [times,det2]; grind

theorem det_transform (d v w : Point K) :
    det2 (transform d v) (transform d w) = -(norm2 d * det2 v w) := by
  simp only [transform,det2,norm2]; grind

theorem det_flip (v w : Point K) : det2 (flip v) (flip w) = -det2 v w := by
  simp only [flip,det2]; grind

theorem signed_pair {d u v y z : Point K} {s t a b : K} (hn : norm2 d ≠ 0)
    (hu : times s (transform d u) = times a (flip (transform d y)))
    (hv : times t (transform d v) = times b (flip (transform d z))) :
    s*t*det2 u v = -(a*b*det2 y z) := by
  have eq : det2 (times s (transform d u)) (times t (transform d v)) =
      det2 (times a (flip (transform d y))) (times b (flip (transform d z))) := by rw [hu,hv]
  rw [det_times,det_times,det_transform,det_flip,det_transform] at eq
  grind

theorem weight {s t a b x y : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (he : s*t*x = -(a*b*y)) : x = -(a/s*(b/t)*y) := by
  have h₁ : a/s*s = a := Field.div_mul_cancel hs
  have h₂ : b/t*t = b := Field.div_mul_cancel ht
  have h₃ : s*t*(x + a/s*(b/t)*y) = 0 := by
    calc
      _ = s*t*x + (a/s*s)*(b/t*t)*y := by grind
      _ = 0 := by rw [h₁,h₂,he]; grind
  grind

def xCoord (B : I → I → K) (a b c i : I) := B i b * B c a
def yCoord (B : I → I → K) (a b c i : I) := B i a * B c b

structure Same (L R : I → I → K) where
  f : I → K
  nz : ∀ i, f i ≠ 0
  eq : ∀ i j, L i j = -(f i * f j * R i j)

variable {L R : I → I → K}

theorem Same.block (h : Same L R) (i j : I) : L i j = 0 ↔ R i j = 0 := by
  rw [h.eq]
  have := h.nz i
  have := h.nz j
  grind

theorem Same.scaling (h : Same L R) (a b c i : I) :
    ∃ k : K, k ≠ 0 ∧ xCoord L a b c i = k * xCoord R a b c i ∧
      yCoord L a b c i = k * yCoord R a b c i := by
  refine ⟨h.f i * h.f a * h.f b * h.f c,?_,?_,?_⟩
  · have hi := h.nz i
    have ha := h.nz a
    have hb := h.nz b
    have hc := h.nz c
    grind
  · unfold xCoord; rw [h.eq i b, h.eq c a]; grind
  · unfold yCoord; rw [h.eq i a, h.eq c b]; grind

theorem Same.ratio (h : Same L R) (a b c i : I) (hia : L i a ≠ 0) (hcb : L c b ≠ 0) :
    yCoord L a b c i ≠ 0 ∧ yCoord R a b c i ≠ 0 ∧
    xCoord L a b c i / yCoord L a b c i = xCoord R a b c i / yCoord R a b c i := by
  have hl : yCoord L a b c i ≠ 0 := by unfold yCoord; grind
  obtain ⟨k,hk,hx,hy⟩ := h.scaling a b c i
  have hr : yCoord R a b c i ≠ 0 := by grind
  refine ⟨hl,hr,?_⟩
  have h₁ : xCoord L a b c i / yCoord L a b c i * yCoord L a b c i = xCoord L a b c i :=
    Field.div_mul_cancel hl
  have h₂ : xCoord R a b c i / yCoord R a b c i * yCoord R a b c i = xCoord R a b c i :=
    Field.div_mul_cancel hr
  grind

/-- Ordinary chart determinant equals the bracket before any row normalization. -/
def affine (p : Point K) : V3 K := (p.1,p.2,1)

theorem affine_vol (o u v : Point K) :
    vol (affine o) (affine u) (affine v) =
      det2 (u.1-o.1,u.2-o.2) (v.1-o.1,v.2-o.2) := by
  simp only [vol,affine,det2]; grind

variable [IsCharP K 0] {an : Aniso K} {m : Nat} {x : Fin 13 → Point K}
    {r : Fin 13 → Fin m → Prop} {A B : Fin 13}
    (P : @Paired K (coord an) _ x r A B)

abbrev Label := {ij : Fin 12 × Fin 12 // @Paired.matching K (coord an) _ _ _ _ _ P ij.1 ij.2}

def Lpt (i : Fin 12) := letI := coord an; P.left.pt i
def Rpt (i : Fin 12) := letI := coord an; P.right.pt i

def left (i j : Label P) : K :=
  letI := coord an
  vol (affine (Lpt P P.u)) (affine (Lpt P i.val.1)) (affine (Lpt P j.val.1))

def right (i j : Label P) : K :=
  letI := coord an
  vol (affine (Rpt P P.v)) (affine (Rpt P i.val.2)) (affine (Rpt P j.val.2))

theorem same (h : @Family K (coord an) _ _ x r) : Nonempty (Same (left P) (right P)) := by
  letI := coord an
  let z (i : Label P) := x (P.left.labels.index i.val.1)
  let a (i : Label P) := norm2 ((z i).1-(x A).1,(z i).2-(x A).2)
  let b (i : Label P) := norm2 ((z i).1-(x B).1,(z i).2-(x B).2)
  have data (i : Label P) := @Paired.same_pencil K (coord an) _ _ _ _ _ P h _ _ i.property
  have ha (i : Label P) : a i ≠ 0 := (data i).2.2.2.1
  have hb (i : Label P) : b i ≠ 0 := (data i).2.2.2.2.1
  refine ⟨⟨fun i => b i / a i, ?_, ?_⟩⟩
  · intro i
    have e : b i / a i * a i = b i := Field.div_mul_cancel (ha i)
    have := hb i
    grind
  · intro i j
    apply weight (ha i) (ha j)
    unfold left right
    rw [affine_vol, affine_vol]
    exact signed_pair (d := ((x B).1-(x A).1,(x B).2-(x A).2))
      (data i).1 (data i).2.2.2.2.2 (data j).2.2.2.2.2

#print axioms signed_pair
#print axioms Same.ratio
#print axioms same
end Circles.Ratios

namespace Circles.Ratios
open Lean.Grind General Ellipse ExactNormalize
variable {K I : Type} [Field K]

structure Projective (L R : I → I → K) : Prop where
  zero_iff : ∀ i j, L i j = 0 ↔ R i j = 0
  sameXY : ∀ a b c i, ∃ k : K, k ≠ 0 ∧ xCoord L a b c i = k * xCoord R a b c i ∧
    yCoord L a b c i = k * yCoord R a b c i

variable {L R S : I → I → K}

theorem Same.projective (h : Same L R) : Projective L R := ⟨h.block,h.scaling⟩

theorem Projective.trans (u : Projective L R) (v : Projective R S) : Projective L S := by
  refine ⟨fun i j => (u.zero_iff i j).trans (v.zero_iff i j),?_⟩
  intro a b c i
  obtain ⟨k,hk,hx,hy⟩ := u.sameXY a b c i
  obtain ⟨l,hl,hx',hy'⟩ := v.sameXY a b c i
  exact ⟨k*l,by grind,by rw [hx,hx']; grind,by rw [hy,hy']; grind⟩

theorem Projective.symm (u : Projective L R) : Projective R L := by
  refine ⟨fun i j => (u.zero_iff i j).symm,?_⟩
  intro a b c i
  obtain ⟨k,hk,hx,hy⟩ := u.sameXY a b c i
  have := Field.mul_inv_cancel hk
  exact ⟨k⁻¹,by grind,by rw [hx]; grind,by rw [hy]; grind⟩

theorem Projective.ratio (h : Projective L R) (a b c i : I)
    (hia : L i a ≠ 0) (hcb : L c b ≠ 0) :
    yCoord L a b c i ≠ 0 ∧ yCoord R a b c i ≠ 0 ∧
    xCoord L a b c i / yCoord L a b c i = xCoord R a b c i / yCoord R a b c i := by
  have hl : yCoord L a b c i ≠ 0 := by unfold yCoord; grind
  obtain ⟨k,hk,hx,hy⟩ := h.sameXY a b c i
  have hr : yCoord R a b c i ≠ 0 := by grind
  refine ⟨hl,hr,?_⟩
  have h₁ : xCoord L a b c i / yCoord L a b c i * yCoord L a b c i = xCoord L a b c i :=
    Field.div_mul_cancel hl
  have h₂ : xCoord R a b c i / yCoord R a b c i * yCoord R a b c i = xCoord R a b c i :=
    Field.div_mul_cancel hr
  grind

def bracket (o : V3 K) (p : I → V3 K) (i j : I) := vol o (p i) (p j)

/-- Row scales and changes of projective frame can be different in the two charts. -/
theorem Projective.change (o : V3 K) (p : I → V3 K)
    (M : Matrix3 K) (s : K) (t : I → K) (hm : det3 M ≠ 0)
    (hs : s ≠ 0) (ht : ∀ i, t i ≠ 0) :
    Projective (bracket (rep M s o) (fun i => rep M (t i) (p i))) (bracket o p) := by
  constructor
  · intro i j
    unfold bracket
    rw [rep_vol]
    have hi := ht i
    have hj := ht j
    grind
  · intro a b c i
    refine ⟨s*s*det3 M*det3 M*t a*t b*t c*t i,?_,?_,?_⟩
    · have ha := ht a
      have hb := ht b
      have hc := ht c
      have hi := ht i
      grind
    · unfold xCoord bracket
      rw [rep_vol,rep_vol]
      grind
    · unfold yCoord bracket
      rw [rep_vol,rep_vol]
      grind

theorem Projective.pivot (h : Projective L R) (a b c i : I)
    (hca : L c a ≠ 0) (hcb : L c b ≠ 0)
    (hblock : L i a = 0 → L i b ≠ 0) :
    (L i a = 0 → xCoord L a b c i ≠ 0 ∧ xCoord R a b c i ≠ 0) ∧
    (L i a ≠ 0 → yCoord L a b c i ≠ 0 ∧ yCoord R a b c i ≠ 0) := by
  obtain ⟨k,hk,hx,hy⟩ := h.sameXY a b c i
  constructor
  · intro e
    have h₀ := hblock e
    have hn : xCoord L a b c i ≠ 0 := by unfold xCoord; grind
    exact ⟨hn, by grind⟩
  · intro e
    exact ⟨(h.ratio a b c i e hcb).1,(h.ratio a b c i e hcb).2.1⟩

variable [IsCharP K 0] {an : Aniso K} {m : Nat} {x : Fin 13 → Point K}
    {r : Fin 13 → Fin m → Prop} {A B : Fin 13}
    (P : @Paired K (coord an) _ x r A B)

theorem transformed (h : @Family K (coord an) _ _ x r)
    (M N : Matrix3 K) (s t : K) (u v : Label P → K)
    (hm : det3 M ≠ 0) (hn : det3 N ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    letI := coord an
    Projective (bracket (rep M s (affine (Lpt P P.u)))
                         (fun i => rep M (u i) (affine (Lpt P i.val.1))))
               (bracket (rep N t (affine (Rpt P P.v)))
                         (fun i => rep N (v i) (affine (Rpt P i.val.2)))) := by
  letI := coord an
  obtain ⟨he⟩ := same P h
  have hl := Projective.change (affine (Lpt P P.u))
    (fun i : Label P => affine (Lpt P i.val.1)) M s u hm hs hu
  have hr := Projective.change (affine (Rpt P P.v))
    (fun i : Label P => affine (Rpt P i.val.2)) N t v hn ht hv
  exact (hl.trans he.projective).trans hr.symm

#print axioms Projective.ratio
#print axioms transformed
end Circles.Ratios

namespace Circles.Ratios
open Lean.Grind General Ellipse ExactNormalize
variable {K I : Type} [Field K]

def Noncollapsed (L : I → I → K) := ∀ i a b, L a b ≠ 0 → L i a = 0 → L i b ≠ 0

theorem Transport {L R : I → I → K} (h : Projective L R) (hn : Noncollapsed L) :
    Noncollapsed R := by
  intro i a b hab hia hib
  exact hn i a b (fun e => hab ((h.zero_iff _ _).mp e))
    ((h.zero_iff _ _).mpr hia) ((h.zero_iff _ _).mpr hib)

theorem two_lines (i a b : Point K) (hi : i ≠ (0,0))
    (hab : det2 a b ≠ 0) (hia : det2 i a = 0) : det2 i b ≠ 0 := by
  intro hib
  unfold det2 at *
  have hf : i.1 * (a.1*b.2-a.2*b.1) = 0 := by grind
  have hg : i.2 * (a.1*b.2-a.2*b.1) = 0 := by grind
  grind

variable [IsCharP K 0] {an : Aniso K} {m : Nat} {x : Fin 13 → Point K}
    {r : Fin 13 → Fin m → Prop} {A B : Fin 13}
    (P : @Paired K (coord an) _ x r A B)

theorem noncollapsed (h : @Family K (coord an) _ _ x r) : Noncollapsed (left P) := by
  letI := coord an
  intro i a b hab hia
  unfold left at *
  rw [affine_vol] at hab hia ⊢
  exact two_lines _ _ _ (P.same_pencil h _ _ i.property).2.1 hab hia

/-- Actual pivots in the matching algorithm. It suffices to select distinct
    direction blocks a,b,c, without excluding repeated directions elsewhere. -/
theorem valid_pivots (h : @Family K (coord an) _ _ x r) (a b c i : Label P)
    (hab : left P a b ≠ 0) (hca : left P c a ≠ 0) (hcb : left P c b ≠ 0) :
    (left P i a = 0 →
      xCoord (left P) a b c i ≠ 0 ∧ xCoord (right P) a b c i ≠ 0) ∧
    (left P i a ≠ 0 →
      yCoord (left P) a b c i ≠ 0 ∧ yCoord (right P) a b c i ≠ 0 ∧
      xCoord (left P) a b c i / yCoord (left P) a b c i =
      xCoord (right P) a b c i / yCoord (right P) a b c i) := by
  obtain ⟨s⟩ := same P h
  exact ⟨(s.projective.pivot a b c i hca hcb (noncollapsed P h i a b hab)).1,
    fun e => s.ratio a b c i e hcb⟩

#print axioms valid_pivots
end Circles.Ratios
