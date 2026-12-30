import CirclesCount
import CirclesGeometry

/- The univariate part of the double-projection calculation.
   A row is indexed by a four-subset. Its test is the cleared determinant.
   Different rows are neighbours when they share a triple.
   A nonzero test polynomial may have repeated factors.
   Factors that never vanish at admissible parameters enter the residual. -/
namespace Circles.Events
open Coord Inversion

variable {K : Type} [Coord K] {n m : Nat}

/-- Coefficients from constant to leading. -/
def eval (x : K) : List K → K
  | [] => 0
  | a :: p => a + x * eval x p

def prodAt (F : Fin m → List K) (x : K) : List (Fin m) → K
  | [] => 1
  | i :: is => eval x (F i) * prodAt F x is

/-- Indices are independent of the value queried. -/
structure Chart (K : Type) (n m : Nat) where
  allowed : K → Prop
  test : Fin n → K → K
  fixed : Fin n → Prop
  factor : Fin m → List K
  parts : Fin n → List (Fin m)
  residual : Fin n → K → K

def support (D : Chart K n m) (x : K) (i : Fin n) := D.test i x = 0

def extra (D : Chart K n m) (f : Fin m) (i : Fin n) := D.fixed i ∨ f ∈ D.parts i

def single (near : Fin n → Fin n → Prop) (P : Fin n → Prop) (i : Fin n) :=
  P i ∧ ∀ j, j ≠ i → near i j → ¬P j

noncomputable def score (near : Fin n → Fin n → Prop) (P : Fin n → Prop) :=
  count (single near P)

/-- Target fixed before using factorization. The domain and the tests are arbitrary. -/
def Bound (D : Chart K n m) (near : Fin n → Fin n → Prop) (b : Nat) :=
  ∀ x, D.allowed x → score near (support D x) ≤ b

/-- All requirements are equalities of functions or nonvanishing conditions.
    A pair of coprime factors can be separated by a Bezout identity over K. -/
structure Certificate (D : Chart K n m) : Prop where
  fixedZero : ∀ i, D.fixed i → ∀ x, D.test i x = 0
  factorization : ∀ i, ¬ D.fixed i → ∀ x,
    D.test i x = D.residual i x * prodAt D.factor x (D.parts i)
  residualNZ : ∀ i, ¬ D.fixed i → ∀ x, D.allowed x → D.residual i x ≠ 0
  bezout : ∀ f g, f ≠ g → ∃ u v : List K, ∀ x,
    eval x u * eval x (D.factor f) + eval x v * eval x (D.factor g) = 1

theorem prod_zero (F : Fin m → List K) (x : K) (L : List (Fin m)) :
    prodAt F x L = 0 ↔ ∃ i ∈ L, eval x (F i) = 0 := by
  induction L with
  | nil =>
    constructor
    · intro h
      exact (one_ne_zero h).elim
    · rintro ⟨i,hi,_⟩
      cases hi
  | cons i L ih =>
    rw [prodAt]
    constructor
    · intro h
      by_cases hi : eval x (F i) = 0
      · exact ⟨i, List.mem_cons_self, hi⟩
      · have h₀ := cancel_left hi (h.trans (mul_zero _).symm)
        obtain ⟨j,hj,hz⟩ := ih.mp h₀
        exact ⟨j,List.mem_cons_of_mem i hj,hz⟩
    · rintro ⟨j,hj,hz⟩
      rcases List.mem_cons.mp hj with e | e
      · subst j
        rw [hz, zero_mul]
      · rw [ih.mpr ⟨j,e,hz⟩, mul_zero]

variable {D : Chart K n m}

theorem zeros (C : Certificate D) (x : K) (hx : D.allowed x) (i : Fin n) :
    support D x i ↔ D.fixed i ∨ ∃ f ∈ D.parts i, eval x (D.factor f) = 0 := by
  unfold support
  by_cases h : D.fixed i
  · exact ⟨fun _ => .inl h, fun _ => C.fixedZero i h x⟩
  rw [C.factorization i h, ← prod_zero]
  constructor
  · intro e
    exact .inr (cancel_left (C.residualNZ i h x hx) (e.trans (mul_zero _).symm))
  · rintro (e|e)
    · exact (h e).elim
    · rw [e,mul_zero]

theorem unique_factor (C : Certificate D) {x : K} {f g : Fin m}
    (hf : eval x (D.factor f) = 0) (hg : eval x (D.factor g) = 0) : f = g := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,v,huv⟩ := C.bezout f g h
  have e := huv x
  rw [hf,hg,mul_zero,mul_zero,add_zero] at e
  exact one_ne_zero e.symm

/-- All row zeros at a single admissible parameter are governed by a common
    factor. No row-wise maximization is needed. -/
theorem support_cases (C : Certificate D) (x : K) (hx : D.allowed x) :
    support D x = D.fixed ∨ ∃ f, support D x = extra D f := by
  by_cases h : ∃ f, eval x (D.factor f) = 0
  · obtain ⟨f,hf⟩ := h
    refine .inr ⟨f,funext fun i => propext ?_⟩
    rw [zeros C x hx i]
    constructor
    · rintro (e|⟨g,hg,hz⟩)
      · exact .inl e
      · have he := unique_factor C hf hz
        exact .inr (he.symm ▸ hg)
    · rintro (e|e)
      · exact .inl e
      · exact .inr ⟨f,e,hf⟩
  · left
    refine funext fun i => propext ?_
    rw [zeros C x hx i]
    constructor
    · rintro (e|⟨f,_,hf⟩)
      · exact e
      · exact (h ⟨f,hf⟩).elim
    · exact Or.inl

theorem bound_all (C : Certificate D) (near : Fin n → Fin n → Prop) (b : Nat)
    (generic : score near D.fixed ≤ b) (exceptional : ∀ f, score near (extra D f) ≤ b) :
    Bound D near b := by
  intro x hx
  rcases support_cases C x hx with e | ⟨f,e⟩
  · rw [e]
    exact generic
  · rw [e]
    exact exceptional f

theorem accepted (D : Chart K 715 m) (near : Fin 715 → Fin 715 → Prop)
    (C : Certificate D) (generic : score near D.fixed ≤ 53)
    (exceptional : ∀ f, score near (extra D f) ≤ 53) :
    Bound D near 53 := bound_all C near 53 generic exceptional

#print axioms support_cases
#print axioms accepted
end Circles.Events
