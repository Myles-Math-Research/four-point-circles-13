import CirclesModel

namespace Circles

structure Quad where
  a : Fin 13
  b : Fin 13
  c : Fin 13
  d : Fin 13
  deriving DecidableEq, Repr

def Quad.good (q : Quad) : Prop :=
  q.a + q.b + q.c + q.d = 0 ∧ q.a < q.b ∧ q.b < q.c ∧ q.c < q.d

def Quad.has (q : Quad) (i : Fin 13) : Prop :=
  i = q.a ∨ i = q.b ∨ i = q.c ∨ i = q.d

instance (q : Quad) : Decidable q.good := by
  unfold Quad.good
  infer_instance

instance (q : Quad) (i : Fin 13) : Decidable (q.has i) := by
  unfold Quad.has
  infer_instance

end Circles
