/- SPDX-License-Identifier: MIT -/
import compatJData
import compatJTags
import CirclesJ
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Circles.P5
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Jcheck (c n d : Z) (i : Nat) : Bool :=
  let p := mul c
  let w := p n d
  let u := add (sub (p n n) w) (p d d)
  let v := p w (sub n d)
  checkTag c (pow c u 3) (pow c v 2) (label i)

def Model.tagCheck (m : Model) (r : V) (a b c d i : Nat) :=
  let p := mul m.modulus
  let f := m.polyBr r
  Jcheck m.modulus (p (f d a) (f c b)) (p (f d b) (f c a)) i

def Model.idCheck (m : Model) (r : V) (q : JRow) : Bool :=
  let (a,b,c,d,i) := q
  decide (a < b ∧ b < c ∧ c < d ∧ d < (m.blocks r).length ∧
          m.free = false ∧ i < labels.length) && m.tagCheck r a b c d i

def Tables : List Model := [
  .c18_1673,.c18_2498,.c18_2527,.c18_2528,.c18_2587,.c18_2588,
  .c18_4701,.c18_5241,.c18_5243,.c18_5253,.c18_6056,.c18_8302,
  .c18_9099,.c18_9772,.c19_238,.c19_488,.c19_491]

theorem Model.inTables (m : Model) : m ∈ Tables := by
  cases m <;> simp [Tables]

def idChecks := Tables.all fun m => (List.finRange 12).all fun r =>
  (m.ids r).all (m.idCheck r)

theorem id_replay : idChecks = true := by native_decide

variable {m n : Model} {r s : V} {a b c d e f g h i j : Nat}

theorem Model.tagged (hq : (a,b,c,d,i) ∈ m.ids r) :
    (a < b ∧ b < c ∧ c < d ∧ d < (m.blocks r).length ∧ m.free = false ∧ i < labels.length) ∧
    m.tagCheck r a b c d i = true := by
  have chk := id_replay
  unfold idChecks at chk
  have k := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp chk m m.inTables)
    r (List.mem_finRange r)) _ hq
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp k
  exact ⟨of_decide_eq_true p,q⟩

theorem Model.id_valid (hq : (a,b,c,d,i) ∈ m.ids r) :
    a < b ∧ b < c ∧ c < d ∧ d < (m.blocks r).length := by
  obtain ⟨⟨a,b,c,d,_,_⟩,_⟩ := Model.tagged hq
  exact ⟨a,b,c,d⟩

variable {K : Type} [Field K] [IsCharP K 0] {t u : K}

theorem Jcheck_sound {M N D : Z} {X Y L : K}
    (hv : P5.Valid M t) (ht : t ≠ 0) (hl : L ≠ 0)
    (hex : eval t N = L*X) (hey : eval t D = L*Y)
    (hn : (X*Y*(X-Y))^2 ≠ 0) (h : Jcheck M N D i = true) :
    hasTag (label i) (jratio X Y) := by
  have q : (X^2-X*Y+Y^2)^3 = jratio X Y * (X*Y*(X-Y))^2 :=
    (Field.div_mul_cancel hn).symm
  unfold Jcheck at h
  apply checkTag_sound hv ht _ _ h
  · simp only [eval_pow hv,eval_mul hv,eval_sub,hex,hey]
    grind
  · simp only [eval_pow hv,eval_mul hv,eval_sub,eval_add,hex,hey]
    grind

theorem Model.tag_sound (ht : m.admissible t) (hq : (a,b,c,d,i) ∈ m.ids r) :
    i < labels.length ∧ hasTag (label i) (m.jval r t a b c d) := by
  obtain ⟨⟨ha,hb,hc,hd,hf,hi⟩,ck⟩ := Model.tagged hq
  let A : m.Dir r := ⟨a,by omega⟩
  let B : m.Dir r := ⟨b,by omega⟩
  let C : m.Dir r := ⟨c,by omega⟩
  let D : m.Dir r := ⟨d,hd⟩
  have distinct : [A,B,C,D].Nodup := by
    simp [A,B,C,D]; omega
  have hne := Model.jden m r t ht A B C D distinct
  obtain ⟨hv,hx⟩ := Model.valid_arg ht.1 hf
  have nf := Model.factor_ne (K:=K) m
  refine ⟨hi, Jcheck_sound (L:=(m.factor (K:=K))^6) hv hx (by grind) ?_ ?_ hne ck⟩
  all_goals
    rw [eval_mul hv, Model.eval_br ht.1 hf, Model.eval_br ht.1 hf]
    try dsimp only [A,B,C,D]
    grind

theorem Model.same_id {m n : Model} {r s : V} {t u : K} {a b c d e f g h i j : Nat}
    (hm : m.admissible t) (hn : n.admissible u)
    (ha : (a,b,c,d,i) ∈ m.ids r) (hb : (e,f,g,h,j) ∈ n.ids s)
    (eq : m.jval r t a b c d = n.jval s u e f g h) : i = j := by
  obtain ⟨hi,h1⟩ := Model.tag_sound hm ha
  obtain ⟨hj,h2⟩ := Model.tag_sound hn hb
  rw [eq] at h1
  exact single_tag hi hj h1 h2

#print axioms id_replay
#print axioms Model.id_valid
#print axioms Model.same_id
end Circles.Space.Retained

