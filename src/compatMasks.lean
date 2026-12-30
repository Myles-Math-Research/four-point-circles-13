import compatEvents

/- SPDX-License-Identifier: MIT
   A natural number encodes a set of zero determinants in the lexicographic
   ordering of the 715 four-element subsets. A certificate may discard a row
   only on evidence of another zero row sharing a triple. -/
namespace Circles.Masks

abbrev I := Fin 715
abbrev J := Fin 13
abbrev Block := J × J × J × J

def rows : List Block :=
  (List.finRange 13).flatMap fun i =>
    ((List.finRange 13).filter fun j => i < j).flatMap fun j =>
      ((List.finRange 13).filter fun k => j < k).flatMap fun k =>
        ((List.finRange 13).filter fun l => k < l).map fun l => (i,j,k,l)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem rows_length : rows.length = 715 := by decide

def row (r : I) : Block := rows.get (Fin.cast rows_length.symm r)
def member (u : J) (q : Block) :=
  u = q.1 ∨ u = q.2.1 ∨ u = q.2.2.1 ∨ u = q.2.2.2
def near (r s : I) : Prop :=
  ∃ i j k, (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
    member i (row r) ∧ member j (row r) ∧ member k (row r) ∧
    member i (row s) ∧ member j (row s) ∧ member k (row s)
def marked (mask : Nat) (i : I) := mask.testBit i.val = true

def clear (mask i : Nat) := mask ^^^ (1 <<< i)

def fits : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k+1, mask => mask == 0 || fits k (mask &&& (mask - 1))

theorem keep {m i j : Nat} (h : i ≠ j) (hi : m.testBit i = true) :
    (clear m j).testBit i = true := by
  rw [clear, Nat.testBit_xor, hi, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp [Ne.symm h]

theorem one_loss {m i j : Nat} (hi : m.testBit i = true)
    (hj : m.testBit j = true) (ki : (m-1).testBit i = false)
    (kj : (m-1).testBit j = false) : i = j := by
  induction i generalizing m j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      simp [Nat.testBit_zero] at hi
      rw [Nat.testBit_succ] at hj kj
      rw [show (m-1)/2 = m/2 by omega,hj] at kj
      contradiction
  | succ i ih =>
    cases j with
    | zero =>
      simp [Nat.testBit_zero] at hj
      rw [Nat.testBit_succ] at hi ki
      rw [show (m-1)/2 = m/2 by omega,hi] at ki
      contradiction
    | succ j =>
      rw [Nat.testBit_succ] at hi hj ki kj
      by_cases h : (m-1)/2 = m/2
      · rw [h,hi] at ki
        contradiction
      rw [show (m-1)/2 = m/2-1 by omega] at ki kj
      exact congrArg Nat.succ (ih hi hj ki kj)

theorem fits_count (k m : Nat) (P : I → Prop)
    (h : ∀ i, P i → marked m i) (ok : fits k m = true) : count P ≤ k := by
  induction k generalizing m P with
  | zero =>
    have hem : m = 0 := by simpa [fits] using ok
    subst m
    have he : ∀ i, ¬ P i := fun i hi => by
      have q := h i hi
      simp [marked] at q
    rw [count_empty _ he]
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hem : m = 0
    · subst m
      have he : ∀ i, ¬ P i := fun i hi => by
        have q := h i hi
        simp [marked] at q
      rw [count_empty _ he]
      exact Nat.zero_le _
    have ok' : fits k (m &&& (m-1)) = true := by simpa [fits, hem] using ok
    by_cases top : ∃ i, P i ∧ (m-1).testBit i.val = false
    · obtain ⟨i,hi,ht⟩ := top
      have hdel : ∀ j, j ≠ i ∧ P j → marked (m &&& (m-1)) j := by
        intro j hj
        have he : (m-1).testBit j.val ≠ false :=
          fun e => hj.1 (Fin.ext (one_loss (h j hj.2) (h i hi) e ht))
        unfold marked
        rw [Nat.testBit_and,h j hj.2,Bool.true_and]
        simpa using he
      rw [← count_erase P i hi]
      exact Nat.succ_le_succ (ih _ _ hdel ok')
    · have hdel : ∀ j, P j → marked (m &&& (m-1)) j := by
        intro j hj
        unfold marked
        rw [Nat.testBit_and,h j hj,Bool.true_and]
        have he : (m-1).testBit j.val ≠ false := fun e => top ⟨j,hj,e⟩
        simpa using he
      exact Nat.le_succ_of_le (ih _ _ hdel ok')

abbrev Clash := I × I × J × J × J


def tag (q : Block) : Nat :=
  2^q.1.val ||| 2^q.2.1.val ||| 2^q.2.2.1.val ||| 2^q.2.2.2.val

def pack : List Block → Nat
  | [] => 0
  | q :: qs => tag q ||| (pack qs <<< 13)

theorem tag_test (q : Block) (k : Nat) : (tag q).testBit k = true ↔
    (q.1.val = k ∨ q.2.1.val = k ∨ q.2.2.1.val = k ∨ q.2.2.2.val = k) := by
  simp [tag,Nat.testBit_or,Nat.testBit_two_pow,or_assoc]

theorem pack_test (L : List Block) (r : Fin L.length) (i : J) :
    (pack L).testBit (13*r.val+i.val) = true ↔ member i (L.get r) := by
  induction L with
  | nil => exact Fin.elim0 r
  | cons q qs ih =>
    cases r using Fin.cases with
    | zero =>
      rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,tag_test]
      simp [show ¬ i.val ≥ 13 by omega,member,Fin.ext_iff,eq_comm]
    | succ r =>
      rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,tag_test]

      have rem : 13*r.succ.val+i.val-13 = 13*r.val+i.val := by simp; omega
      rw [rem, Bool.and_eq_true, ih]
      simp
      constructor
      · rintro (h|h)
        · omega
        · exact h.2
      · exact fun h => .inr ⟨by omega,h⟩

def packed : Nat := 0x7803a01b00b803c03901a80b403a033015806c04e01700780e206902c80e40ca05501a813405a01d031814c06604b015806c08e02700b803c0e106882c40e20c905481a413205901c831414a06504a815406a08d02680b403a0c3051818c126053019822c09602b00d821c08e02700b803c1c10d085841c21910a883442620b103886242920c909482a40d211904c81640721850a2831424a0a5032845412a05501a843411a04d0168074306143061848c146063089824c0a6033085822c09602b00d841c10e047013805c01e1c08d045821c11908a843422610b083846222910c889442a20d111884c41620711848a243122490a4832445212905481a443211904c8164072305142861448a145062889424a0a5032885422a09502a80d441a10d046813405a01d1818a0c3062430a1830c446123051818c426113049814c06620b085822c09602b00d881c20e087023809c02e00f1c04d025811c09904a823412608b043826212908c849422a10d091844c21610709844a223112488a4432245112885441a243111884c4162071304942461248914486248922490a4832485222909482a40d241910c846413205901c9814a0a3052428a1430a445122851418a425112849414a06520a885422a09502a80d481a20d086823409a02d00e980ca063032418a0c306443121850c186423111848c146063209884c22609302980cc81620b085822c09602b00d901c40e107043811c04e0170079c02d015809c05902a81340a604b02381620a904c829412a08d051824c11608705842a21310a484a4232145092845421a143091844c2161070b04542261148894446228912488a4432285122889442a20d141890c446213105881c5812a09304a424a1230944492245121894249124492149064a0a485222909482a40d281920c886423209902c80e580aa05302a414a0a305442921450a185422911448a145062a09484a22509282940ca81520a885422a09502a80d501a40d106843411a04d0168075806a03301a40ca06303441920c506183421910c486143061a08c846223091828c0c6813209884c22609302980cd01640b105842c11604b015806d00e407103841c10e047013805c01ee00e806c02e01c80d405a033015809c07103481640ca055026818c0a604b02381c20d10588324152099062829412a08d061828c12608b04383821a10b086442a21310c485242521190c2851424a115086860c286123089842c20e1c08d04582321150898462229112888c461228912488a4432305142891444a2151068c0c506243111884c4162071c04d02581320950498262129092848c261128892448a243130494249124492149064c0a505242911484a415206980ca06483221908c82640b2039c02d01580b205502981620a9052828c1610a8852428a1430b045422911448a145062c09504a425112849414a06580aa05482a21508a82540aa035806a03481a20d086823409a02d00ee00e806c03901a80cc07103481940c607083441920c506183821a10c8862430a1830e046823211888c2460a3031c04d026413109844c126053019c02d01640b105842c11604b015806e00e807203881c20e087023809c02e00f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed_eq : packed = pack rows := by decide +kernel

def hits (i : J) (r : I) : Bool :=
  packed.testBit (13*r.val+i.val)

def valid (m : Nat) (e : Clash) :=
  let (r,s,i,j,k) := e
  r != s && m.testBit s.val && i != j && i != k && j != k &&
    hits i r && hits j r && hits k r && hits i s && hits j s && hits k s

def trim (m : Nat) : List Clash → Nat
  | [] => m
  | e :: es => clear (trim m es) e.1.val

set_option maxRecDepth 8192 in
theorem hits_spec (i : J) (r : I) : hits i r = true ↔ member i (row r) := by
  rw [hits,packed_eq]
  exact pack_test rows (Fin.cast rows_length.symm r) i

theorem blocked {m : Nat} {e : Clash} (h : valid m e = true) :
    ¬ Events.single near (marked m) e.1 := by
  rcases e with ⟨r,s,i,j,k⟩
  simp only [valid,Bool.and_eq_true,bne_iff_ne,hits_spec] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrs,hs⟩,hij⟩,hik⟩,hjk⟩,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  intro he
  exact he.2 s hrs.symm ⟨i,j,k,⟨hij,hik,hjk⟩,a,b,c,d,e,f⟩ hs

theorem after_trim {m : Nat} {es : List Clash} (h : es.all (valid m) = true)
    {i : I} (hi : Events.single near (marked m) i) : marked (trim m es) i := by
  induction es with
  | nil => exact hi.1
  | cons e es ih =>
    have both := Bool.and_eq_true_iff.mp h
    have ne : i.val ≠ e.1.val := by
      intro he
      have same : i = e.1 := Fin.ext he
      exact blocked both.1 (same ▸ hi)
    exact keep ne (ih both.2)

abbrev Entry := Nat × List Clash

def verify (k : Nat) (e : Entry) :=
  e.2.all (valid e.1) && fits k (trim e.1 e.2)

theorem valid_bound {k : Nat} {e : Entry} (h : verify k e = true) :
    Events.score near (marked e.1) ≤ k := by
  have both := Bool.and_eq_true_iff.mp h
  exact fits_count _ _ _ (fun _ hi => after_trim both.1 hi) both.2

theorem bound_batch {k : Nat} {es : List Entry} (h : es.all (verify k) = true)
    (e : Entry) (he : e ∈ es) : Events.score near (marked e.1) ≤ k :=
  valid_bound (List.all_eq_true.mp h e he)

#print axioms valid_bound
end Circles.Masks
