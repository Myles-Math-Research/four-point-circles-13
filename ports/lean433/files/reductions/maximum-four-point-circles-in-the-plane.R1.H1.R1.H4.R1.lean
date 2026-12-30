import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1
namespace OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H4_R1
def H1 : Prop :=
  let V := Fin 12
  ∀ T : List (V × V × V), T.length = 19 →
  (∀ i j k, (i,j,k) ∈ T → i<j ∧ j<k) →
  let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
  U.Nodup →
  ∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 7 ∧
    ∀ i j : V, i < j → ((0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000c80180300808000021082208040408000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
      (u i,u j) ∉ U ∧ (u j,u i) ∉ U)
def H2 : Prop :=
  let V := Fin 12
  ∀ p : V → ℝ × ℝ × ℝ,
  (∀ i j, i ≠ j → ∀ r : ℝ, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
  let D := fun (a b c : ℝ × ℝ × ℝ) =>
    (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
  let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
  ∀ T : List (V × V × V), T.length = 19 →
  (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
  let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
  U.Nodup →
  (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
    ∀ i j : V, i < j → ((0x21082208040408000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
      (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
  False
def H3 : Prop :=
  let V := Fin 12
  ∀ p : V → ℝ × ℝ × ℝ,
  (∀ i j, i ≠ j → ∀ r : ℝ, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
  let D := fun (a b c : ℝ × ℝ × ℝ) =>
    (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
  let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
  ∀ T : List (V × V × V), T.length = 19 →
  (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
  let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
  U.Nodup →
  (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
    ∀ i j : V, i < j → ((0x3200600c020200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
      (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
  ∃ r ∈ ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] : List Nat), ∃ f : V → V, Function.Injective f ∧
  ∀ a : Nat, a < 19 →
    let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
    E (d 8) (d 4) (d 0)
def H4 : Prop :=
  let V := Fin 12
  ∀ p : V → ℝ × ℝ × ℝ,
  (∀ i j, i ≠ j → ∀ r : ℝ, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
  let D := fun (a b c : ℝ × ℝ × ℝ) =>
    (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
  let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
  ∀ T : List (V × V × V), T.length = 19 →
  (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
  let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
  U.Nodup →
  (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 5 ∧
    ∀ i j : V, i < j → ((0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
      (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
  ∃ r ∈ ([0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012] : List Nat), ∃ f : V → V, Function.Injective f ∧
  ∀ a : Nat, a < 19 →
    let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
    E (d 8) (d 4) (d 0)
theorem slice {d e a k b : Nat}
    (equality : (d >>> (66*a)) % 2^(66*k) = e)
    (lo : a ≤ b) (hi : b < a+k) (i j : Fin 12) (lt : i < j) :
    e.testBit (66*(b-a)+j.val*(j.val-1)/2+i.val) =
    d.testBit (66*b+j.val*(j.val-1)/2+i.val) := by
  have sq : j.val * (j.val - 1) ≤ 11 * 10 := Nat.mul_le_mul (by omega) (by omega)
  have bound : 66*(b-a)+j.val*(j.val-1)/2+i.val < 66*k := by omega
  rw [← equality, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true bound, Bool.true_and]
  congr 1
  omega

theorem containsAll {A B : List Nat} (h : A.all B.contains = true) :
    ∀ r ∈ A, r ∈ B :=
  fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)

theorem main : H1 → H2 → H3 → H4 → OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 p np D E T size shape U disj
  have sorted : ∀ i j k, (i,j,k) ∈ T → i<j ∧ j<k := by
    intro i j k hk
    exact ⟨((shape i j k).mp hk).1, ((shape i j k).mp hk).2.1⟩
  obtain ⟨u,hu,b,hb,graph⟩ := h1 T size sorted disj
  by_cases upper0 : b < 1
  · have eq : ((0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000c80180300808000021082208040408000 : Nat) >>> (66*0)) % 2^(66*1) = 0x21082208040408000 := by decide +kernel
    have lo : 0 ≤ b := by omega
    have hi : b < 0+1 := by omega
    have part := h2 p np T size shape disj
      ⟨u,hu,b-0,by omega,fun i j lt => by
        rw [slice eq lo hi i j lt]
        exact graph i j lt⟩
    exact part.elim
  by_cases upper1 : b < 2
  · have eq : ((0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000c80180300808000021082208040408000 : Nat) >>> (66*1)) % 2^(66*1) = 0x3200600c020200000 := by decide +kernel
    have lo : 1 ≤ b := by omega
    have hi : b < 1+1 := by omega
    have part := h3 p np T size shape disj
      ⟨u,hu,b-1,by omega,fun i j lt => by
        rw [slice eq lo hi i j lt]
        exact graph i j lt⟩
    obtain ⟨v,hv,rest⟩ := part
    have check : ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] : List Nat).all ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016,0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012] : List Nat).contains = true :=
      by decide +kernel
    exact ⟨v,containsAll check v hv,rest⟩
  have upper2 : b < 7 := hb
  · have eq : ((0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000c80180300808000021082208040408000 : Nat) >>> (66*2)) % 2^(66*5) = 0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000 := by decide +kernel
    have lo : 2 ≤ b := by omega
    have hi : b < 2+5 := by omega
    have part := h4 p np T size shape disj
      ⟨u,hu,b-2,by omega,fun i j lt => by
        rw [slice eq lo hi i j lt]
        exact graph i j lt⟩
    obtain ⟨v,hv,rest⟩ := part
    have check : ([0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012] : List Nat).all ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016,0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012] : List Nat).contains = true :=
      by decide +kernel
    exact ⟨v,containsAll check v hv,rest⟩
end OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H4_R1
