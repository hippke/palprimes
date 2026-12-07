import B3Block.SkelFar

/-! # Skeleton, the polynomial hypothesis at `H = 8`: BT section 4 -/

set_option linter.style.longLine false

open Finset

namespace B3Block

/-- Chebyshev polynomials as functions, degrees 0 to 8. -/
def ch : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, c => c
  | 2, c => 2 * c ^ 2 - 1
  | 3, c => 4 * c ^ 3 - 3 * c
  | 4, c => 8 * c ^ 4 - 8 * c ^ 2 + 1
  | 5, c => 16 * c ^ 5 - 20 * c ^ 3 + 5 * c
  | 6, c => 32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1
  | 7, c => 64 * c ^ 7 - 112 * c ^ 5 + 56 * c ^ 3 - 7 * c
  | 8, c => 128 * c ^ 8 - 256 * c ^ 6 + 160 * c ^ 4 - 32 * c ^ 2 + 1
  | _, _ => 0

lemma cos_nat (I : AllItems) (θ : ℝ) (d : ℕ) (hd : d ≤ 8) : Real.cos ((d : ℝ) * θ) = ch d (Real.cos θ) := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := I.A02 θ
  interval_cases d <;> simp [ch, h2, h3, h4, h5, h6, h7, h8]

lemma cos_diff (I : AllItems) (θ : ℝ) (k l : ℕ) (hk : k ≤ 8) (hl : l ≤ 8) :
    Real.cos (((k : ℝ) - (l : ℝ)) * θ) = ch ((k - l) + (l - k)) (Real.cos θ) := by
  rcases le_total l k with h | h
  · rw [← cos_nat I θ _ (by omega), Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  · rw [← cos_nat I θ _ (by omega), Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, ← Real.cos_neg]
    congr 1; ring

/-- `|P|²` in terms of `c = cos θ`. -/
lemma modsq8 (I : AllItems) (z : Fin 9 → ℝ) (θ : ℝ) :
    ‖trigP (H := 8) z θ‖ ^ 2 = ∑ k : Fin 9, ∑ l : Fin 9,
      z k * z l * ch (((k : ℕ) - (l : ℕ)) + ((l : ℕ) - (k : ℕ))) (Real.cos θ) := by
  rw [I.A01 8 z θ]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [cos_diff I θ k l (by have := k.2; omega) (by have := l.2; omega)]

lemma modsq8' (I : AllItems) (z : Fin 9 → ℝ) (θ : ℝ) (c : ℝ) (hc : c = Real.cos θ) :
    ‖trigP (H := 8) z θ‖ ^ 2 =
      (z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 + z 4 * z 4 + z 5 * z 5 + z 6 * z 6 + z 7 * z 7 + z 8 * z 8)
      + 2 * (z 0 * z 1 + z 1 * z 2 + z 2 * z 3 + z 3 * z 4 + z 4 * z 5 + z 5 * z 6 + z 6 * z 7 + z 7 * z 8) * c
      + 2 * (z 0 * z 2 + z 1 * z 3 + z 2 * z 4 + z 3 * z 5 + z 4 * z 6 + z 5 * z 7 + z 6 * z 8) * (2 * c ^ 2 - 1)
      + 2 * (z 0 * z 3 + z 1 * z 4 + z 2 * z 5 + z 3 * z 6 + z 4 * z 7 + z 5 * z 8) * (4 * c ^ 3 - 3 * c)
      + 2 * (z 0 * z 4 + z 1 * z 5 + z 2 * z 6 + z 3 * z 7 + z 4 * z 8) * (8 * c ^ 4 - 8 * c ^ 2 + 1)
      + 2 * (z 0 * z 5 + z 1 * z 6 + z 2 * z 7 + z 3 * z 8) * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c)
      + 2 * (z 0 * z 6 + z 1 * z 7 + z 2 * z 8) * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1)
      + 2 * (z 0 * z 7 + z 1 * z 8) * (64 * c ^ 7 - 112 * c ^ 5 + 56 * c ^ 3 - 7 * c)
      + 2 * (z 0 * z 8) * (128 * c ^ 8 - 256 * c ^ 6 + 160 * c ^ 4 - 32 * c ^ 2 + 1) := by
  rw [modsq8 I z θ, ← hc]
  have nine : ∀ g : Fin 9 → ℝ, ∑ k, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := fun g => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
  simp only [nine]
  have v : ((0 : Fin 9) : ℕ) = 0 ∧ ((1 : Fin 9) : ℕ) = 1 ∧ ((2 : Fin 9) : ℕ) = 2 ∧ ((3 : Fin 9) : ℕ) = 3 ∧
    ((4 : Fin 9) : ℕ) = 4 ∧ ((5 : Fin 9) : ℕ) = 5 ∧ ((6 : Fin 9) : ℕ) = 6 ∧ ((7 : Fin 9) : ℕ) = 7 ∧
    ((8 : Fin 9) : ℕ) = 8 := by decide
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := v
  simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  norm_num only [ch]
  ring

lemma digitF_le_of (_I : AllItems) (z : Fin 9 → ℝ) (Q : ℝ → ℝ) (hQ : Majorises Q)
    (h : ∀ θ, ‖trigP (H := 8) z θ‖ ^ 2 = Q (Real.cos θ)) (θ : ℝ) : digitF θ ≤ ‖trigP (H := 8) z θ‖ ^ 2 := by
  rw [h θ]
  exact hQ _ (Real.neg_one_le_cos θ) (Real.cos_le_one θ)

lemma modW1 (I : AllItems) (θ : ℝ) : ‖trigP (H := 8) zW1 θ‖ ^ 2 = QW1 (Real.cos θ) := by
  have e0 : zW1 0 = 0 := rfl
  have e1 : zW1 1 = 0 := rfl
  have e2 : zW1 2 = 0 := rfl
  have e3 : zW1 3 = 27 / 200 := rfl
  have e4 : zW1 4 = 73 / 100 := rfl
  have e5 : zW1 5 = 27 / 200 := rfl
  have e6 : zW1 6 = 0 := rfl
  have e7 : zW1 7 = 0 := rfl
  have e8 : zW1 8 = 0 := rfl
  rw [modsq8' I zW1 θ _ rfl, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  unfold QW1
  ring

lemma modW2 (I : AllItems) (θ : ℝ) : ‖trigP (H := 8) zW2 θ‖ ^ 2 = QW2 (Real.cos θ) := by
  have e0 : zW2 0 = 171228561 / 20000000000 := rfl
  have e1 : zW2 1 = 174188709 / 1250000000 := rfl
  have e2 : zW2 2 = 3546397311 / 5000000000 := rfl
  have e3 : zW2 3 = 550567527 / 4000000000 := rfl
  have e4 : zW2 4 = 5180259 / 625000000 := rfl
  have e5 : zW2 5 = -780039 / 10000000000 := rfl
  have e6 : zW2 6 = -6180309 / 2500000000 := rfl
  have e7 : zW2 7 = -10060503 / 20000000000 := rfl
  have e8 : zW2 8 = 0 := rfl
  rw [modsq8' I zW2 θ _ rfl, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  unfold QW2
  ring

lemma modW3 (I : AllItems) (θ : ℝ) : ‖trigP (H := 8) zW3 θ‖ ^ 2 = QW3 (Real.cos θ) := by
  have e0 : zW3 0 = 9180459 / 1000000000 := rfl
  have e1 : zW3 1 = -715775787 / 20000000000 := rfl
  have e2 : zW3 2 = 45942297 / 2500000000 := rfl
  have e3 : zW3 3 = 1536136803 / 10000000000 := rfl
  have e4 : zW3 4 = 2677793883 / 4000000000 := rfl
  have e5 : zW3 5 = 321956097 / 2000000000 := rfl
  have e6 : zW3 6 = 506645331 / 20000000000 := rfl
  have e7 : zW3 7 = -21141057 / 10000000000 := rfl
  have e8 : zW3 8 = 7980399 / 5000000000 := rfl
  rw [modsq8' I zW3 θ _ rfl, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  unfold QW3
  ring

lemma modW4 (I : AllItems) (θ : ℝ) : ‖trigP (H := 8) zW4 θ‖ ^ 2 = QW4 (Real.cos θ) := by
  have e0 : zW4 0 = 1502095101 / 10000000000 := rfl
  have e1 : zW4 1 = 12764018169 / 20000000000 := rfl
  have e2 : zW4 2 = 1011230559 / 5000000000 := rfl
  have e3 : zW4 3 = 511165557 / 10000000000 := rfl
  have e4 : zW4 4 = -275233761 / 4000000000 := rfl
  have e5 : zW4 5 = 149147457 / 4000000000 := rfl
  have e6 : zW4 6 = -214790739 / 20000000000 := rfl
  have e7 : zW4 7 = -60003 / 200000000 := rfl
  have e8 : zW4 8 = 25741287 / 20000000000 := rfl
  rw [modsq8' I zW4 θ _ rfl, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  unfold QW4
  ring

lemma modW5 (I : AllItems) (θ : ℝ) : ‖trigP (H := 8) zW5 θ‖ ^ 2 = QW5 (Real.cos θ) := by
  have e0 : zW5 0 = 5782869129 / 10000000000 := rfl
  have e1 : zW5 1 = 6883524159 / 20000000000 := rfl
  have e2 : zW5 2 = 638051901 / 5000000000 := rfl
  have e3 : zW5 3 = -1459292961 / 20000000000 := rfl
  have e4 : zW5 4 = 111465573 / 4000000000 := rfl
  have e5 : zW5 5 = -1380069 / 1250000000 := rfl
  have e6 : zW5 6 = -158667933 / 20000000000 := rfl
  have e7 : zW5 7 = 126146307 / 20000000000 := rfl
  have e8 : zW5 8 = -21661083 / 10000000000 := rfl
  rw [modsq8' I zW5 θ _ rfl, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  unfold QW5
  ring

lemma th_pos {e : ℝ} : 0 < q0 * Real.exp e :=
  mul_pos (by unfold q0; norm_num) (Real.exp_pos _)

theorem polyW (I : AllItems) : PolyHyp 8 digitF phiW thW := by
  intro p h1 h2
  have ht : 0 < thW := th_pos
  rcases le_total p (13 / 12) with a | a
  · exact ⟨zW1, digitF_le_of I _ _ I.AW1 (modW1 I), I.B01 8 _ _ _ _ _ p ht le_rfl h1 a I.BW1.1 I.BW1.2⟩
  rcases le_total p (61 / 45) with b | b
  · exact ⟨zW2, digitF_le_of I _ _ I.AW2 (modW2 I), I.B01 8 _ _ _ _ _ p ht (by norm_num) a b I.BW2.1 I.BW2.2⟩
  rcases le_total p (13 / 8) with c | c
  · exact ⟨zW3, digitF_le_of I _ _ I.AW3 (modW3 I), I.B01 8 _ _ _ _ _ p ht (by norm_num) b c I.BW3.1 I.BW3.2⟩
  rcases le_total p (113 / 59) with d | d
  · exact ⟨zW4, digitF_le_of I _ _ I.AW4 (modW4 I), I.B01 8 _ _ _ _ _ p ht (by norm_num) c d I.BW4.1 I.BW4.2⟩
  · exact ⟨zW5, digitF_le_of I _ _ I.AW5 (modW5 I), I.B01 8 _ _ _ _ _ p ht (by norm_num) d h2 I.BW5.1 I.BW5.2⟩

end B3Block
