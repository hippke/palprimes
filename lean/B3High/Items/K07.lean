import B3High.Statements

namespace B3High.K07
open B3High Finset
end B3High.K07

set_option exponentiation.threshold 2000

theorem B3High.itemK07 : B3High.ItemK07 := by
  intro k hk
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, k = 10 ^ 6 * y := ⟨k / 10 ^ 6, by field_simp⟩
  have hexp : 1 / (10:ℝ) ^ 6 * (10 ^ 6 * y) = y := by field_simp
  rw [hexp]
  have hy : (10:ℝ) ^ 272 ≤ y := by norm_num at hk ⊢; linarith
  have hy0 : (0:ℝ) ≤ y := le_trans (by positivity) hy
  have hy1 : (1:ℝ) ≤ y := le_trans (by norm_num) hy
  have h1 : (10:ℝ) ^ 6 * y + 2 ≤ 2 * 10 ^ 6 * y := by linarith
  have h2 : (0:ℝ) ≤ 10 ^ 6 * y + 2 := by positivity
  have h3 : (10 ^ 6 * y + 2) ^ 28 ≤ (2 * 10 ^ 6 * y) ^ 28 := pow_le_pow_left₀ h2 h1 28
  have h5 : (2 * 10 ^ 6 * (2 * 10 ^ 6) ^ 28 : ℝ) ≤ y := by
    have h8 : (2 * 10 ^ 6 * (2 * 10 ^ 6) ^ 28 : ℝ) ≤ 10 ^ 183 := by norm_num
    have h9 : (10:ℝ) ^ 183 ≤ 10 ^ 272 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have h7 : ((Nat.factorial 30 : ℕ) : ℝ) ≤ y := by
    have h10 : ((Nat.factorial 30 : ℕ) : ℝ) = 265252859812191058636308480000000 := by
      norm_num [Nat.factorial]
    have h11 : (265252859812191058636308480000000 : ℝ) ≤ 10 ^ 272 := by norm_num
    rw [h10]
    linarith
  have h9 : y ^ 29 ≤ y ^ 30 / ((Nat.factorial 30 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc y ^ 29 * ((Nat.factorial 30 : ℕ) : ℝ) ≤ y ^ 29 * y :=
          mul_le_mul_of_nonneg_left h7 (pow_nonneg hy0 29)
      _ = y ^ 30 := by ring
  calc 2 * 10 ^ 6 * (10 ^ 6 * y + 2) ^ 28 ≤ 2 * 10 ^ 6 * (2 * 10 ^ 6 * y) ^ 28 :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = (2 * 10 ^ 6 * (2 * 10 ^ 6) ^ 28 : ℝ) * y ^ 28 := by ring
    _ ≤ y * y ^ 28 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hy0 28)
    _ = y ^ 29 := by ring
    _ ≤ y ^ 30 / ((Nat.factorial 30 : ℕ) : ℝ) := h9
    _ ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy0 30
