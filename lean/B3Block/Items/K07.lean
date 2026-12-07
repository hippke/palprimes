import B3Block.Statements

namespace B3Block.K07
open B3Block Finset
end B3Block.K07

set_option exponentiation.threshold 2000

theorem B3Block.itemK07 : B3Block.ItemK07 := by
  intro k hk
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, k = 10 ^ 6 * y := ⟨k / 10 ^ 6, by field_simp⟩
  have hexp : 1 / (10:ℝ) ^ 6 * (10 ^ 6 * y) = y := by field_simp
  rw [hexp]
  have hy : (10:ℝ) ^ 141 ≤ y := by norm_num at hk ⊢; linarith
  have hy0 : (0:ℝ) ≤ y := le_trans (by positivity) hy
  have h1 : (10:ℝ) ^ 6 * y + 2 ≤ 2 * 10 ^ 6 * y := by
    have : (10:ℝ) ^ 6 * 2 ≤ 10 ^ 6 * y := by
      have h6 : (10:ℝ) ^ 6 * 2 ≤ 10 ^ 6 * 10 ^ 141 := by norm_num
      have h7 : (10:ℝ) ^ 6 * 10 ^ 141 ≤ 10 ^ 6 * y := mul_le_mul_of_nonneg_left hy (by norm_num)
      linarith
    linarith
  have h2 : (0:ℝ) ≤ 10 ^ 6 * y + 2 := by positivity
  have h3 : (10 ^ 6 * y + 2) ^ 17 ≤ (2 * 10 ^ 6 * y) ^ 17 := pow_le_pow_left₀ h2 h1 17
  have h5 : (1200 * 2 ^ 17 * 10 ^ 102 : ℝ) ≤ y := by
    have h8 : (1200 * 2 ^ 17 * 10 ^ 102 : ℝ) ≤ 10 ^ 111 := by norm_num
    have h9 : (10:ℝ) ^ 111 ≤ 10 ^ 141 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have h7 : ((Nat.factorial 19 : ℕ) : ℝ) ≤ y := by
    have h10 : ((Nat.factorial 19 : ℕ) : ℝ) = 121645100408832000 := by
      norm_num [Nat.factorial]
    have h11 : (121645100408832000 : ℝ) ≤ 10 ^ 141 := by norm_num
    rw [h10]
    linarith
  have h9 : y ^ 18 ≤ y ^ 19 / ((Nat.factorial 19 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc y ^ 18 * ((Nat.factorial 19 : ℕ) : ℝ) ≤ y ^ 18 * y :=
          mul_le_mul_of_nonneg_left h7 (pow_nonneg hy0 18)
      _ = y ^ 19 := by ring
  calc 1200 * (10 ^ 6 * y + 2) ^ 17 ≤ 1200 * (2 * 10 ^ 6 * y) ^ 17 :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = (1200 * 2 ^ 17 * 10 ^ 102) * y ^ 17 := by ring
    _ ≤ y * y ^ 17 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hy0 17)
    _ = y ^ 18 := by ring
    _ ≤ y ^ 19 / ((Nat.factorial 19 : ℕ) : ℝ) := h9
    _ ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy0 19
