import B4Block.Statements

namespace B4Block.K07
open B4Block Finset
end B4Block.K07

set_option exponentiation.threshold 2000

open B4Block in
theorem B4Block.itemK07 : B4Block.ItemK07 := by
  intro k hk
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, k = 10 ^ 6 * y := ⟨k / 10 ^ 6, by field_simp⟩
  have hexp : 1 / (10:ℝ) ^ 6 * (10 ^ 6 * y) = y := by field_simp
  rw [hexp]
  have hy : (10:ℝ) ^ 110 ≤ y := by norm_num at hk ⊢; linarith
  have hy0 : (0:ℝ) ≤ y := le_trans (by positivity) hy
  have h2y' : (2:ℝ) ≤ 10 ^ 6 * y := by
    have h := hy
    norm_num at h ⊢
    linarith
  have h1 : (10:ℝ) ^ 6 * y + 2 ≤ 2 * 10 ^ 6 * y := by linarith
  have h2 : (0:ℝ) ≤ 10 ^ 6 * y + 2 := by positivity
  have h3 : (10 ^ 6 * y + 2) ^ 6 ≤ (2 * 10 ^ 6 * y) ^ 6 := pow_le_pow_left₀ h2 h1 6
  have hy2 : (10:ℝ) ^ 220 ≤ y ^ 2 := by
    calc (10:ℝ) ^ 220 = 10 ^ 110 * 10 ^ 110 := by norm_num
      _ ≤ y * y := mul_le_mul hy hy (by norm_num) hy0
      _ = y ^ 2 := by ring
  have hconst : (64 * 10 ^ 36 * 40320 : ℝ) ≤ 10 ^ 220 := by norm_num
  have h2y : (64 * 10 ^ 36 * 40320 : ℝ) ≤ y ^ 2 := le_trans hconst hy2
  have hf : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  have hmain : 64 * 10 ^ 36 * y ^ 6 ≤ y ^ 8 / ((Nat.factorial 8 : ℕ) : ℝ) := by
    rw [hf, le_div_iff₀ (by norm_num)]
    calc 64 * 10 ^ 36 * y ^ 6 * 40320 = y ^ 6 * (64 * 10 ^ 36 * 40320) := by ring
      _ ≤ y ^ 6 * y ^ 2 := mul_le_mul_of_nonneg_left h2y (pow_nonneg hy0 6)
      _ = y ^ 8 := by ring
  calc (10 ^ 6 * y + 2) ^ 6 ≤ (2 * 10 ^ 6 * y) ^ 6 := h3
    _ = 64 * 10 ^ 36 * y ^ 6 := by ring
    _ ≤ y ^ 8 / ((Nat.factorial 8 : ℕ) : ℝ) := hmain
    _ ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy0 8
