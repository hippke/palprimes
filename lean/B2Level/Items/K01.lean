import B2Level.Statements

set_option linter.style.longLine false

open Finset

namespace B2Level.K01

lemma log10_le : Real.log 10 ≤ 9 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  linarith

lemma log_A : Real.log ((10 : ℝ) ^ 10 + 1) ≤ 99 := by
  have hle : (10 : ℝ) ^ 10 + 1 ≤ (10 : ℝ) ^ 11 := by norm_num
  have h1 := Real.log_le_log (by positivity) hle
  have h2 : Real.log ((10 : ℝ) ^ 11) = 11 * Real.log 10 := by
    rw [Real.log_pow]; norm_num
  linarith [log10_le]

lemma log_B : Real.log (3 * 10 ^ 6 : ℝ) ≤ 63 := by
  have hle : (3 * 10 ^ 6 : ℝ) ≤ (10 : ℝ) ^ 7 := by norm_num
  have h1 := Real.log_le_log (by positivity) hle
  have h2 : Real.log ((10 : ℝ) ^ 7) = 7 * Real.log 10 := by
    rw [Real.log_pow]; norm_num
  linarith [log10_le]

end B2Level.K01

theorem B2Level.itemK01 : B2Level.ItemK01 := by
  refine ⟨10 ^ 10, by norm_num, ?_⟩
  have hc : ((10 ^ 10 : ℕ) : ℝ) + 1 = (10 : ℝ) ^ 10 + 1 := by push_cast; ring
  have hd : ((10 ^ 10 : ℕ) : ℝ) = (10 : ℝ) ^ 10 := by push_cast; ring
  have key : 40 * Real.log ((10 : ℝ) ^ 10 + 1) + Real.log (3 * 10 ^ 6) ≤ (10 : ℝ) ^ 4 := by
    linarith [B2Level.K01.log_A, B2Level.K01.log_B]
  have e : (1 / 10 ^ 6 : ℝ) * (10 : ℝ) ^ 10 = (10 : ℝ) ^ 4 := by norm_num
  rw [hc, hd, e]
  exact key
