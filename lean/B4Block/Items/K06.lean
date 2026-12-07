import B4Block.Statements

namespace B4Block.K06
open B4Block Finset
end B4Block.K06

set_option maxRecDepth 10000

open B4Block in
theorem B4Block.itemK06 : B4Block.ItemK06 := by
  intro k hk
  have hk2 : (2 : ℝ) ≤ k := le_trans (by norm_num) hk
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hlog10 : Real.log 10 ≤ 9 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    norm_num at h
    linarith
  have hlog7 : Real.log 7 ≤ 6 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)
    norm_num at h
    linarith
  have hlog100000 : Real.log 100000 ≤ 45 := by
    have h : Real.log 100000 = 5 * Real.log 10 := by
      rw [show (100000 : ℝ) = 10 ^ 5 by norm_num, Real.log_pow]
      norm_num
    rw [h]
    linarith
  -- log (k+2) ≤ 1044 + (k+2)/10^116
  have hL : Real.log (k + 2) ≤ 1044 + (k + 2) / 10 ^ 116 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k + 2) / 10 ^ 116 by positivity)
    have hsplit : Real.log (k + 2) = Real.log ((k + 2) / 10 ^ 116) + Real.log ((10 : ℝ) ^ 116) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hA : Real.log ((10 : ℝ) ^ 116) = 116 * Real.log 10 := by
      rw [Real.log_pow]
      norm_num
    rw [hsplit, hA]
    linarith
  have H1 : 18 * (k + 2) * Real.log (k + 2) ≤ 18 * (k + 2) * (1044 + (k + 2) / 10 ^ 116) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have H2 : 18 * (k + 2) * (1044 + (k + 2) / 10 ^ 116) =
      18792 * (k + 2) + 18 * (k + 2) ^ 2 / 10 ^ 116 := by
    ring
  have H3 : Real.log 7 * (k + 1) ≤ 6 * (k + 1) :=
    mul_le_mul_of_nonneg_right hlog7 (by linarith)
  have hsq : (k + 2) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have H5 : 18 * (k + 2) ^ 2 / 10 ^ 116 ≤ 1 / 2 * (1 / 10 ^ 111) * k ^ 2 := by
    have e1 : 18 * (k + 2) ^ 2 / 10 ^ 116 = (18 / 10 ^ 116) * (k + 2) ^ 2 := by ring
    have e2 : (18 / (10 : ℝ) ^ 116) * (k + 2) ^ 2 ≤ (18 / 10 ^ 116) * (4 * k ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    have e3 : (18 / (10 : ℝ) ^ 116) * (4 * k ^ 2) = (72 / 10 ^ 116) * k ^ 2 := by ring
    have e4 : (72 / (10 : ℝ) ^ 116) * k ^ 2 ≤ 1 / 2 * (1 / 10 ^ 111) * k ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg k)
    rw [e1]
    linarith
  have hk' : (50000 : ℝ) ≤ 1 / 2 * (1 / 10 ^ 111) * k := by
    norm_num
    linarith
  have H6 : 50000 * k ≤ 1 / 2 * (1 / 10 ^ 111) * k ^ 2 := by
    have := mul_le_mul_of_nonneg_right hk' hk0
    nlinarith
  have H7 : 18792 * (k + 2) + 6 * (k + 1) + 45 ≤ 50000 * k := by linarith
  have H8 : 18 * (k + 2) * Real.log (k + 2) + Real.log 7 * (k + 1) + Real.log 100000 ≤
      18 * (k + 2) * (1044 + (k + 2) / 10 ^ 116) + 6 * (k + 1) + 45 := by
    linarith
  rw [H2] at H8
  linarith
