import B3Block.Statements

namespace B3Block.K06
open B3Block Finset
end B3Block.K06

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

theorem B3Block.itemK06 : B3Block.ItemK06 := by
  intro k hk
  obtain ⟨t, ht⟩ : ∃ t : ℝ, k = 10 ^ 147 * t := ⟨k / 10 ^ 147, by field_simp⟩
  rw [ht] at hk ⊢
  have ht1 : (1:ℝ) ≤ t :=
    le_of_mul_le_mul_left (by linarith : (10:ℝ) ^ 147 * 1 ≤ 10 ^ 147 * t) (by norm_num)
  have htpos : (0:ℝ) < t := by linarith
  have hlogk : Real.log (10 ^ 147 * t) = 147 * Real.log 10 + Real.log t := by
    rw [Real.log_mul (by norm_num : (10:ℝ) ^ 147 ≠ 0) htpos.ne', Real.log_pow]
    norm_num
  have hRHS : 1 / (10:ℝ) ^ 142 * (10 ^ 147 * t) ^ 2 = 10 ^ 5 * (10 ^ 147 * t * t) := by
    ring
  rw [hRHS]
  have hA50 : (50000:ℝ) ≤ 10 ^ 147 := by norm_num
  have hA2 : (2:ℝ) ≤ 10 ^ 147 := by norm_num
  have hA0 : (0:ℝ) < 10 ^ 147 := by norm_num
  have hlog10 : Real.log 10 ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10); linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have hlog9 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9); linarith
  have hlog50000 : Real.log 50000 ≤ 49999 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 50000); linarith
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  -- from here on, the big numeral `10 ^ 147` is a free variable `A`
  generalize (10:ℝ) ^ 147 = A at hk hA50 hA2 hA0 hlogk ⊢
  have hK0 : (0:ℝ) ≤ A * t := mul_nonneg hA0.le htpos.le
  have hKpos : (0:ℝ) < A * t := mul_pos hA0 htpos
  have hKne : A * t ≠ 0 := hKpos.ne'
  have h2 : (2:ℝ) ≤ A * t := le_trans hA2 hk
  -- log (k + 2) ≤ 1324 t
  have hL : Real.log (A * t + 2) ≤ 1324 * t := by
    have hmono : Real.log (A * t + 2) ≤ Real.log (2 * (A * t)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hKne, hlogk] at hmono
    linarith
  have hLnn : 0 ≤ Real.log (A * t + 2) := Real.log_nonneg (by linarith)
  -- the three terms
  have hA : 24 * (A * t + 2) * Real.log (A * t + 2) ≤ 24 * (2 * (A * t)) * (1324 * t) :=
    mul_le_mul (by linarith) hL hLnn (by linarith)
  have hKt : A * t ≤ A * t * t := le_mul_of_one_le_right hK0 ht1
  have hKt0 : (0:ℝ) ≤ A * t * t := mul_nonneg hK0 htpos.le
  have hB : (Real.log 9 + 6 / 5) * (A * t + 1) ≤ 46 / 5 * (A * t + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hC : 46 / 5 * (A * t + 1) ≤ 92 / 5 * (A * t * t) := by
    linarith
  have hD : Real.log 50000 ≤ A * t * t := by
    linarith
  linarith [hA, hB, hC, hD, hKt0]
