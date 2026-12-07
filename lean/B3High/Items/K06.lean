import B3High.Statements

namespace B3High.K06
open B3High Finset
end B3High.K06

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

theorem B3High.itemK06 : B3High.ItemK06 := by
  intro k hk
  obtain ⟨t, ht⟩ : ∃ t : ℝ, k = 10 ^ 278 * t := ⟨k / 10 ^ 278, by field_simp⟩
  rw [ht] at hk ⊢
  have ht1 : (1:ℝ) ≤ t :=
    le_of_mul_le_mul_left (by linarith : (10:ℝ) ^ 278 * 1 ≤ 10 ^ 278 * t) (by norm_num)
  have htpos : (0:ℝ) < t := by linarith
  have hlogk : Real.log (10 ^ 278 * t) = 278 * Real.log 10 + Real.log t := by
    rw [Real.log_mul (by norm_num : (10:ℝ) ^ 278 ≠ 0) htpos.ne', Real.log_pow]
    norm_num
  have hRHS : 1 / (10:ℝ) ^ 272 * (10 ^ 278 * t) ^ 2 = 10 ^ 6 * (10 ^ 278 * t * t) := by
    ring
  rw [hRHS]
  have hA200 : (200000:ℝ) ≤ 10 ^ 278 := by norm_num
  have hA2 : (2:ℝ) ≤ 10 ^ 278 := by norm_num
  have hA0 : (0:ℝ) < 10 ^ 278 := by norm_num
  have hlog10 : Real.log 10 ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10); linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have hlog15 : Real.log 15 ≤ 14 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 15); linarith
  have hlog200000 : Real.log 200000 ≤ 199999 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 200000); linarith
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  -- from here on, the big numeral `10 ^ 278` is a free variable `A`
  generalize (10:ℝ) ^ 278 = A at hk hA200 hA2 hA0 hlogk ⊢
  have hK0 : (0:ℝ) ≤ A * t := mul_nonneg hA0.le htpos.le
  have h2 : (2:ℝ) ≤ A * t := le_trans hA2 hk
  have hAt : A ≤ A * t := le_mul_of_one_le_right hA0.le ht1
  -- log (k + 2) ≤ 2503 t
  have hL : Real.log (A * t + 2) ≤ 2503 * t := by
    have hKne : A * t ≠ 0 := by positivity
    have hmono : Real.log (A * t + 2) ≤ Real.log (2 * (A * t)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hKne, hlogk] at hmono
    linarith
  have hLnn : 0 ≤ Real.log (A * t + 2) := Real.log_nonneg (by linarith)
  -- the three terms
  have hA : 42 * (A * t + 2) * Real.log (A * t + 2) ≤ 42 * (2 * (A * t)) * (2503 * t) :=
    mul_le_mul (by linarith) hL hLnn (by linarith)
  have hKt : A * t ≤ A * t * t := le_mul_of_one_le_right hK0 ht1
  have hKt0 : (0:ℝ) ≤ A * t * t := mul_nonneg hK0 htpos.le
  have hB : (Real.log 15 + 9 / 10) * (A * t + 1) ≤ (149 / 10) * (A * t + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hC : (149 / 10) * (A * t + 1) ≤ (149 / 5) * (A * t * t) := by
    linarith
  have hD : Real.log 200000 ≤ A * t * t := by
    linarith
  linarith [hA, hB, hC, hD, hKt0]
