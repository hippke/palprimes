import B3Level.Statements

theorem B3Level.itemG01 : B3Level.ItemG01 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a
    unfold g3
    split_ifs <;> norm_num
  · norm_num [g3, Finset.sum_range_succ]
  · norm_num [g3]
  · norm_num [g3]
  · intro a
    unfold g3
    split_ifs <;> norm_num
  · have hmw : Omega3.mw4 3 g3 = 247 / 1000 := by
      norm_num [Omega3.mw4, g3, Finset.sum_range_succ]
    rw [hmw]
    have hpow : ((247 / 1000 : ℝ)) ^ 4 ≤ ((3 : ℝ) ^ (-(1 + 1 / 4 : ℝ))) ^ 4 := by
      have h4 : ((3 : ℝ) ^ (-(1 + 1 / 4 : ℝ))) ^ 4 = (3 : ℝ) ^ (-(5 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4, Real.rpow_neg (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
