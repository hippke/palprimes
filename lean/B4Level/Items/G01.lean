import B4Level.Statements

theorem B4Level.itemG01 : B4Level.ItemG01 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a
    unfold g4
    split_ifs <;> norm_num
  · norm_num [g4, Finset.sum_range_succ]
  · norm_num [g4]
  · norm_num [g4]
  · intro a
    unfold g4
    split_ifs <;> norm_num
  · have hmw : Omega3.mw4 4 g4 = 939 / 5000 := by
      norm_num [Omega3.mw4, g4, Finset.sum_range_succ]
    rw [hmw]
    have hpow : ((939 / 5000 : ℝ)) ^ 5 ≤ ((4 : ℝ) ^ (-(1 + 1 / 5 : ℝ))) ^ 5 := by
      have h4 : ((4 : ℝ) ^ (-(1 + 1 / 5 : ℝ))) ^ 5 = (4 : ℝ) ^ (-(6 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4, Real.rpow_neg (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
