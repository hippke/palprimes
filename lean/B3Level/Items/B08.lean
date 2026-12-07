import B3Level.Statements

theorem B3Level.itemB08 : B3Level.ItemB08 := by
  intro τ s hτ hs
  have h3 : (1 : ℝ) < 3 ^ s := Real.one_lt_rpow (by norm_num) hs
  have hd : 0 < min (1 / 2 : ℝ) (τ * (3 ^ s - 1)) := lt_min (by norm_num) (mul_pos hτ (by linarith))
  refine ⟨1 - min (1 / 2) (τ * (3 ^ s - 1)), ?_, by linarith, ?_⟩
  · have := min_le_left (1 / 2 : ℝ) (τ * (3 ^ s - 1)); linarith
  · have h := min_le_right (1 / 2 : ℝ) (τ * (3 ^ s - 1))
    have : (1 - (1 - min (1 / 2 : ℝ) (τ * (3 ^ s - 1)))) / τ ≤ 3 ^ s - 1 := by
      rw [div_le_iff₀ hτ]; linarith
    linarith
