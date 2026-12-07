import B3Level.Statements

theorem B3Level.itemB03 : B3Level.ItemB03 := by
  intro H K μ p hμ hμ0 hp0 hp1 N M
  let L : ℝ := 1 + (1 - p) / μ 0
  have hflat_nonneg : ∀ v, 0 ≤ B3Level.flat p μ v := by
    intro v
    unfold B3Level.flat
    split_ifs <;> nlinarith [hμ v]
  have hflat_le : ∀ v, B3Level.flat p μ v ≤ L * μ v := by
    intro v
    by_cases hv : v = 0
    · simp only [B3Level.flat, hv, ↓reduceIte, L]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hμ0.ne']
      nlinarith [hμ0]
    · simp only [B3Level.flat, hv, ↓reduceIte, add_zero, L]
      have hL1 : 1 ≤ 1 + (1 - p) / μ 0 := by
        have : 0 ≤ (1 - p) / μ 0 := div_nonneg (by linarith) hμ0.le
        linarith
      calc
        p * μ v ≤ 1 * μ v := mul_le_mul_of_nonneg_right hp1 (hμ v)
        _ ≤ (1 + (1 - p) / μ 0) * μ v := mul_le_mul_of_nonneg_right hL1 (hμ v)
  unfold B3Block.carryNu
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  calc
    ∏ m : Fin M, B3Level.flat p μ (u m)
      ≤ ∏ m : Fin M, (L * μ (u m)) := by
        apply Finset.prod_le_prod₀
        · intro m _; exact hflat_nonneg (u m)
        · intro m _; exact hflat_le (u m)
    _ = (∏ _m : Fin M, L) * ∏ m : Fin M, μ (u m) := Finset.prod_mul_distrib
    _ = L ^ M * ∏ m : Fin M, μ (u m) := by simp [Finset.prod_const]
