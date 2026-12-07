import B3Block.Statements

namespace B3Block.B01
open B3Block Finset
end B3Block.B01

theorem B3Block.itemB01 : B3Block.ItemB01 := by
  intro H z φ θ₁ p₀ p₁ p hθ₁ hp₀_ge hp₀_p hp_p₁ hnc₀ hnc₁
  unfold B3Block.NormCond at *
  by_cases h0 : p = p₀
  · simpa [h0] using hnc₀
  by_cases h1 : p = p₁
  · simpa [h1] using hnc₁
  have hp₀_lt : p₀ < p := lt_of_le_of_ne hp₀_p (Ne.symm h0)
  have hp_lt₁ : p < p₁ := lt_of_le_of_ne hp_p₁ h1
  have hdiff : 0 < p₁ - p₀ := by linarith
  let s : ℝ := (p₁ - p) / (p₁ - p₀)
  let t : ℝ := (p - p₀) / (p₁ - p₀)
  have hs_pos : 0 < s := div_pos (by linarith) hdiff
  have ht_pos : 0 < t := div_pos (by linarith) hdiff
  have hst : s + t = 1 := by
    dsimp [s, t]
    field_simp
    ring
  have hp_eq : p₀ * s + p₁ * t = p := by
    dsimp [s, t]
    field_simp
    ring
  have hp1_eq : (p₀ - 1) * s + (p₁ - 1) * t = p - 1 := by
    dsimp [s, t]
    field_simp
    ring
  let a : Fin (H + 1) → ℝ := fun k => |z k| ^ p₀ * Real.exp ((p₀ - 1) * φ k) / θ₁ ^ (p₀ - 1)
  let b : Fin (H + 1) → ℝ := fun k => |z k| ^ p₁ * Real.exp ((p₁ - 1) * φ k) / θ₁ ^ (p₁ - 1)
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by
    dsimp [a]
    positivity
  have hb_nn : ∀ k, 0 ≤ b k := fun k => by
    dsimp [b]
    positivity
  have hterm : ∀ k, |z k| ^ p * Real.exp ((p - 1) * φ k) / θ₁ ^ (p - 1) ≤ s * a k + t * b k := by
    intro k
    have hpow : |z k| ^ p * Real.exp ((p - 1) * φ k) / θ₁ ^ (p - 1) = a k ^ s * b k ^ t := by
      by_cases hzk : z k = 0
      · have hp_pos : p ≠ 0 := by linarith
        have hp0_pos : p₀ ≠ 0 := by linarith
        have hp1_pos : p₁ ≠ 0 := by linarith
        simp [a, b, hzk, Real.zero_rpow hp_pos, Real.zero_rpow hp0_pos, Real.zero_rpow hp1_pos,
          Real.zero_rpow hs_pos.ne', Real.zero_rpow ht_pos.ne']
      · have hzk_pos : 0 < |z k| := abs_pos.mpr hzk
        dsimp [a, b]
        rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity)]
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
        rw [← Real.rpow_mul hzk_pos.le, ← Real.rpow_mul hzk_pos.le]
        rw [← Real.rpow_mul hθ₁.le, ← Real.rpow_mul hθ₁.le]
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        rw [div_mul_div_comm]
        rw [mul_mul_mul_comm (|z k| ^ (p₀ * s)) _ (|z k| ^ (p₁ * t)) _]
        rw [← Real.rpow_add hzk_pos, hp_eq]
        rw [← Real.exp_add, show (p₀ - 1) * φ k * s + (p₁ - 1) * φ k * t = (p - 1) * φ k by
          calc (p₀ - 1) * φ k * s + (p₁ - 1) * φ k * t
              = ((p₀ - 1) * s + (p₁ - 1) * t) * φ k := by ring
            _ = (p - 1) * φ k := by rw [hp1_eq]]
        rw [← Real.rpow_add hθ₁, hp1_eq]
    rw [hpow]
    exact Real.geom_mean_le_arith_mean2_weighted hs_pos.le ht_pos.le (ha_nn k) (hb_nn k) hst
  have hsum : ∑ k : Fin (H + 1), (|z k| ^ p * Real.exp ((p - 1) * φ k) / θ₁ ^ (p - 1)) ≤ 1 := by
    calc ∑ k : Fin (H + 1), (|z k| ^ p * Real.exp ((p - 1) * φ k) / θ₁ ^ (p - 1))
        ≤ ∑ k : Fin (H + 1), (s * a k + t * b k) := Finset.sum_le_sum fun k _ => hterm k
      _ = s * ∑ k : Fin (H + 1), a k + t * ∑ k : Fin (H + 1), b k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ s * 1 + t * 1 := by
          have ha_sum : ∑ k : Fin (H + 1), a k ≤ 1 := by
            dsimp [a]
            rw [← Finset.sum_div]
            exact div_le_one_of_le₀ hnc₀ (by positivity)
          have hb_sum : ∑ k : Fin (H + 1), b k ≤ 1 := by
            dsimp [b]
            rw [← Finset.sum_div]
            exact div_le_one_of_le₀ hnc₁ (by positivity)
          nlinarith
      _ = 1 := by linarith
  rw [← Finset.sum_div] at hsum
  exact (div_le_one (Real.rpow_pos_of_pos hθ₁ _)).mp hsum
