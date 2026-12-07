import B2Level.Statements

namespace B2Level.K05
open B2Level Finset

lemma log43_lower : (296 / 1029 : ℝ) ≤ Real.log (4 / 3) := by
  have h := Real.sum_range_le_log_div (x := 1 / 7) (by norm_num) (by norm_num) 2
  have h2 : (1 + (1 / 7 : ℝ)) / (1 - 1 / 7) = 4 / 3 := by norm_num
  rw [h2] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma thetaB2_mul_log2 : Palprimes.thetaB 2 * Real.log 2 = Real.log (4 / 3) := by
  unfold Palprimes.thetaB Real.logb
  have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hq : ((3 * ((2 : ℕ) : ℝ) ^ 2 / (2 * ((2 : ℕ) : ℝ) ^ 2 + 1)) : ℝ) = 4 / 3 := by
    norm_num
  have hc : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hq, hc, div_mul_cancel₀ _ hL]

lemma log_Y (N : ℕ) : Real.log ((2 : ℝ) ^ N) = (N : ℝ) * Real.log 2 := by
  rw [Real.log_pow]

lemma rpow_Y (N : ℕ) (c : ℝ) : ((2 : ℝ) ^ N) ^ c = Real.exp (c * ((N : ℝ) * Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by positivity), log_Y]
  congr 1
  ring

end B2Level.K05

theorem B2Level.itemK05 : B2Level.ItemK05 := by
  intro N R0 h
  have hYpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL7 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hR0pos : 0 < R0 := lt_of_lt_of_le (Real.rpow_pos_of_pos hYpos _) h
  -- log R0 ≥ 47/100 * N * log 2
  have hlogR0 : 47 / 100 * ((N : ℝ) * Real.log 2) ≤ Real.log R0 := by
    have h' := Real.log_le_log (Real.rpow_pos_of_pos hYpos _) h
    rw [B2Level.K05.rpow_Y, Real.log_exp] at h'
    exact h'
  -- log of the product
  have hsplit : Real.log (R0 ^ (-Palprimes.thetaB 2 / 3) * ((2 : ℝ) ^ N) ^ (2 * B2Level.kap0)) =
      (-Palprimes.thetaB 2 / 3) * Real.log R0 + 2 * B2Level.kap0 * ((N : ℝ) * Real.log 2) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hR0pos _).ne' (Real.rpow_pos_of_pos hYpos _).ne',
      Real.log_rpow hR0pos, B2Level.K05.rpow_Y, Real.log_exp]
  rw [hsplit]
  have hθ := Palprimes.thetaB_pos 2 le_rfl
  have hθL := B2Level.K05.thetaB2_mul_log2
  have h43 := B2Level.K05.log43_lower
  have hκ : B2Level.kap0 = 1 / 10 ^ 8 := rfl
  rw [hκ]
  -- a = thetaB 2 ; a * log 2 = log (4/3) ≥ 296/1029
  have hA : (296 / 1029 : ℝ) ≤ Palprimes.thetaB 2 * Real.log 2 := by rw [hθL]; exact h43
  have h5 : Palprimes.thetaB 2 / 3 * (47 / 100 * ((N : ℝ) * Real.log 2)) ≤
      Palprimes.thetaB 2 / 3 * Real.log R0 :=
    mul_le_mul_of_nonneg_left hlogR0 (by positivity)
  have h6 : Palprimes.thetaB 2 / 3 * (47 / 100 * ((N : ℝ) * Real.log 2)) =
      47 / 300 * (N : ℝ) * (Palprimes.thetaB 2 * Real.log 2) := by ring
  have h7 : (N : ℝ) * (296 / 1029) ≤ (N : ℝ) * (Palprimes.thetaB 2 * Real.log 2) :=
    mul_le_mul_of_nonneg_left hA hN
  have h8 : 2 * (1 / 10 ^ 8 : ℝ) * ((N : ℝ) * Real.log 2) ≤ 2 * (1 / 10 ^ 8 : ℝ) * ((N : ℝ) * 0.6931471808) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL7.le hN) (by norm_num)
  linarith [h5, h6, h7, h8]
