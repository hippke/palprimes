import B3High.Statements

namespace B3High.N10
open B3High Finset

set_option exponentiation.threshold 5000

lemma tileM_multinomial :
    Nat.multinomial Finset.univ tileM =
      234460088692033946585099611282070041790485406559191347824744244196152202009509384984203244982238271785469859389575294820623147360000 := by
  rw [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three]
  have hsum : tileM 0 + tileM 1 + tileM 2 = 400 := by rfl
  have h0 : tileM 0 = 54 := rfl
  have h1 : tileM 1 = 292 := rfl
  have h2 : tileM 2 = 54 := rfl
  rw [hsum, h0, h1, h2]
  decide +kernel

end B3High.N10

set_option exponentiation.threshold 5000 in
theorem B3High.itemN10 : B3High.ItemN10 := by
  unfold B3High.ItemN10
  rw [B3High.N10.tileM_multinomial]
  have hth : ((10 ^ 10 : ℝ) / 27182818286) ^ 299 ≤ B3High.th1 ^ 400 := by
    unfold B3High.th1
    rw [← Real.exp_natCast_mul]
    have hexp : (Real.exp 1)⁻¹ ^ 299 ≤ Real.exp (↑400 * -(7472 / 10000 : ℝ)) := by
      rw [← Real.exp_neg, ← Real.exp_natCast_mul]
      exact Real.exp_le_exp.mpr (by norm_num)
    have hinv : (10 ^ 10 : ℝ) / 27182818286 ≤ (Real.exp 1)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : Real.exp 1 < 27182818286 / 10 ^ 10 := by
        have := Real.exp_one_lt_d9
        linarith
      calc (10 ^ 10 : ℝ) = (Real.exp 1)⁻¹ * (10 ^ 10 * Real.exp 1) := by
            field_simp [ne_of_gt (Real.exp_pos 1)]
        _ ≤ (Real.exp 1)⁻¹ * 27182818286 := by
            gcongr
            linarith
    exact le_trans (pow_le_pow_left₀ (by positivity) hinv 299) hexp
  have hnum : (1 : ℝ) / 10 ^ 130 +
      1 / ((234460088692033946585099611282070041790485406559191347824744244196152202009509384984203244982238271785469859389575294820623147360000 : ℕ) : ℝ) ≤
      ((10 ^ 10 : ℝ) / 27182818286) ^ 299 := by
    norm_num
  linarith
