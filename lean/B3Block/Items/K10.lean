import B3Block.Statements

namespace B3Block.K10
open B3Block Finset
end B3Block.K10

theorem B3Block.itemK10 : B3Block.ItemK10 := by
  unfold B3Block.ItemK10
  constructor
  · rw [Real.exp_neg]
    have hsum : ∑ i ∈ Finset.range 6, (749 / 1000 : ℝ) ^ i / i.factorial ≤ Real.exp (749 / 1000) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 6
    have hnum : (1 : ℝ) / B3Block.q0 ≤ ∑ i ∈ Finset.range 6, (749 / 1000 : ℝ) ^ i / i.factorial := by
      unfold B3Block.q0
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq : (0 : ℝ) < B3Block.q0 := by unfold B3Block.q0; norm_num
    rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have h1 : 1 ≤ B3Block.q0 * ∑ i ∈ Finset.range 6, (749 / 1000 : ℝ) ^ i / i.factorial :=
      (div_le_iff₀' hq).mp hnum
    exact h1.trans (mul_le_mul_of_nonneg_left hsum hq.le)
  · suffices h : Real.exp (12 / 5) ≤ 12 by linarith
    rw [← pow_le_pow_iff_left₀ (n := 5) (Real.exp_pos _).le (by norm_num) (by norm_num)]
    rw [← Real.exp_natCast_mul, show ((5 : ℕ) : ℝ) * (12 / 5) = ((12 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    have he : Real.exp 1 ≤ 28 / 10 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he 12).trans (by norm_num)
