import B3Block.Statements

namespace B3Block.K08
open B3Block Finset
end B3Block.K08

theorem B3Block.itemK08 : B3Block.ItemK08 := by
  unfold B3Block.ItemK08
  have he : Real.exp (404 / 100000 + 1 / 10 ^ 6) ≤ 1 + 4041 / 10 ^ 6 + (4041 / 10 ^ 6) ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := 4041 / 10 ^ 6) (by rw [abs_of_nonneg] <;> norm_num)
    rw [show (404 / 100000 + 1 / 10 ^ 6 : ℝ) = 4041 / 10 ^ 6 by norm_num]
    linarith [(abs_le.1 this).2]
  have h1 : (3 : ℝ) ^ (-(31 / 46 : ℝ)) ≤ (3 : ℝ) ^ (-(6739 / 10000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine le_trans ?_ h1
  have hq : 0 ≤ B3Block.q0 := by unfold B3Block.q0; norm_num
  refine (mul_le_mul_of_nonneg_left he hq).trans ?_
  rw [← pow_le_pow_iff_left₀ (n := 46) (mul_nonneg hq (by norm_num)) (by positivity) (by norm_num),
    ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  rw [show (-(31 / 46 : ℝ) * ((46 : ℕ) : ℝ)) = -((31 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
  unfold B3Block.q0
  norm_num
