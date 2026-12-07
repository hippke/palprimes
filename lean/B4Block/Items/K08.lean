import B4Block.Statements

namespace B4Block.K08
open B4Block Finset
end B4Block.K08

open B4Block in
theorem B4Block.itemK08 : B4Block.ItemK08 := by
  unfold B4Block.ItemK08
  have he : Real.exp (1 / 2000 + 1 / 10 ^ 6) ≤ 1 + 501 / 10 ^ 6 + (501 / 10 ^ 6) ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := 501 / 10 ^ 6) (by rw [abs_of_nonneg] <;> norm_num)
    rw [show (1 / 2000 + 1 / 10 ^ 6 : ℝ) = 501 / 10 ^ 6 by norm_num]
    linarith [(abs_le.1 this).2]
  have hth : 0 ≤ th1 := by unfold th1; norm_num
  refine (mul_le_mul_of_nonneg_left he hth).trans ?_
  rw [← pow_le_pow_iff_left₀ (n := 125) (mul_nonneg hth (by norm_num)) (by positivity) (by norm_num),
    ← Real.rpow_natCast ((4 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  rw [show (-(688 / 1000 : ℝ) * ((125 : ℕ) : ℝ)) = -((86 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
  unfold th1
  norm_num
