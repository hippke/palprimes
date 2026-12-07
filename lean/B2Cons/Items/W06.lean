import B2Cons.Statements

theorem B2Cons.itemW06 : B2Cons.ItemW06 := by
  unfold B2Cons.ItemW06
  rw [show ((21 / 25 : ℝ) / (1 - 21 / 25)) = 16 / 3 * (63 / 64) by norm_num,
    show (314 / 125 - 1 : ℝ) = 3 / 2 / (125 / 126) by norm_num,
    show ((1 - 1 / (314 / 125 : ℝ)) / (1 - 21 / 25)) = 243 / 64 / (305208 / 302400) by norm_num]
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_div (x := 3 / 2) (by norm_num) (by norm_num),
    Real.log_div (x := 243 / 64) (by norm_num) (by norm_num)]
  have e1 : Real.log (16 / 3 : ℝ) = 4 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have e2 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have e3 : Real.log (243 / 64 : ℝ) = 5 * Real.log 3 - 6 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (243 : ℝ) = 3 ^ 5 by norm_num, show (64 : ℝ) = 2 ^ 6 by norm_num,
      Real.log_pow, Real.log_pow]; push_cast; ring
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 63 / 64 by norm_num)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125 / 126 by norm_num)
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 305208 / 302400 by norm_num)
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have l3 := Real.log_three_gt_d9
  have l3' := Real.log_three_lt_d9
  rw [e1, e2, e3]
  linarith
