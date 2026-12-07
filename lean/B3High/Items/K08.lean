import B3High.Statements

theorem B3High.itemK08 : B3High.ItemK08 := by
  unfold B3High.ItemK08 B3High.th1
  rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_le_exp.2 (by nlinarith [Real.log_three_lt_d9])
