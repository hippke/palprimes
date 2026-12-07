import B3High.Statements

theorem B3High.itemD09 : B3High.ItemD09 := by
  intro φ
  unfold B3Block.NormCond
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one, Real.rpow_one, Real.rpow_zero]
  change ∑ k : Fin 15, _ ≤ _
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  norm_num [B3High.zR, B3High.cert1, abs_of_pos]
