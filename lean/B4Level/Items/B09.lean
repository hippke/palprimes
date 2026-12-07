import B4Level.Statements

theorem B4Level.itemB09 : B4Level.ItemB09 := by
  intro K N ψ hK hψ
  have hK0 : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  have hdiv : N < K * (N / K) + K := by
    have h1 := Nat.div_add_mod N K
    have h2 := Nat.mod_lt N hK0
    omega
  have hdivR : (N : ℝ) < (K : ℝ) * ((N / K : ℕ) : ℝ) + (K : ℝ) := by
    exact_mod_cast hdiv
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith
