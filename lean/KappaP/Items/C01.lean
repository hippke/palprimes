import KappaP.Statements
import B3Level.Items.G01

theorem KappaP.itemC01 : KappaP.ItemC01 := by
  obtain ⟨h1, -, h2, h3, h4⟩ := B3Level.itemG01
  refine ⟨h1, h2, fun a => (h3 a).trans (by norm_num), lt_of_le_of_lt h4 ?_⟩
  rw [show (1 / ((3 : ℕ) : ℝ)) = (3 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
