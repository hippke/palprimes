import B3Block.Statements
set_option linter.style.longLine false
set_option exponentiation.threshold 5000
namespace B3Block.BW3

theorem rpow_up {x r : ℝ} (a b : ℕ) (hb : 0 < b) (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ^ a ≤ r ^ b) :
    x ^ ((a : ℝ) / (b : ℝ)) ≤ r := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  calc (x ^ a) ^ ((b : ℝ)⁻¹) ≤ (r ^ b) ^ ((b : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = r := Real.pow_rpow_inv_natCast hr hb.ne'

theorem rpow_down {x r : ℝ} (a b : ℕ) (hb : 0 < b) (hx : 0 ≤ x) (hr : 0 ≤ r) (h : r ^ b ≤ x ^ a) :
    r ≤ x ^ ((a : ℝ) / (b : ℝ)) := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  calc r = (r ^ b) ^ ((b : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hr hb.ne').symm
    _ ≤ (x ^ a) ^ ((b : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)

theorem sum9 (g : Fin (8 + 1) → ℝ) : ∑ k, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl

theorem norm_W3_61_45 : NormCond (H := 8) zW3 phiW thW (61 / 45 : ℝ) := by
  have h0 : |zW3 0| ^ (61 / 45 : ℝ) ≤ 3464013 / 2000000000 := by
    have e : |zW3 0| = 9180459 / 1000000000 := by
      have : zW3 0 = 9180459 / 1000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 9180459 / 1000000000) (r := 3464013 / 2000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : |zW3 1| ^ (61 / 45 : ℝ) ≤ 54763819 / 5000000000 := by
    have e : |zW3 1| = 715775787 / 20000000000 := by
      have : zW3 1 = -715775787 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 715775787 / 20000000000) (r := 54763819 / 5000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : |zW3 2| ^ (61 / 45 : ℝ) ≤ 5546707 / 1250000000 := by
    have e : |zW3 2| = 45942297 / 2500000000 := by
      have : zW3 2 = 45942297 / 2500000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 45942297 / 2500000000) (r := 5546707 / 1250000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : |zW3 3| ^ (61 / 45 : ℝ) ≤ 789151749 / 10000000000 := by
    have e : |zW3 3| = 1536136803 / 10000000000 := by
      have : zW3 3 = 1536136803 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1536136803 / 10000000000) (r := 789151749 / 10000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : |zW3 4| ^ (61 / 45 : ℝ) ≤ 1160860183 / 2000000000 := by
    have e : |zW3 4| = 2677793883 / 4000000000 := by
      have : zW3 4 = 2677793883 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 2677793883 / 4000000000) (r := 1160860183 / 2000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : |zW3 5| ^ (61 / 45 : ℝ) ≤ 840868603 / 10000000000 := by
    have e : |zW3 5| = 321956097 / 2000000000 := by
      have : zW3 5 = 321956097 / 2000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 321956097 / 2000000000) (r := 840868603 / 10000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : |zW3 6| ^ (61 / 45 : ℝ) ≤ 13712653 / 2000000000 := by
    have e : |zW3 6| = 506645331 / 20000000000 := by
      have : zW3 6 = 506645331 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 506645331 / 20000000000) (r := 13712653 / 2000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : |zW3 7| ^ (61 / 45 : ℝ) ≤ 2366251 / 10000000000 := by
    have e : |zW3 7| = 21141057 / 10000000000 := by
      have : zW3 7 = -21141057 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 21141057 / 10000000000) (r := 2366251 / 10000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : |zW3 8| ^ (61 / 45 : ℝ) ≤ 202067 / 1250000000 := by
    have e : |zW3 8| = 7980399 / 5000000000 := by
      have : zW3 8 = 7980399 / 5000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 7980399 / 5000000000) (r := 202067 / 1250000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR : (3842708259 / 5000000000 : ℝ) ≤ thW ^ ((61 / 45 : ℝ) - 1) := by
    have h1 : (29807091890430010127 / 62500000000000000000 : ℝ) ≤ thW := by
      have := Real.quadratic_le_exp_of_nonneg (x := 1 / 250) (by norm_num)
      unfold thW q0
      nlinarith
    rw [show ((61 / 45 : ℝ) - 1) = (((16 : ℕ) : ℝ) / ((45 : ℕ) : ℝ)) by norm_num]
    exact (rpow_down 16 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow (by norm_num) h1 (by norm_num))
  have hE : Real.exp (((61 / 45 : ℝ) - 1) * (12 / 5)) ≤ 11737293437 / 5000000000 := by
    rw [show ((61 / 45 : ℝ) - 1) * (12 / 5) = (((64 : ℕ) : ℝ) / ((75 : ℕ) : ℝ)) by norm_num, ← Real.exp_one_rpow]
    exact (Real.rpow_le_rpow (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 13591409143 / 5000000000))
      (by norm_num)).trans (rpow_up 64 75 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  unfold NormCond
  rw [sum9]
  have p0 : phiW 0 = 0 := rfl
  have p1 : phiW 1 = 0 := rfl
  have p2 : phiW 2 = 0 := rfl
  have p3 : phiW 3 = 0 := rfl
  have p4 : phiW 4 = 0 := rfl
  have p5 : phiW 5 = 0 := rfl
  have p6 : phiW 6 = 0 := rfl
  have p7 : phiW 7 = 12 / 5 := rfl
  have p8 : phiW 8 = 12 / 5 := rfl
  rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, mul_zero, Real.exp_zero]
  have g7 := mul_le_mul h7 hE (Real.exp_pos _).le (by norm_num)
  have g8 := mul_le_mul h8 hE (Real.exp_pos _).le (by norm_num)
  linarith

theorem norm_W3_13_8 : NormCond (H := 8) zW3 phiW thW (13 / 8 : ℝ) := by
  have h0 : |zW3 0| ^ (13 / 8 : ℝ) ≤ 978779 / 2000000000 := by
    have e : |zW3 0| = 9180459 / 1000000000 := by
      have : zW3 0 = 9180459 / 1000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 9180459 / 1000000000) (r := 978779 / 2000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : |zW3 1| ^ (13 / 8 : ℝ) ≤ 2790737 / 625000000 := by
    have e : |zW3 1| = 715775787 / 20000000000 := by
      have : zW3 1 = -715775787 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 715775787 / 20000000000) (r := 2790737 / 625000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : |zW3 2| ^ (13 / 8 : ℝ) ≤ 7558109 / 5000000000 := by
    have e : |zW3 2| = 45942297 / 2500000000 := by
      have : zW3 2 = 45942297 / 2500000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 45942297 / 2500000000) (r := 7558109 / 5000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : |zW3 3| ^ (13 / 8 : ℝ) ≤ 23818729 / 500000000 := by
    have e : |zW3 3| = 1536136803 / 10000000000 := by
      have : zW3 3 = 1536136803 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1536136803 / 10000000000) (r := 23818729 / 500000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : |zW3 4| ^ (13 / 8 : ℝ) ≤ 5209432019 / 10000000000 := by
    have e : |zW3 4| = 2677793883 / 4000000000 := by
      have : zW3 4 = 2677793883 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 2677793883 / 4000000000) (r := 5209432019 / 10000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : |zW3 5| ^ (13 / 8 : ℝ) ≤ 32127419 / 625000000 := by
    have e : |zW3 5| = 321956097 / 2000000000 := by
      have : zW3 5 = 321956097 / 2000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 321956097 / 2000000000) (r := 32127419 / 625000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : |zW3 6| ^ (13 / 8 : ℝ) ≤ 25466563 / 10000000000 := by
    have e : |zW3 6| = 506645331 / 20000000000 := by
      have : zW3 6 = 506645331 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 506645331 / 20000000000) (r := 25466563 / 10000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : |zW3 7| ^ (13 / 8 : ℝ) ≤ 450123 / 10000000000 := by
    have e : |zW3 7| = 21141057 / 10000000000 := by
      have : zW3 7 = -21141057 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 21141057 / 10000000000) (r := 450123 / 10000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : |zW3 8| ^ (13 / 8 : ℝ) ≤ 285079 / 10000000000 := by
    have e : |zW3 8| = 7980399 / 5000000000 := by
      have : zW3 8 = 7980399 / 5000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 7980399 / 5000000000) (r := 285079 / 10000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR : (6295420489 / 10000000000 : ℝ) ≤ thW ^ ((13 / 8 : ℝ) - 1) := by
    have h1 : (29807091890430010127 / 62500000000000000000 : ℝ) ≤ thW := by
      have := Real.quadratic_le_exp_of_nonneg (x := 1 / 250) (by norm_num)
      unfold thW q0
      nlinarith
    rw [show ((13 / 8 : ℝ) - 1) = (((5 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) by norm_num]
    exact (rpow_down 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow (by norm_num) h1 (by norm_num))
  have hE : Real.exp (((13 / 8 : ℝ) - 1) * (12 / 5)) ≤ 44816890707 / 10000000000 := by
    rw [show ((13 / 8 : ℝ) - 1) * (12 / 5) = (((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) by norm_num, ← Real.exp_one_rpow]
    exact (Real.rpow_le_rpow (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 13591409143 / 5000000000))
      (by norm_num)).trans (rpow_up 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  unfold NormCond
  rw [sum9]
  have p0 : phiW 0 = 0 := rfl
  have p1 : phiW 1 = 0 := rfl
  have p2 : phiW 2 = 0 := rfl
  have p3 : phiW 3 = 0 := rfl
  have p4 : phiW 4 = 0 := rfl
  have p5 : phiW 5 = 0 := rfl
  have p6 : phiW 6 = 0 := rfl
  have p7 : phiW 7 = 12 / 5 := rfl
  have p8 : phiW 8 = 12 / 5 := rfl
  rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, mul_zero, Real.exp_zero]
  have g7 := mul_le_mul h7 hE (Real.exp_pos _).le (by norm_num)
  have g8 := mul_le_mul h8 hE (Real.exp_pos _).le (by norm_num)
  linarith

end B3Block.BW3

theorem B3Block.itemBW3 : B3Block.ItemBW3 :=
  ⟨by simpa using B3Block.BW3.norm_W3_61_45, by simpa using B3Block.BW3.norm_W3_13_8⟩
