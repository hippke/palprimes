import B3Block.Statements
set_option linter.style.longLine false
set_option exponentiation.threshold 5000
namespace B3Block.BW5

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

theorem norm_W5_113_59 : NormCond (H := 8) zW5 phiW thW (113 / 59 : ℝ) := by
  have h0 : |zW5 0| ^ (113 / 59 : ℝ) ≤ 3503031721 / 10000000000 := by
    have e : |zW5 0| = 5782869129 / 10000000000 := by
      have : zW5 0 = 5782869129 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 5782869129 / 10000000000) (r := 3503031721 / 10000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : |zW5 1| ^ (113 / 59 : ℝ) ≤ 324158609 / 2500000000 := by
    have e : |zW5 1| = 6883524159 / 20000000000 := by
      have : zW5 1 = 6883524159 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 6883524159 / 20000000000) (r := 324158609 / 2500000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : |zW5 2| ^ (113 / 59 : ℝ) ≤ 7755403 / 400000000 := by
    have e : |zW5 2| = 638051901 / 5000000000 := by
      have : zW5 2 = 638051901 / 5000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 638051901 / 5000000000) (r := 7755403 / 400000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : |zW5 3| ^ (113 / 59 : ℝ) ≤ 66461691 / 10000000000 := by
    have e : |zW5 3| = 1459292961 / 20000000000 := by
      have : zW5 3 = -1459292961 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1459292961 / 20000000000) (r := 66461691 / 10000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : |zW5 4| ^ (113 / 59 : ℝ) ≤ 10518029 / 10000000000 := by
    have e : |zW5 4| = 111465573 / 4000000000 := by
      have : zW5 4 = 111465573 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 111465573 / 4000000000) (r := 10518029 / 10000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : |zW5 5| ^ (113 / 59 : ℝ) ≤ 10853 / 5000000000 := by
    have e : |zW5 5| = 1380069 / 1250000000 := by
      have : zW5 5 = -1380069 / 1250000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1380069 / 1250000000) (r := 10853 / 5000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : |zW5 6| ^ (113 / 59 : ℝ) ≤ 948267 / 10000000000 := by
    have e : |zW5 6| = 158667933 / 20000000000 := by
      have : zW5 6 = -158667933 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 158667933 / 20000000000) (r := 948267 / 10000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : |zW5 7| ^ (113 / 59 : ℝ) ≤ 76393 / 1250000000 := by
    have e : |zW5 7| = 126146307 / 20000000000 := by
      have : zW5 7 = 126146307 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 126146307 / 20000000000) (r := 76393 / 1250000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : |zW5 8| ^ (113 / 59 : ℝ) ≤ 39457 / 5000000000 := by
    have e : |zW5 8| = 21661083 / 10000000000 := by
      have : zW5 8 = -21661083 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 21661083 / 10000000000) (r := 39457 / 5000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR : (2538986991 / 5000000000 : ℝ) ≤ thW ^ ((113 / 59 : ℝ) - 1) := by
    have h1 : (29807091890430010127 / 62500000000000000000 : ℝ) ≤ thW := by
      have := Real.quadratic_le_exp_of_nonneg (x := 1 / 250) (by norm_num)
      unfold thW q0
      nlinarith
    rw [show ((113 / 59 : ℝ) - 1) = (((54 : ℕ) : ℝ) / ((59 : ℕ) : ℝ)) by norm_num]
    exact (rpow_down 54 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow (by norm_num) h1 (by norm_num))
  have hE : Real.exp (((113 / 59 : ℝ) - 1) * (12 / 5)) ≤ 89944720289 / 10000000000 := by
    rw [show ((113 / 59 : ℝ) - 1) * (12 / 5) = (((648 : ℕ) : ℝ) / ((295 : ℕ) : ℝ)) by norm_num, ← Real.exp_one_rpow]
    exact (Real.rpow_le_rpow (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 13591409143 / 5000000000))
      (by norm_num)).trans (rpow_up 648 295 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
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

theorem norm_W5_2_1 : NormCond (H := 8) zW5 phiW thW (2 / 1 : ℝ) := by
  have h0 : |zW5 0| ^ (2 / 1 : ℝ) ≤ 3344157537 / 10000000000 := by
    have e : |zW5 0| = 5782869129 / 10000000000 := by
      have : zW5 0 = 5782869129 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 5782869129 / 10000000000) (r := 3344157537 / 10000000000) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : |zW5 1| ^ (2 / 1 : ℝ) ≤ 592286311 / 5000000000 := by
    have e : |zW5 1| = 6883524159 / 20000000000 := by
      have : zW5 1 = 6883524159 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 6883524159 / 20000000000) (r := 592286311 / 5000000000) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : |zW5 2| ^ (2 / 1 : ℝ) ≤ 40711023 / 2500000000 := by
    have e : |zW5 2| = 638051901 / 5000000000 := by
      have : zW5 2 = 638051901 / 5000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 638051901 / 5000000000) (r := 40711023 / 2500000000) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : |zW5 3| ^ (2 / 1 : ℝ) ≤ 53238399 / 10000000000 := by
    have e : |zW5 3| = 1459292961 / 20000000000 := by
      have : zW5 3 = -1459292961 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1459292961 / 20000000000) (r := 53238399 / 10000000000) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : |zW5 4| ^ (2 / 1 : ℝ) ≤ 7765359 / 10000000000 := by
    have e : |zW5 4| = 111465573 / 4000000000 := by
      have : zW5 4 = 111465573 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 111465573 / 4000000000) (r := 7765359 / 10000000000) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : |zW5 5| ^ (2 / 1 : ℝ) ≤ 1219 / 1000000000 := by
    have e : |zW5 5| = 1380069 / 1250000000 := by
      have : zW5 5 = -1380069 / 1250000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1380069 / 1250000000) (r := 1219 / 1000000000) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : |zW5 6| ^ (2 / 1 : ℝ) ≤ 157347 / 2500000000 := by
    have e : |zW5 6| = 158667933 / 20000000000 := by
      have : zW5 6 = -158667933 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 158667933 / 20000000000) (r := 157347 / 2500000000) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : |zW5 7| ^ (2 / 1 : ℝ) ≤ 397823 / 10000000000 := by
    have e : |zW5 7| = 126146307 / 20000000000 := by
      have : zW5 7 = 126146307 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 126146307 / 20000000000) (r := 397823 / 10000000000) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : |zW5 8| ^ (2 / 1 : ℝ) ≤ 46921 / 10000000000 := by
    have e : |zW5 8| = 21661083 / 10000000000 := by
      have : zW5 8 = -21661083 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 21661083 / 10000000000) (r := 46921 / 10000000000) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR : (2384567351 / 5000000000 : ℝ) ≤ thW ^ ((2 / 1 : ℝ) - 1) := by
    have h1 : (29807091890430010127 / 62500000000000000000 : ℝ) ≤ thW := by
      have := Real.quadratic_le_exp_of_nonneg (x := 1 / 250) (by norm_num)
      unfold thW q0
      nlinarith
    rw [show ((2 / 1 : ℝ) - 1) = (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) by norm_num]
    exact (rpow_down 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow (by norm_num) h1 (by norm_num))
  have hE : Real.exp (((2 / 1 : ℝ) - 1) * (12 / 5)) ≤ 110231763821 / 10000000000 := by
    rw [show ((2 / 1 : ℝ) - 1) * (12 / 5) = (((12 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) by norm_num, ← Real.exp_one_rpow]
    exact (Real.rpow_le_rpow (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 13591409143 / 5000000000))
      (by norm_num)).trans (rpow_up 12 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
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

end B3Block.BW5

theorem B3Block.itemBW5 : B3Block.ItemBW5 :=
  ⟨by simpa using B3Block.BW5.norm_W5_113_59, by simpa using B3Block.BW5.norm_W5_2_1⟩
