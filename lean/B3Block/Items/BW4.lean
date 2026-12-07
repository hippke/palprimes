import B3Block.Statements
set_option linter.style.longLine false
set_option exponentiation.threshold 5000
namespace B3Block.BW4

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

theorem norm_W4_13_8 : NormCond (H := 8) zW4 phiW thW (13 / 8 : ℝ) := by
  have h0 : |zW4 0| ^ (13 / 8 : ℝ) ≤ 459339003 / 10000000000 := by
    have e : |zW4 0| = 1502095101 / 10000000000 := by
      have : zW4 0 = 1502095101 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1502095101 / 10000000000) (r := 459339003 / 10000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : |zW4 1| ^ (13 / 8 : ℝ) ≤ 1205024323 / 2500000000 := by
    have e : |zW4 1| = 12764018169 / 20000000000 := by
      have : zW4 1 = 12764018169 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 12764018169 / 20000000000) (r := 1205024323 / 2500000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : |zW4 2| ^ (13 / 8 : ℝ) ≤ 744826799 / 10000000000 := by
    have e : |zW4 2| = 1011230559 / 5000000000 := by
      have : zW4 2 = 1011230559 / 5000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1011230559 / 5000000000) (r := 744826799 / 10000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : |zW4 3| ^ (13 / 8 : ℝ) ≤ 15938321 / 2000000000 := by
    have e : |zW4 3| = 511165557 / 10000000000 := by
      have : zW4 3 = 511165557 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 511165557 / 10000000000) (r := 15938321 / 2000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : |zW4 4| ^ (13 / 8 : ℝ) ≤ 64585911 / 5000000000 := by
    have e : |zW4 4| = 275233761 / 4000000000 := by
      have : zW4 4 = -275233761 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 275233761 / 4000000000) (r := 64585911 / 5000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : |zW4 5| ^ (13 / 8 : ℝ) ≤ 23864277 / 5000000000 := by
    have e : |zW4 5| = 149147457 / 4000000000 := by
      have : zW4 5 = 149147457 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 149147457 / 4000000000) (r := 23864277 / 5000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : |zW4 6| ^ (13 / 8 : ℝ) ≤ 6314683 / 10000000000 := by
    have e : |zW4 6| = 214790739 / 20000000000 := by
      have : zW4 6 = -214790739 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 214790739 / 20000000000) (r := 6314683 / 10000000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : |zW4 7| ^ (13 / 8 : ℝ) ≤ 4713 / 2500000000 := by
    have e : |zW4 7| = 60003 / 200000000 := by
      have : zW4 7 = -60003 / 200000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 60003 / 200000000) (r := 4713 / 2500000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : |zW4 8| ^ (13 / 8 : ℝ) ≤ 50239 / 2500000000 := by
    have e : |zW4 8| = 25741287 / 20000000000 := by
      have : zW4 8 = 25741287 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 25741287 / 20000000000) (r := 50239 / 2500000000) 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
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

theorem norm_W4_113_59 : NormCond (H := 8) zW4 phiW thW (113 / 59 : ℝ) := by
  have h0 : |zW4 0| ^ (113 / 59 : ℝ) ≤ 66237857 / 2500000000 := by
    have e : |zW4 0| = 1502095101 / 10000000000 := by
      have : zW4 0 = 1502095101 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1502095101 / 10000000000) (r := 66237857 / 2500000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : |zW4 1| ^ (113 / 59 : ℝ) ≤ 846201643 / 2000000000 := by
    have e : |zW4 1| = 12764018169 / 20000000000 := by
      have : zW4 1 = 12764018169 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 12764018169 / 20000000000) (r := 846201643 / 2000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : |zW4 2| ^ (113 / 59 : ℝ) ≤ 234182307 / 5000000000 := by
    have e : |zW4 2| = 1011230559 / 5000000000 := by
      have : zW4 2 = 1011230559 / 5000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 1011230559 / 5000000000) (r := 234182307 / 5000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : |zW4 3| ^ (113 / 59 : ℝ) ≤ 33617631 / 10000000000 := by
    have e : |zW4 3| = 511165557 / 10000000000 := by
      have : zW4 3 = 511165557 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 511165557 / 10000000000) (r := 33617631 / 10000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : |zW4 4| ^ (113 / 59 : ℝ) ≤ 59400263 / 10000000000 := by
    have e : |zW4 4| = 275233761 / 4000000000 := by
      have : zW4 4 = -275233761 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 275233761 / 4000000000) (r := 59400263 / 10000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : |zW4 5| ^ (113 / 59 : ℝ) ≤ 9186209 / 5000000000 := by
    have e : |zW4 5| = 149147457 / 4000000000 := by
      have : zW4 5 = 149147457 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 149147457 / 4000000000) (r := 9186209 / 5000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : |zW4 6| ^ (113 / 59 : ℝ) ≤ 1693701 / 10000000000 := by
    have e : |zW4 6| = 214790739 / 20000000000 := by
      have : zW4 6 = -214790739 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 214790739 / 20000000000) (r := 1693701 / 10000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : |zW4 7| ^ (113 / 59 : ℝ) ≤ 179 / 1000000000 := by
    have e : |zW4 7| = 60003 / 200000000 := by
      have : zW4 7 = -60003 / 200000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 60003 / 200000000) (r := 179 / 1000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : |zW4 8| ^ (113 / 59 : ℝ) ≤ 14559 / 5000000000 := by
    have e : |zW4 8| = 25741287 / 20000000000 := by
      have : zW4 8 = 25741287 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 25741287 / 20000000000) (r := 14559 / 5000000000) 113 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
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

end B3Block.BW4

theorem B3Block.itemBW4 : B3Block.ItemBW4 :=
  ⟨by simpa using B3Block.BW4.norm_W4_13_8, by simpa using B3Block.BW4.norm_W4_113_59⟩
