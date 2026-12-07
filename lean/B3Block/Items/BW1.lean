import B3Block.Statements
set_option linter.style.longLine false
set_option exponentiation.threshold 5000
namespace B3Block.BW1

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

theorem norm_W1_1_1 : NormCond (H := 8) zW1 phiW thW 1 := by
  unfold NormCond
  rw [sum9]
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one, Real.rpow_one, Real.rpow_zero]
  have e0 : zW1 0 = 0 := rfl
  have e1 : zW1 1 = 0 := rfl
  have e2 : zW1 2 = 0 := rfl
  have e3 : zW1 3 = 27 / 200 := rfl
  have e4 : zW1 4 = 73 / 100 := rfl
  have e5 : zW1 5 = 27 / 200 := rfl
  have e6 : zW1 6 = 0 := rfl
  have e7 : zW1 7 = 0 := rfl
  have e8 : zW1 8 = 0 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  norm_num

theorem norm_W1_13_12 : NormCond (H := 8) zW1 phiW thW (13 / 12 : ℝ) := by
  have h0 : |zW1 0| ^ (13 / 12 : ℝ) ≤ 0 := by
    have e : zW1 0 = 0 := rfl
    rw [e, abs_zero, Real.zero_rpow (by norm_num)]
  have h1 : |zW1 1| ^ (13 / 12 : ℝ) ≤ 0 := by
    have e : zW1 1 = 0 := rfl
    rw [e, abs_zero, Real.zero_rpow (by norm_num)]
  have h2 : |zW1 2| ^ (13 / 12 : ℝ) ≤ 0 := by
    have e : zW1 2 = 0 := rfl
    rw [e, abs_zero, Real.zero_rpow (by norm_num)]
  have h3 : |zW1 3| ^ (13 / 12 : ℝ) ≤ 1142514137 / 10000000000 := by
    have e : |zW1 3| = 27 / 200 := by
      have : zW1 3 = 27 / 200 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 27 / 200) (r := 1142514137 / 10000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : |zW1 4| ^ (13 / 12 : ℝ) ≤ 3555519811 / 5000000000 := by
    have e : |zW1 4| = 73 / 100 := by
      have : zW1 4 = 73 / 100 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 73 / 100) (r := 3555519811 / 5000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : |zW1 5| ^ (13 / 12 : ℝ) ≤ 1142514137 / 10000000000 := by
    have e : |zW1 5| = 27 / 200 := by
      have : zW1 5 = 27 / 200 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 27 / 200) (r := 1142514137 / 10000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : |zW1 6| ^ (13 / 12 : ℝ) ≤ 0 := by
    have e : zW1 6 = 0 := rfl
    rw [e, abs_zero, Real.zero_rpow (by norm_num)]
  have h7 : |zW1 7| ^ (13 / 12 : ℝ) ≤ 0 := by
    have e : zW1 7 = 0 := rfl
    rw [e, abs_zero, Real.zero_rpow (by norm_num)]
  have h8 : |zW1 8| ^ (13 / 12 : ℝ) ≤ 0 := by
    have e : zW1 8 = 0 := rfl
    rw [e, abs_zero, Real.zero_rpow (by norm_num)]
  have hR : (4700816553 / 5000000000 : ℝ) ≤ thW ^ ((13 / 12 : ℝ) - 1) := by
    have h1 : (29807091890430010127 / 62500000000000000000 : ℝ) ≤ thW := by
      have := Real.quadratic_le_exp_of_nonneg (x := 1 / 250) (by norm_num)
      unfold thW q0
      nlinarith
    rw [show ((13 / 12 : ℝ) - 1) = (((1 : ℕ) : ℝ) / ((12 : ℕ) : ℝ)) by norm_num]
    exact (rpow_down 1 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow (by norm_num) h1 (by norm_num))
  have hE : Real.exp (((13 / 12 : ℝ) - 1) * (12 / 5)) ≤ 6107013791 / 5000000000 := by
    rw [show ((13 / 12 : ℝ) - 1) * (12 / 5) = (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) by norm_num, ← Real.exp_one_rpow]
    exact (Real.rpow_le_rpow (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 13591409143 / 5000000000))
      (by norm_num)).trans (rpow_up 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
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

end B3Block.BW1

theorem B3Block.itemBW1 : B3Block.ItemBW1 :=
  ⟨by simpa using B3Block.BW1.norm_W1_1_1, by simpa using B3Block.BW1.norm_W1_13_12⟩
