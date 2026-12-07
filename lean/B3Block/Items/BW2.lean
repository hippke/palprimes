import B3Block.Statements
set_option linter.style.longLine false
set_option exponentiation.threshold 5000
namespace B3Block.BW2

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

theorem norm_W2_13_12 : NormCond (H := 8) zW2 phiW thW (13 / 12 : ℝ) := by
  have h0 : |zW2 0| ^ (13 / 12 : ℝ) ≤ 28789121 / 5000000000 := by
    have e : |zW2 0| = 171228561 / 20000000000 := by
      have : zW2 0 = 171228561 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 171228561 / 20000000000) (r := 28789121 / 5000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : |zW2 1| ^ (13 / 12 : ℝ) ≤ 1182458261 / 10000000000 := by
    have e : |zW2 1| = 174188709 / 1250000000 := by
      have : zW2 1 = 174188709 / 1250000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 174188709 / 1250000000) (r := 1182458261 / 10000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : |zW2 2| ^ (13 / 12 : ℝ) ≤ 6892638477 / 10000000000 := by
    have e : |zW2 2| = 3546397311 / 5000000000 := by
      have : zW2 2 = 3546397311 / 5000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 3546397311 / 5000000000) (r := 6892638477 / 10000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : |zW2 3| ^ (13 / 12 : ℝ) ≤ 1166755397 / 10000000000 := by
    have e : |zW2 3| = 550567527 / 4000000000 := by
      have : zW2 3 = 550567527 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 550567527 / 4000000000) (r := 1166755397 / 10000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : |zW2 4| ^ (13 / 12 : ℝ) ≤ 27795901 / 5000000000 := by
    have e : |zW2 4| = 5180259 / 625000000 := by
      have : zW2 4 = 5180259 / 625000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 5180259 / 625000000) (r := 27795901 / 5000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : |zW2 5| ^ (13 / 12 : ℝ) ≤ 70929 / 2000000000 := by
    have e : |zW2 5| = 780039 / 10000000000 := by
      have : zW2 5 = -780039 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 780039 / 10000000000) (r := 70929 / 2000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : |zW2 6| ^ (13 / 12 : ℝ) ≤ 14990843 / 10000000000 := by
    have e : |zW2 6| = 6180309 / 2500000000 := by
      have : zW2 6 = -6180309 / 2500000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 6180309 / 2500000000) (r := 14990843 / 10000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : |zW2 7| ^ (13 / 12 : ℝ) ≤ 2671297 / 10000000000 := by
    have e : |zW2 7| = 10060503 / 20000000000 := by
      have : zW2 7 = -10060503 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 10060503 / 20000000000) (r := 2671297 / 10000000000) 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : |zW2 8| ^ (13 / 12 : ℝ) ≤ 0 := by
    have e : zW2 8 = 0 := rfl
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

theorem norm_W2_61_45 : NormCond (H := 8) zW2 phiW thW (61 / 45 : ℝ) := by
  have h0 : |zW2 0| ^ (61 / 45 : ℝ) ≤ 7878101 / 5000000000 := by
    have e : |zW2 0| = 171228561 / 20000000000 := by
      have : zW2 0 = 171228561 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 171228561 / 20000000000) (r := 7878101 / 5000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : |zW2 1| ^ (61 / 45 : ℝ) ≤ 172875539 / 2500000000 := by
    have e : |zW2 1| = 174188709 / 1250000000 := by
      have : zW2 1 = 174188709 / 1250000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 174188709 / 1250000000) (r := 172875539 / 2500000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : |zW2 2| ^ (61 / 45 : ℝ) ≤ 6277325907 / 10000000000 := by
    have e : |zW2 2| = 3546397311 / 5000000000 := by
      have : zW2 2 = 3546397311 / 5000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 3546397311 / 5000000000) (r := 6277325907 / 10000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : |zW2 3| ^ (61 / 45 : ℝ) ≤ 21250963 / 312500000 := by
    have e : |zW2 3| = 550567527 / 4000000000 := by
      have : zW2 3 = 550567527 / 4000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 550567527 / 4000000000) (r := 21250963 / 312500000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : |zW2 4| ^ (61 / 45 : ℝ) ≤ 3769749 / 2500000000 := by
    have e : |zW2 4| = 5180259 / 625000000 := by
      have : zW2 4 = 5180259 / 625000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 5180259 / 625000000) (r := 3769749 / 2500000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : |zW2 5| ^ (61 / 45 : ℝ) ≤ 27011 / 10000000000 := by
    have e : |zW2 5| = 780039 / 10000000000 := by
      have : zW2 5 = -780039 / 10000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 780039 / 10000000000) (r := 27011 / 10000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : |zW2 6| ^ (61 / 45 : ℝ) ≤ 2925243 / 10000000000 := by
    have e : |zW2 6| = 6180309 / 2500000000 := by
      have : zW2 6 = -6180309 / 2500000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 6180309 / 2500000000) (r := 2925243 / 10000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : |zW2 7| ^ (61 / 45 : ℝ) ≤ 168963 / 5000000000 := by
    have e : |zW2 7| = 10060503 / 20000000000 := by
      have : zW2 7 = -10060503 / 20000000000 := rfl
      rw [this]; norm_num [abs_of_neg]
    rw [e]; exact_mod_cast rpow_up (x := 10060503 / 20000000000) (r := 168963 / 5000000000) 61 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : |zW2 8| ^ (61 / 45 : ℝ) ≤ 0 := by
    have e : zW2 8 = 0 := rfl
    rw [e, abs_zero, Real.zero_rpow (by norm_num)]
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

end B3Block.BW2

theorem B3Block.itemBW2 : B3Block.ItemBW2 :=
  ⟨by simpa using B3Block.BW2.norm_W2_13_12, by simpa using B3Block.BW2.norm_W2_61_45⟩
