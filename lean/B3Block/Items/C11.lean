import B3Block.Statements

namespace B3Block.C11
open B3Block Finset

/-- Chord bound from convexity of `exp`: `exp (12y/5) ≤ 1 + 2y (exp (6/5) - 1)` on `[0, 1/2]`. -/
lemma exp_chord (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    Real.exp (12 / 5 * y) ≤ 1 + 2 * y * (Real.exp (6 / 5) - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ (6 / 5 : ℝ)) (Set.mem_univ (0 : ℝ))
    (by linarith : (0 : ℝ) ≤ 2 * y) (by linarith : (0 : ℝ) ≤ 1 - 2 * y)
    (by ring : 2 * y + (1 - 2 * y) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have e : 2 * y * (6 / 5) = 12 / 5 * y := by ring
  rw [e] at h
  linarith

/-- `exp (6/5) ≤ 17/5`. -/
lemma exp_six_fifths : Real.exp (6 / 5) ≤ 17 / 5 := by
  have e1 : Real.exp (6 / 5) = Real.exp 1 * Real.exp (1 / 5) := by
    rw [← Real.exp_add]
    norm_num
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 5) < 1 / (1 - 1 / 5) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have h3 : (1 : ℝ) / (1 - 1 / 5) = 5 / 4 := by norm_num
  rw [h3] at h2
  have hpos : 0 < Real.exp (1 / 5) := Real.exp_pos _
  rw [e1]
  nlinarith [mul_nonneg (sub_nonneg.2 h1.le) hpos.le]

end B3Block.C11

theorem B3Block.itemC11 : B3Block.ItemC11 := by
  intro hC10 n y hn hny1 hy2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinvpos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.2 (by linarith)
  have hy0 : 0 < y := lt_of_lt_of_le hinvpos hny1
  have hC := hC10 y hy0 hy2
  -- elementary facts on `y`
  have hq0 : 0 < y * (1 - y) := mul_pos hy0 (by linarith)
  have hq_half : y / 2 ≤ y * (1 - y) := by
    nlinarith [mul_nonneg hy0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - y)]
  have hq_quarter : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
  -- bounds on exp(12y/5)
  have hL_lo : 1 + 12 / 5 * y ≤ Real.exp (12 / 5 * y) := by
    linarith [Real.add_one_le_exp (12 / 5 * y)]
  have hL_chord := B3Block.C11.exp_chord y hy0.le hy2
  have hE := B3Block.C11.exp_six_fifths
  have hL_up : Real.exp (12 / 5 * y) ≤ 17 / 5 := by
    have : Real.exp (12 / 5 * y) ≤ Real.exp (6 / 5) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hLm1 : Real.exp (12 / 5 * y) - 1 ≤ 24 / 5 * y := by
    have := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 2 * y)
    linarith
  -- facts on `s = r₇ y`, `r = r₄ y`, `t = √2`
  have hs0 : 0 < r7 y := by
    unfold r7
    exact Real.sqrt_pos.2 hq0
  have hs2 : r7 y ^ 2 = y * (1 - y) := by
    unfold r7
    exact Real.sq_sqrt hq0.le
  have hsle : r7 y ≤ 1 / 2 := by nlinarith
  have hsy : y ≤ r7 y := by
    nlinarith [mul_nonneg hs0.le (sub_nonneg.2 hsle)]
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < Real.sqrt 2 := by positivity
  have ht_lo : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have ht_hi : Real.sqrt 2 ≤ 2 := by nlinarith
  have ht1 : (1 : ℝ) ≤ Real.sqrt 2 := by linarith
  have hinv_le : 1 / Real.sqrt 2 ≤ 7072 / 10000 := by
    rw [div_le_iff₀ ht0]
    linarith
  have hinv_ge : 1 / 2 ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ ht0]
    linarith
  have hinv1 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_iff₀ ht0]
    linarith
  have hinv2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, ht2]
  have hr_lo : 1 / 2 ≤ r4 y := le_min hinv_ge (by linarith)
  have hr_up : r4 y ≤ 7072 / 10000 := le_trans (min_le_left _ _) hinv_le
  -- abbreviations
  set L := Real.exp (12 / 5 * y) with hLdef
  set s := r7 y with hsdef
  set r := r4 y with hrdef
  set t := Real.sqrt 2 with htdef
  set q := y * (1 - y) with hqdef
  -- the three weights
  obtain ⟨wA, hwA⟩ : ∃ w : ℝ, w = (L - 1) * (1 / t) := ⟨_, rfl⟩
  obtain ⟨wC, hwC⟩ : ∃ w : ℝ, w = L * wA / s := ⟨_, rfl⟩
  obtain ⟨wD, hwD⟩ : ∃ w : ℝ, w = (L - r) * wC / s := ⟨_, rfl⟩
  have hwA0 : 0 ≤ wA := by
    rw [hwA]
    exact mul_nonneg (by linarith) (by positivity)
  -- lower and upper bounds on wA
  have hwA_lo : 6 / 5 * y ≤ wA := by
    have h := mul_le_mul (by linarith : 12 / 5 * y ≤ L - 1) hinv_ge (by norm_num)
      (by linarith : (0 : ℝ) ≤ L - 1)
    rw [hwA]
    linarith
  have hwA_up : wA ≤ 24 / 5 * y := by
    have h := mul_le_mul_of_nonneg_left hinv1 (by linarith : (0 : ℝ) ≤ L - 1)
    rw [hwA]
    linarith
  -- wC and wD are expressed through wA
  have hwC_ge : 2 * wA ≤ wC := by
    rw [hwC, le_div_iff₀ hs0]
    linarith [mul_nonneg hwA0 (by linarith : (0 : ℝ) ≤ L - 2 * s)]
  have hwC_eq : s * wC = L * wA := by
    rw [hwC]
    field_simp
  have hsD : s * wD = (L - r) * wC := by
    rw [hwD]
    field_simp
  have hwD_eq : wD * q = (L - r) * L * wA := by
    have hq' : q = s ^ 2 := hs2.symm
    linear_combination wD * hq' + s * hsD + (L - r) * hwC_eq
  have hwD_ge : wA ≤ wD := by
    rw [hwD, le_div_iff₀ hs0]
    have hLr0 : 0 ≤ L - r := by linarith
    linarith [mul_nonneg hLr0 (sub_nonneg.2 hwC_ge), mul_nonneg hwA0
      (by linarith : (0 : ℝ) ≤ 2 * (L - r) - s)]
  have hwC_ge' : wA ≤ wC := by linarith
  -- the four conditions
  obtain ⟨wA', hwA'⟩ : ∃ w : ℝ, w = wA := ⟨_, rfl⟩
  refine ⟨wA, wC, wD, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · -- wA ≤ 100 is wA ≤ 24/5 y ≤ 100
    linarith
  · -- wC ≤ 100
    rw [hwC, div_le_iff₀ hs0]
    have : L * wA ≤ 17 / 5 * wA := mul_le_mul_of_nonneg_right hL_up hwA0
    linarith
  · -- wD ≤ 100
    have hLr : L - r ≤ 29 / 10 := by linarith
    have A1 : (L - r) * L ≤ 29 / 10 * (17 / 5) :=
      mul_le_mul hLr hL_up (by linarith) (by norm_num)
    have A2 : (L - r) * L * wA ≤ 29 / 10 * (17 / 5) * wA :=
      mul_le_mul_of_nonneg_right A1 hwA0
    apply le_of_mul_le_mul_right _ hq0
    rw [hwD_eq]
    linarith [A2, hwA_up, hq_half, hy0]
  · -- row 1
    have e : 2 * (1 / t) * wA = L - 1 := by
      rw [hwA]
      linear_combination (2 * (L - 1)) * hinv2
    linarith
  · -- row 2
    linarith [hwC_eq, mul_nonneg hwA0 hwA0]
  · -- row 3
    linarith [hsD]
  · -- row 4
    have hfin : (1 + 3 / 2 * (L - 1)) * q ≤ (L - 1) * (L ^ 2 * (L - r)) := by
      linarith [hC]
    have hp : (0 : ℝ) ≤ 1 / t := by positivity
    have key := mul_le_mul_of_nonneg_left hfin hp
    have e : L * wD * q = L ^ 2 * (L - r) * wA := by
      linear_combination L * hwD_eq
    apply le_of_mul_le_mul_right _ hq0
    rw [e, hwA]
    linarith [key]
