import B3High.Statements

namespace B3High.L01
open B3High

lemma sq_le {a : ℕ} {x : ℝ} (_hx : 0 ≤ x) (ha : (a : ℝ) / 2 ^ 40 ≤ x) :
    (sq40 a : ℝ) / 2 ^ 40 ≤ x ^ 2 := by
  unfold sq40
  have hdiv : ((a * a / 2 ^ 40 : ℕ) : ℝ) ≤ (a : ℝ) * a / 2 ^ 40 := by
    have h := (Nat.cast_div_le : ((a * a / 2 ^ 40 : ℕ) : ℝ) ≤ ((a * a : ℕ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ))
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have h1 : ((a * a / 2 ^ 40 : ℕ) : ℝ) / 2 ^ 40 ≤ ((a : ℝ) / 2 ^ 40) ^ 2 := by
    have hpow : ((a : ℝ) / 2 ^ 40) ^ 2 = (a : ℝ) * a / 2 ^ 40 / 2 ^ 40 := by ring
    rw [hpow]
    exact div_le_div_of_nonneg_right hdiv (by positivity)
  have h2 : ((a : ℝ) / 2 ^ 40) ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ (by positivity) ha 2
  exact h1.trans h2

lemma pow_le {a : ℕ} {x : ℝ} (hx : 0 ≤ x) (ha : (a : ℝ) / 2 ^ 40 ≤ x) :
    (pow256 a : ℝ) / 2 ^ 40 ≤ x ^ 256 := by
  unfold pow256
  have h1 := sq_le hx ha
  have h2 := sq_le (by positivity) h1
  have h3 := sq_le (by positivity) h2
  have h4 := sq_le (by positivity) h3
  have h5 := sq_le (by positivity) h4
  have h6 := sq_le (by positivity) h5
  have h7 := sq_le (by positivity) h6
  have h8 := sq_le (by positivity) h7
  calc (sq40 (sq40 (sq40 (sq40 (sq40 (sq40 (sq40 (sq40 a))))))) : ℝ) / 2 ^ 40
      ≤ (((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := h8
    _ = x ^ 256 := by ring

lemma sq_ge {a : ℕ} (ha : 2 ^ 40 ≤ a) : 2 ^ 40 ≤ sq40 a := by
  unfold sq40
  rw [Nat.le_div_iff_mul_le (by positivity)]
  exact Nat.mul_le_mul ha ha

lemma pow_ge {a : ℕ} (ha : 2 ^ 40 ≤ a) : 2 ^ 40 ≤ pow256 a := by
  unfold pow256
  exact sq_ge (sq_ge (sq_ge (sq_ge (sq_ge (sq_ge (sq_ge (sq_ge ha)))))))

end B3High.L01

theorem B3High.itemL01 : B3High.ItemL01 := by
  intro Y
  unfold B3High.expUp
  set u : ℕ := Y * 2 ^ 40 / (10 ^ 14 * 256)
  set T : ℕ := 2 ^ 40 + u + u * u / 2 ^ 41 + u * u * u / (6 * 2 ^ 80)
  set W : ℕ := B3High.pow256 T
  set t : ℝ := (u : ℝ) / 2 ^ 40
  have ht_nn : 0 ≤ t := by positivity
  have hT_ge : 2 ^ 40 ≤ T := by dsimp [T]; omega
  have hW_ge : 2 ^ 40 ≤ W := B3High.L01.pow_ge hT_ge
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  have hW_rpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hdiv2 : ((u * u / 2 ^ 41 : ℕ) : ℝ) ≤ (u : ℝ) * u / 2 ^ 41 := by
    have h := (Nat.cast_div_le : ((u * u / 2 ^ 41 : ℕ) : ℝ) ≤ ((u * u : ℕ) : ℝ) / ((2 ^ 41 : ℕ) : ℝ))
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hdiv3 : ((u * u * u / (6 * 2 ^ 80) : ℕ) : ℝ) ≤ (u : ℝ) * u * u / (6 * 2 ^ 80) := by
    have h := (Nat.cast_div_le : ((u * u * u / (6 * 2 ^ 80) : ℕ) : ℝ) ≤ ((u * u * u : ℕ) : ℝ) / ((6 * 2 ^ 80 : ℕ) : ℝ))
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hT_le : (T : ℝ) / 2 ^ 40 ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    have hTcast : (T : ℝ) = (2 ^ 40 : ℝ) + (u : ℝ) + ((u * u / 2 ^ 41 : ℕ) : ℝ) +
        ((u * u * u / (6 * 2 ^ 80) : ℕ) : ℝ) := by
      dsimp [T]
      simp only [Nat.cast_add]
      norm_num
    have hrhs : (2 ^ 40 + (u : ℝ) + (u : ℝ) * u / 2 ^ 41 + (u : ℝ) * u * u / (6 * 2 ^ 80)) / 2 ^ 40 =
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
      dsimp [t]; field_simp
    rw [← hrhs, hTcast]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hexp_t : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_nn 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hW_le_exp : (W : ℝ) / 2 ^ 40 ≤ (Real.exp t) ^ 256 :=
    B3High.L01.pow_le (Real.exp_pos t).le (hT_le.trans hexp_t)
  have hu_le : (u : ℝ) ≤ (Y : ℝ) * 2 ^ 40 / (10 ^ 14 * 256) := by
    have h := (Nat.cast_div_le : ((Y * 2 ^ 40 / (10 ^ 14 * 256) : ℕ) : ℝ) ≤
      ((Y * 2 ^ 40 : ℕ) : ℝ) / ((10 ^ 14 * 256 : ℕ) : ℝ))
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have h256t : (256 : ℝ) * t ≤ (Y : ℝ) / 10 ^ 14 := by
    dsimp [t]
    have hmul := mul_le_mul_of_nonneg_left hu_le (show (0 : ℝ) ≤ 256 / 2 ^ 40 by positivity)
    have hl : (256 : ℝ) / 2 ^ 40 * (u : ℝ) = (256 : ℝ) * ((u : ℝ) / 2 ^ 40) := by ring
    have hr : (256 : ℝ) / 2 ^ 40 * ((Y : ℝ) * 2 ^ 40 / (10 ^ 14 * 256)) = (Y : ℝ) / 10 ^ 14 := by
      field_simp
    linarith
  have hW_le_expY : (W : ℝ) / 2 ^ 40 ≤ Real.exp ((Y : ℝ) / 10 ^ 14) := by
    calc (W : ℝ) / 2 ^ 40 ≤ (Real.exp t) ^ 256 := hW_le_exp
      _ = Real.exp ((256 : ℕ) * t) := (Real.exp_natCast_mul 256 t).symm
      _ = Real.exp ((256 : ℝ) * t) := by norm_num
      _ ≤ Real.exp ((Y : ℝ) / 10 ^ 14) := Real.exp_le_exp.mpr h256t
  have hexp_inv : Real.exp (-((Y : ℝ) / 10 ^ 14)) ≤ 2 ^ 40 / (W : ℝ) := by
    rw [Real.exp_neg]
    have hinv : (Real.exp ((Y : ℝ) / 10 ^ 14))⁻¹ ≤ ((W : ℝ) / 2 ^ 40)⁻¹ :=
      inv_anti₀ (by positivity) hW_le_expY
    calc (Real.exp ((Y : ℝ) / 10 ^ 14))⁻¹ ≤ ((W : ℝ) / 2 ^ 40)⁻¹ := hinv
      _ = 2 ^ 40 / (W : ℝ) := by field_simp
  have hlt : 2 ^ 80 < W * (2 ^ 80 / W + 1) := Nat.lt_mul_div_succ (2 ^ 80) hW_pos
  have hlt_r : (2 ^ 80 : ℝ) ≤ (W : ℝ) * ((2 ^ 80 / W + 1 : ℕ) : ℝ) := by
    have hle : ((2 ^ 80 : ℕ) : ℝ) ≤ ((W * (2 ^ 80 / W + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hle
  have hfinal : 2 ^ 40 / (W : ℝ) ≤ ((2 ^ 80 / W + 1 : ℕ) : ℝ) / 2 ^ 40 := by
    rw [div_le_div_iff₀ hW_rpos (by positivity)]
    have hpow : (2 ^ 40 : ℝ) * 2 ^ 40 = (2 ^ 80 : ℝ) := by ring
    linarith
  exact hexp_inv.trans hfinal
