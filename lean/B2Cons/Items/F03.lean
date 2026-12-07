import B2Cons.Statements

namespace B2Cons.F03

open Finset

lemma coreN_ge (N : ℕ) (hN : 1 ≤ N) : (9 : ℝ) * N ≤ 10 * (B2Cons.coreN N : ℝ) := by
  have : 9 * N ≤ 10 * B2Cons.coreN N := by unfold B2Cons.coreN; omega
  exact_mod_cast this

lemma log_xN (N : ℕ) : Real.log (B2Level.xN N) = (2 * (N : ℝ) + 1) * Real.log 2 := by
  unfold B2Level.xN
  rw [Real.log_pow]
  push_cast
  ring

lemma second_term (N : ℕ) (hN : 1 ≤ N) :
    B2Level.xN N ^ (B2Level.kap0 / 8) * ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0) ≤
      Real.exp (-(Real.log 2 * B2Level.kap0 / 2)) ^ N := by
  have hx : (0 : ℝ) < B2Level.xN N := by unfold B2Level.xN; positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ B2Cons.coreN N := by positivity
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos h2, ← Real.exp_add,
    ← Real.exp_natCast_mul, log_xN, Real.log_pow]
  apply Real.exp_le_exp.2
  have hP := coreN_ge N hN
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0 < B2Level.kap0 := by unfold B2Level.kap0; norm_num
  have hLκ : 0 ≤ Real.log 2 * B2Level.kap0 := (mul_pos hL hκ).le
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP' : (6 * (N : ℝ) + 1) / 8 - (B2Cons.coreN N : ℝ) ≤ 0 := by linarith
  have hprod := mul_nonpos_of_nonneg_of_nonpos hLκ hP'
  nlinarith [hprod]

end B2Cons.F03

open Finset

theorem B2Cons.itemF03 : B2Cons.ItemF03 := by
  unfold B2Cons.ItemF03
  intro C hC
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hκ : 0 < B2Level.kap0 := by unfold B2Level.kap0; norm_num
  have hρ0 : 0 ≤ Real.exp (-(Real.log 2 * B2Level.kap0 / 2)) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-(Real.log 2 * B2Level.kap0 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.log 2 * B2Level.kap0 := mul_pos hL hκ
    linarith
  obtain ⟨N₁, hN₁⟩ := Palprimes.eventually_poly_geom (1728 * C) 6
    (Real.exp (-(Real.log 2 * B2Level.kap0 / 2))) hρ0 hρ1 (1 / 2) (by norm_num)
  refine ⟨max 100 N₁, fun N hN => ?_⟩
  have hN100 : 100 ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (100 : ℝ) ≤ N := by exact_mod_cast hN100
  have hM : (101 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  -- the logarithm of x
  have hℓ := B2Cons.F03.log_xN N
  have hℓpos : 0 < Real.log (B2Level.xN N) := by
    rw [hℓ]; exact mul_pos (by positivity) hL
  have hℓle : Real.log (B2Level.xN N) ≤ 2 * ((N : ℝ) + 1) := by
    rw [hℓ]
    nlinarith
  -- the factor 8 (1 + ℓ)^3 ℓ^2 is at most 864 M^5
  have hQ : 8 * (1 + Real.log (B2Level.xN N)) ^ 3 * Real.log (B2Level.xN N) ^ 2 ≤
      864 * ((N : ℝ) + 1) ^ 5 := by
    have h1' : 0 ≤ 1 + Real.log (B2Level.xN N) := by linarith
    have h1 : 1 + Real.log (B2Level.xN N) ≤ 3 * ((N : ℝ) + 1) := by linarith
    have h2 : (1 + Real.log (B2Level.xN N)) ^ 3 ≤ (3 * ((N : ℝ) + 1)) ^ 3 :=
      pow_le_pow_left₀ h1' h1 3
    have h3 : Real.log (B2Level.xN N) ^ 2 ≤ (2 * ((N : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ hℓpos.le hℓle 2
    have h4 : 8 * (1 + Real.log (B2Level.xN N)) ^ 3 ≤ 8 * (3 * ((N : ℝ) + 1)) ^ 3 :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h5 := mul_le_mul h4 h3 (sq_nonneg _) (by positivity)
    have e : 8 * (3 * ((N : ℝ) + 1)) ^ 3 * (2 * ((N : ℝ) + 1)) ^ 2 = 864 * ((N : ℝ) + 1) ^ 5 := by
      ring
    calc 8 * (1 + Real.log (B2Level.xN N)) ^ 3 * Real.log (B2Level.xN N) ^ 2
        ≤ 8 * (3 * ((N : ℝ) + 1)) ^ 3 * (2 * ((N : ℝ) + 1)) ^ 2 := h5
      _ = 864 * ((N : ℝ) + 1) ^ 5 := e
  -- the first term: 1/(core+1)^7 ≤ 3/M^7
  have hcore := B2Cons.F03.coreN_ge N (by omega)
  have hT1 : 1 / ((B2Cons.coreN N : ℝ) + 1) ^ 7 ≤ 3 / ((N : ℝ) + 1) ^ 7 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hM' : (N : ℝ) + 1 ≤ 10 / 9 * ((B2Cons.coreN N : ℝ) + 1) := by linarith
    have hpow : ((N : ℝ) + 1) ^ 7 ≤ (10 / 9 * ((B2Cons.coreN N : ℝ) + 1)) ^ 7 :=
      pow_le_pow_left₀ (by positivity) hM' 7
    have h107 : ((10 : ℝ) / 9) ^ 7 ≤ 3 := by norm_num
    calc 1 * ((N : ℝ) + 1) ^ 7 ≤ (10 / 9 * ((B2Cons.coreN N : ℝ) + 1)) ^ 7 := by linarith
      _ = (10 / 9) ^ 7 * ((B2Cons.coreN N : ℝ) + 1) ^ 7 := by ring
      _ ≤ 3 * ((B2Cons.coreN N : ℝ) + 1) ^ 7 := mul_le_mul_of_nonneg_right h107 (by positivity)
  have hQT1 : 8 * (1 + Real.log (B2Level.xN N)) ^ 3 * Real.log (B2Level.xN N) ^ 2 *
      (1 / ((B2Cons.coreN N : ℝ) + 1) ^ 7) ≤ 1 / 2 := by
    have hQ0 : 0 ≤ 1 / ((B2Cons.coreN N : ℝ) + 1) ^ 7 := by positivity
    calc 8 * (1 + Real.log (B2Level.xN N)) ^ 3 * Real.log (B2Level.xN N) ^ 2 *
          (1 / ((B2Cons.coreN N : ℝ) + 1) ^ 7)
        ≤ 864 * ((N : ℝ) + 1) ^ 5 * (1 / ((B2Cons.coreN N : ℝ) + 1) ^ 7) :=
          mul_le_mul_of_nonneg_right hQ hQ0
      _ ≤ 864 * ((N : ℝ) + 1) ^ 5 * (3 / ((N : ℝ) + 1) ^ 7) :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ = 2592 / ((N : ℝ) + 1) ^ 2 := by
          field_simp
          ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  -- the second term
  have hPle := B2Cons.F03.second_term N (by omega)
  have hP0 : 0 ≤ B2Level.xN N ^ (B2Level.kap0 / 8) * ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0) := by
    have hx : (0 : ℝ) < B2Level.xN N := by unfold B2Level.xN; positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ B2Cons.coreN N := by positivity
    exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg h2.le _)
  have hS2 : C * (2 * (N : ℝ) + 2) * B2Level.xN N ^ (B2Level.kap0 / 8) *
      ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0) ≤
      2 * C * ((N : ℝ) + 1) * Real.exp (-(Real.log 2 * B2Level.kap0 / 2)) ^ N := by
    calc C * (2 * (N : ℝ) + 2) * B2Level.xN N ^ (B2Level.kap0 / 8) *
          ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0)
        = C * (2 * (N : ℝ) + 2) * (B2Level.xN N ^ (B2Level.kap0 / 8) *
          ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0)) := by ring
      _ ≤ C * (2 * (N : ℝ) + 2) * Real.exp (-(Real.log 2 * B2Level.kap0 / 2)) ^ N :=
          mul_le_mul_of_nonneg_left hPle (mul_nonneg hC (by positivity))
      _ = 2 * C * ((N : ℝ) + 1) * Real.exp (-(Real.log 2 * B2Level.kap0 / 2)) ^ N := by ring
  have hQS2 : 8 * (1 + Real.log (B2Level.xN N)) ^ 3 * Real.log (B2Level.xN N) ^ 2 *
      (C * (2 * (N : ℝ) + 2) * B2Level.xN N ^ (B2Level.kap0 / 8) *
        ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0)) ≤ 1 / 2 := by
    have hS20 : 0 ≤ C * (2 * (N : ℝ) + 2) * B2Level.xN N ^ (B2Level.kap0 / 8) *
        ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0) := by
      have hx : (0 : ℝ) < B2Level.xN N := by unfold B2Level.xN; positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ B2Cons.coreN N := by positivity
      have : C * (2 * (N : ℝ) + 2) * B2Level.xN N ^ (B2Level.kap0 / 8) *
          ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0) =
          C * (2 * (N : ℝ) + 2) * (B2Level.xN N ^ (B2Level.kap0 / 8) *
          ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0)) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg hC (by positivity))
        (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg h2.le _))
    have hmain := hN₁ N hNN₁
    calc 8 * (1 + Real.log (B2Level.xN N)) ^ 3 * Real.log (B2Level.xN N) ^ 2 *
          (C * (2 * (N : ℝ) + 2) * B2Level.xN N ^ (B2Level.kap0 / 8) *
            ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0))
        ≤ 864 * ((N : ℝ) + 1) ^ 5 * (2 * C * ((N : ℝ) + 1) * Real.exp (-(Real.log 2 * B2Level.kap0 / 2)) ^ N) :=
          mul_le_mul hQ hS2 hS20 (by positivity)
      _ = 1728 * C * ((N : ℝ) + 1) ^ 6 * Real.exp (-(Real.log 2 * B2Level.kap0 / 2)) ^ N := by ring
      _ ≤ 1 / 2 := hmain
  -- assemble
  rw [le_div_iff₀ (pow_pos hℓpos 2)]
  have e : 8 * (1 + Real.log (B2Level.xN N)) ^ 3 *
      (1 / ((B2Cons.coreN N : ℝ) + 1) ^ 7 +
        C * (2 * (N : ℝ) + 2) * B2Level.xN N ^ (B2Level.kap0 / 8) *
          ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0)) * Real.log (B2Level.xN N) ^ 2 =
      8 * (1 + Real.log (B2Level.xN N)) ^ 3 * Real.log (B2Level.xN N) ^ 2 *
        (1 / ((B2Cons.coreN N : ℝ) + 1) ^ 7) +
      8 * (1 + Real.log (B2Level.xN N)) ^ 3 * Real.log (B2Level.xN N) ^ 2 *
        (C * (2 * (N : ℝ) + 2) * B2Level.xN N ^ (B2Level.kap0 / 8) *
          ((2 : ℝ) ^ B2Cons.coreN N) ^ (-B2Level.kap0)) := by
    ring
  linarith [hQT1, hQS2]
