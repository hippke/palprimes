import KappaP.Statements
import KappaOmega2.SkelLevelK

open Finset in
theorem KappaP.itemA10 : KappaP.ItemA10 := by
  intro hA09 b a hb hL hS
  unfold FamLaw at hL
  unfold SaveFarey at hS
  unfold LevelSmall
  obtain ⟨N₃, hN₃⟩ := hL
  obtain ⟨η, hη, N₁, hN₁⟩ := hS
  set τ : ℝ := ((Palprimes.bigB b).divisors.card : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  obtain ⟨N₂, hN₂⟩ := KappaOmega2.logx_pow_le_rpow b hb hη 5 (show (0 : ℝ) < 8 * τ + 1 by positivity)
  obtain ⟨N₄, hN₄⟩ := KappaOmega2.logx_large b hb 1
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have haN1 : a N 1 = 0 := (hN₃ N hN3).2
  have hx0 : 0 < KappaOmega2.xx b N := KappaOmega2.xx_pos b N hb
  set L := Real.log (KappaOmega2.xx b N) with hL_def
  have hL1 : 1 ≤ L := hN₄ N hN4
  have hL0 : 0 < L := by linarith
  have hL0' : 0 ≤ L := by linarith
  set D := ⌊KappaOmega2.xx b N ^ (85 / 167 : ℝ)⌋₊ with hD
  set Kt : ℝ := KappaOmega2.xx b N ^ (-η) with hKt
  have hF := hN₁ N hN1
  have hlev := hA09 b (b ^ (2 * N + 1)) D (a N) Kt hb haN1 (fun k hk => hF k hk)
  have hH : ∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e ≤ (1 + L) ^ 3 := by
    refine le_trans (Palprimes.sum_three_pow_omega_div_le D) ?_
    have h0 : 0 ≤ ∑ a ∈ Icc 1 D, (1 : ℝ) / a := Finset.sum_nonneg (fun a _ => by positivity)
    have h1 := Palprimes.sum_inv_le_log D
    have hlogD : Real.log D ≤ L := by
      rcases Nat.eq_zero_or_pos D with h | h
      · rw [h]; simp; linarith
      · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast h
        have hx1 := KappaOmega2.one_lt_xx b N hb
        have hDx : (D : ℝ) ≤ KappaOmega2.xx b N := by
          have := Nat.floor_le (Real.rpow_nonneg hx0.le (85 / 167 : ℝ))
          refine le_trans this ?_
          calc KappaOmega2.xx b N ^ (85 / 167 : ℝ) ≤ KappaOmega2.xx b N ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
            _ = KappaOmega2.xx b N := Real.rpow_one _
        exact Real.log_le_log (by linarith) hDx
    have h2 : ∑ a ∈ Icc 1 D, (1 : ℝ) / a ≤ 1 + L := by linarith
    exact pow_le_pow_left₀ h0 h2 3
  have hKt0 : 0 ≤ Kt := Real.rpow_nonneg hx0.le _
  have hKt_mul : KappaOmega2.xx b N ^ η * Kt = 1 := by
    rw [hKt, Real.rpow_neg hx0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx0 η).ne']
  have h8 : (1 + L) ^ 3 ≤ 8 * L ^ 3 := by
    have h2L : 1 + L ≤ 2 * L := by linarith
    calc (1 + L) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ (by linarith) h2L 3
      _ = 8 * L ^ 3 := by ring
  have h1 : τ * (1 + L) ^ 3 * L ^ 2 ≤ τ * (8 * L ^ 3) * L ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hτ0) (by positivity)
  have h3 : τ * (8 * L ^ 3) * L ^ 2 ≤ (8 * τ + 1) * L ^ 5 := by
    have h5 : 0 ≤ L ^ 5 := pow_nonneg hL0' 5
    have e1 : τ * (8 * L ^ 3) * L ^ 2 = 8 * τ * L ^ 5 := by ring
    rw [e1]
    nlinarith
  have h2 : (8 * τ + 1) * L ^ 5 ≤ KappaOmega2.xx b N ^ η := hN₂ N hN2
  have hmain : τ * (1 + L) ^ 3 * L ^ 2 ≤ KappaOmega2.xx b N ^ η := h1.trans (h3.trans h2)
  have hfin : τ * (1 + L) ^ 3 * Kt ≤ 1 / L ^ 2 := by
    rw [le_div_iff₀ (pow_pos hL0 2)]
    have hmul : τ * (1 + L) ^ 3 * L ^ 2 * Kt ≤ KappaOmega2.xx b N ^ η * Kt :=
      mul_le_mul_of_nonneg_right hmain hKt0
    calc τ * (1 + L) ^ 3 * Kt * L ^ 2 = τ * (1 + L) ^ 3 * L ^ 2 * Kt := by ring
      _ ≤ KappaOmega2.xx b N ^ η * Kt := hmul
      _ = 1 := hKt_mul
  calc Omega3.R2.levelSumB b (Sfam b (b ^ (2 * N + 1))) (a N) (∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n) D
        ≤ τ * (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt := hlev
    _ ≤ τ * (1 + L) ^ 3 * Kt :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hτ0) hKt0
    _ ≤ 1 / L ^ 2 := hfin
