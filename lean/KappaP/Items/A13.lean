import KappaP.Statements

open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace KappaP.A13

open Finset

theorem lt_pow_self' (b : ℕ) (hb : 2 ≤ b) : ∀ k : ℕ, k < b ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := lt_pow_self' b hb k
    have hpos : 0 < b ^ k := pow_pos (by omega) k
    rw [pow_succ]
    nlinarith

theorem xx_large' (b : ℕ) (hb : 2 ≤ b) (X : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, X ≤ KappaOmega2.xx b N := by
  refine ⟨⌈X⌉₊, fun N hN => ?_⟩
  have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have h2 : (⌈X⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3 : 2 * N + 1 < b ^ (2 * N + 1) := lt_pow_self' b hb (2 * N + 1)
  have h4 : ((2 * N + 1 : ℕ) : ℝ) < ((b ^ (2 * N + 1) : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at h4
  have h5 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold KappaOmega2.xx
  linarith

theorem logx_large' (b : ℕ) (hb : 2 ≤ b) (C : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, C ≤ Real.log (KappaOmega2.xx b N) := by
  obtain ⟨N₀, h⟩ := xx_large' b hb (Real.exp C)
  refine ⟨N₀, fun N hN => ?_⟩
  have := Real.log_le_log (Real.exp_pos C) (h N hN)
  rwa [Real.log_exp] at this

theorem rpow_thS2 (x : ℝ) (hx : 0 ≤ x) : (x ^ (85 / 167 : ℝ)) ^ (1 / Omega3.thS2) = x := by
  unfold Omega3.thS2
  rw [← Real.rpow_mul hx]
  norm_num

theorem rpow_mm (x : ℝ) (hx : 0 ≤ x) : (x ^ (85 / 167 : ℝ)) ^ Omega3.mm = x ^ (1 / 167 : ℝ) := by
  unfold Omega3.mm
  rw [← Real.rpow_mul hx]
  congr 1
  norm_num

theorem final_arith (c₂ K L G : ℝ) (hL : 0 < L)
    (hbig : 2 * (K + 1) ≤ c₂ * L) (h : c₂ / L - K * (1 / L ^ 2) - 1 / L ^ 2 ≤ G) :
    c₂ / (2 * L) ≤ G := by
  have hL0 : L ≠ 0 := hL.ne'
  have e : c₂ / L - K * (1 / L ^ 2) - 1 / L ^ 2 - c₂ / (2 * L)
      = (c₂ * L - 2 * (K + 1)) / (2 * L ^ 2) := by
    field_simp
    ring
  have hnn : 0 ≤ (c₂ * L - 2 * (K + 1)) / (2 * L ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  linarith

end KappaP.A13

open KappaP KappaP.A13 Finset in
theorem KappaP.itemA13 : KappaP.ItemA13 := by
  unfold KappaP.ItemA13
  intro hsieve b a hb hL hM hLS hSQ
  unfold KappaP.FamLaw at hL
  unfold KappaP.FamMass at hM
  unfold KappaP.LevelSmall at hLS
  unfold KappaP.SquaresSmall at hSQ
  unfold KappaP.FamGood
  obtain ⟨c, hc, K, hK, y₀, hS⟩ := hsieve b hb
  obtain ⟨N₁, hN₁⟩ := hL
  obtain ⟨c₁, hc₁, N₂, hN₂⟩ := hM
  obtain ⟨N₃, hN₃⟩ := hLS
  obtain ⟨N₄, hN₄⟩ := hSQ
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hxpos : ∀ N : ℕ, 0 < KappaOmega2.xx b N := fun N => pow_pos hb' _
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂ : ℝ, c₂ = c * c₁ * (167 / 85) := ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := by
    rw [hc₂def]
    exact mul_pos (mul_pos hc hc₁) (by norm_num)
  have hM1 : (0 : ℝ) ≤ max y₀ 1 := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨N₅, hN₅⟩ := xx_large' b hb (max y₀ 1 ^ (167 / 85 : ℝ))
  obtain ⟨N₆, hN₆⟩ := logx_large' b hb (2 * (K + 1) / c₂)
  refine ⟨c₂ / 2, div_pos hc₂ two_pos, N₁ + N₂ + N₃ + N₄ + N₅ + N₆, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := by omega
  have hN2 : N₂ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hN4 : N₄ ≤ N := by omega
  have hN5 : N₅ ≤ N := by omega
  have hN6 : N₆ ≤ N := by omega
  obtain ⟨hw, -⟩ := hN₁ N hN1
  unfold KappaOmega2.IsDigitWeight at hw
  obtain ⟨hnn, -⟩ := hw
  have hX0 : 0 ≤ ∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n :=
    Finset.sum_nonneg (fun n _ => hnn n)
  have hy0 : y₀ ≤ KappaOmega2.xx b N ^ (85 / 167 : ℝ) := by
    have h1 : max y₀ 1 ^ (167 / 85 : ℝ) ≤ KappaOmega2.xx b N := hN₅ N hN5
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hM1 _) h1 (by norm_num : (0 : ℝ) ≤ 85 / 167)
    rw [← Real.rpow_mul hM1, show (167 / 85 : ℝ) * (85 / 167) = 1 by norm_num, Real.rpow_one] at h2
    exact le_trans (le_max_left _ _) h2
  have hL6 : 2 * (K + 1) / c₂ ≤ Real.log (KappaOmega2.xx b N) := hN₆ N hN6
  rw [div_le_iff₀ hc₂] at hL6
  set L := Real.log (KappaOmega2.xx b N) with hLdef
  have hLpos : 0 < L := by
    by_contra hneg
    have hle : L ≤ 0 := not_lt.mp hneg
    nlinarith
  have hbig : 2 * (K + 1) ≤ c₂ * L := by rw [mul_comm c₂ L]; exact hL6
  have hYlog : Real.log (KappaOmega2.xx b N ^ (85 / 167 : ℝ)) = 85 / 167 * L :=
    Real.log_rpow (hxpos N) _
  have hmem : ∀ n ∈ Sfam b (b ^ (2 * N + 1)),
      2 ≤ n ∧ (n : ℝ) < (KappaOmega2.xx b N ^ (85 / 167 : ℝ)) ^ (1 / Omega3.thS2) ∧
        Nat.Coprime n (Palprimes.bigB b) := by
    intro n hn
    unfold Sfam at hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨h2, hlt⟩, hcop⟩ := hn
    refine ⟨h2, ?_, hcop⟩
    rw [rpow_thS2 _ (hxpos N).le]
    have h3 : (n : ℝ) < ((b ^ (2 * N + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at h3
    exact h3
  have hsv := hS (KappaOmega2.xx b N ^ (85 / 167 : ℝ)) hy0 (Sfam b (b ^ (2 * N + 1))) (a N)
    (∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n) hmem hnn hX0
  have hXc : c₁ ≤ ∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n := hN₂ N hN2
  have hA : c₂ / L ≤ (c * (∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n)) /
      Real.log (KappaOmega2.xx b N ^ (85 / 167 : ℝ)) := by
    rw [hYlog, hc₂def, show c * (∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n) / (85 / 167 * L)
      = c * (∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n) * (167 / 85) / L by ring]
    apply div_le_div_of_nonneg_right _ hLpos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXc hc.le) (by norm_num)
  have hLev : Omega3.R2.levelSumB b (Sfam b (b ^ (2 * N + 1))) (a N)
      (∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n) ⌊KappaOmega2.xx b N ^ (85 / 167 : ℝ)⌋₊
      ≤ 1 / L ^ 2 := hN₃ N hN3
  have hKl := mul_le_mul_of_nonneg_left hLev hK
  have hSq : Omega3.R2.sqSum (Sfam b (b ^ (2 * N + 1))) (a N) (KappaOmega2.xx b N ^ (85 / 167 : ℝ))
      ≤ 1 / L ^ 2 := hN₄ N hN4
  have hcomb : c₂ / L - K * (1 / L ^ 2) - 1 / L ^ 2 ≤ Omega3.R2.goodSum2 (Sfam b (b ^ (2 * N + 1)))
      (a N) (KappaOmega2.xx b N ^ (85 / 167 : ℝ)) := by
    linarith [hA, hKl, hSq, hsv]
  have hfin := final_arith c₂ K L _ hLpos hbig hcomb
  have hG : Omega3.R2.goodSum2 (Sfam b (b ^ (2 * N + 1))) (a N) (KappaOmega2.xx b N ^ (85 / 167 : ℝ))
      = ∑ n ∈ (Sfam b (b ^ (2 * N + 1))).filter
          (fun n => Ω n ≤ 2 ∧ ∀ p ∈ n.primeFactors, KappaOmega2.xx b N ^ (1 / 167 : ℝ) < (p : ℝ)),
          a N n := by
    unfold Omega3.R2.goodSum2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have key : Omega3.R2.IsGood2 (KappaOmega2.xx b N ^ (85 / 167 : ℝ)) n ↔
        (Ω n ≤ 2 ∧ ∀ p ∈ n.primeFactors, KappaOmega2.xx b N ^ (1 / 167 : ℝ) < (p : ℝ)) := by
      unfold Omega3.R2.IsGood2
      rw [rpow_mm _ (hxpos N).le]
    by_cases h : Omega3.R2.IsGood2 (KappaOmega2.xx b N ^ (85 / 167 : ℝ)) n
    · rw [if_pos h, if_pos (key.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]
  calc c₂ / 2 / L = c₂ / (2 * L) := by ring
    _ ≤ _ := hfin
    _ = _ := hG
