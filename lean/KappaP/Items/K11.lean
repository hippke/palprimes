import KappaP.Statements
import KappaOmega2.SkelLevelK

namespace KappaP.K11
open Finset

/-- A cosine majorant stays one after its zero-mass is enlarged. -/
lemma cosMaj_mono {x : ℝ} {F : ℝ → ℂ} {p V V' A : ℝ} (h : CosMaj x F p V A) (hV : V ≤ V') :
    CosMaj x F p V' A := by
  unfold CosMaj at h ⊢
  obtain ⟨ι, I, c, φ, hc, hF, h1, h2, h3⟩ := h
  exact ⟨ι, I, c, φ, hc, hF, h1.trans hV, h2, h3⟩

/-- `x^s` with `x = b^(2N+1)`, as a real power of `b`. -/
lemma xx_rpow (b N : ℕ) (hb : 0 < b) (s : ℝ) :
    KappaOmega2.xx b N ^ s = (b : ℝ) ^ ((2 * (N : ℝ) + 1) * s) := by
  unfold KappaOmega2.xx
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

lemma two_mul_sq_le_pow (b : ℕ) (hb : 3 ≤ b) : 2 * b ^ 2 ≤ b ^ 3 := by
  calc 2 * b ^ 2 = b ^ 2 * 2 := mul_comm _ _
    _ ≤ b ^ 2 * b := Nat.mul_le_mul_left _ (by omega)
    _ = b ^ 3 := by ring

lemma ell_ge_three (N : ℕ) (hN : 6 ≤ N) : 3 ≤ ellK N := by
  unfold ellK mK
  omega

/-- The numerical core: the carry bound `ν(M) ≤ b^(-ρKM)` turns into the power `x^(-θ)` of `x = b^(2N+1)`,
with `θ = 37/100 ρ + 26/100 p`, up to the constant `100 b^(ρ(K+1))` and the factor `1 + log x`. -/
lemma V_bound (b H K N M : ℕ) (μ : (Fin K → ℤ) → ℝ) (p ρ : ℝ) (hb : 3 ≤ b) (hp0 : 0 ≤ p) (hρ : 0 ≤ ρ)
    (hlow : mK N < M * K + K)
    (hν : nuP b H K μ M ≤ (b : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ)))) :
    100 * (1 + Real.log (WK b N : ℝ)) * (WK b N : ℝ) ^ (-p) * nuP b H K μ M ≤
      100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) * (1 + Real.log (KappaOmega2.xx b N)) *
        KappaOmega2.xx b N ^ (-(37 / 100 * ρ + 26 / 100 * p)) := by
  have hB : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hB0 : (0 : ℝ) < b := by linarith
  have hm1 : 100 * mK N ≤ 37 * (2 * N + 1) := by unfold mK; omega
  have hm2 : 37 * (2 * N + 1) < 100 * mK N + 100 := by unfold mK; omega
  have hℓ1 : 26 * (2 * N + 1) ≤ 100 * ellK N := by unfold ellK mK; omega
  have hℓ2 : ellK N ≤ 2 * N + 1 := by unfold ellK; omega
  have r1 : 100 * (mK N : ℝ) ≤ 37 * (2 * (N : ℝ) + 1) := by exact_mod_cast hm1
  have r2 : 37 * (2 * (N : ℝ) + 1) < 100 * (mK N : ℝ) + 100 := by exact_mod_cast hm2
  have r3 : 26 * (2 * (N : ℝ) + 1) ≤ 100 * (ellK N : ℝ) := by exact_mod_cast hℓ1
  have r4 : (ellK N : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hℓ2
  have r5 : (mK N : ℝ) < (M : ℝ) * K + K := by exact_mod_cast hlow
  -- exponent bound
  have hexp : (ellK N : ℝ) * (-p) + (-ρ * ((K : ℝ) * (M : ℝ))) ≤
      -(37 / 100 * ρ + 26 / 100 * p) * (2 * (N : ℝ) + 1) + ρ * ((K : ℝ) + 1) := by
    have h_a : 0 ≤ p * (100 * (ellK N : ℝ) - 26 * (2 * (N : ℝ) + 1)) := mul_nonneg hp0 (by linarith)
    have h_b : 0 ≤ ρ * ((M : ℝ) * K + K - mK N) := mul_nonneg hρ (by linarith)
    have h_c : 0 ≤ ρ * (100 * (mK N : ℝ) - 37 * (2 * (N : ℝ) + 1) + 100) := mul_nonneg hρ (by linarith)
    nlinarith [h_a, h_b, h_c]
  -- rpow bookkeeping
  have hW : (WK b N : ℝ) = (b : ℝ) ^ ellK N := by rw [WK, Nat.cast_pow]
  have hWp : (WK b N : ℝ) ^ (-p) = (b : ℝ) ^ ((ellK N : ℝ) * (-p)) := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hB.le
  have hlogW : Real.log (WK b N : ℝ) = (ellK N : ℝ) * Real.log b := by
    rw [hW, Real.log_pow]
  have hlogx : Real.log (KappaOmega2.xx b N) = (2 * (N : ℝ) + 1) * Real.log b := by
    unfold KappaOmega2.xx
    rw [Real.log_pow]
    push_cast
    ring
  have hlogW0 : 0 ≤ Real.log (WK b N : ℝ) := by
    rw [hlogW]; exact mul_nonneg (by positivity) hlogb
  have hlogx0 : 0 ≤ Real.log (KappaOmega2.xx b N) := by
    rw [hlogx]; exact mul_nonneg (by positivity) hlogb
  have hlogle : Real.log (WK b N : ℝ) ≤ Real.log (KappaOmega2.xx b N) := by
    rw [hlogW, hlogx]
    exact mul_le_mul_of_nonneg_right r4 hlogb
  have hchain : (b : ℝ) ^ ((ellK N : ℝ) * (-p)) * (b : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ))) ≤
      (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) * KappaOmega2.xx b N ^ (-(37 / 100 * ρ + 26 / 100 * p)) := by
    rw [← Real.rpow_add hB0, xx_rpow b N (by omega), ← Real.rpow_add hB0]
    apply Real.rpow_le_rpow_of_exponent_le hB.le
    linarith [hexp]
  have hB1 : 0 ≤ (b : ℝ) ^ ((ellK N : ℝ) * (-p)) * (b : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ))) := by
    positivity
  have hc1 : 0 ≤ 1 + Real.log (WK b N : ℝ) := by linarith
  have hc2 : 0 ≤ 1 + Real.log (KappaOmega2.xx b N) := by linarith
  calc 100 * (1 + Real.log (WK b N : ℝ)) * (WK b N : ℝ) ^ (-p) * nuP b H K μ M
      = (100 * (1 + Real.log (WK b N : ℝ)) * (b : ℝ) ^ ((ellK N : ℝ) * (-p))) * nuP b H K μ M := by
        rw [hWp]
    _ ≤ (100 * (1 + Real.log (WK b N : ℝ)) * (b : ℝ) ^ ((ellK N : ℝ) * (-p))) *
          (b : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hν (mul_nonneg (mul_nonneg (by norm_num) hc1) (by positivity))
    _ = (100 * (1 + Real.log (WK b N : ℝ))) * ((b : ℝ) ^ ((ellK N : ℝ) * (-p)) *
          (b : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ)))) := by ring
    _ ≤ (100 * (1 + Real.log (KappaOmega2.xx b N))) * ((b : ℝ) ^ (ρ * ((K : ℝ) + 1)) *
          KappaOmega2.xx b N ^ (-(37 / 100 * ρ + 26 / 100 * p))) := by
        exact mul_le_mul (by linarith) hchain hB1 (by linarith)
    _ = 100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) * (1 + Real.log (KappaOmega2.xx b N)) *
          KappaOmega2.xx b N ^ (-(37 / 100 * ρ + 26 / 100 * p)) := by ring

end KappaP.K11

open KappaP KappaP.K11 Finset in
theorem KappaP.itemK11 : KappaP.ItemK11 := by
  unfold KappaP.ItemK11
  intro hMaj b H K g p ρ hb hg hpar hB
  unfold GoodPar at hpar
  unfold BlockP at hB
  obtain ⟨hH, hK1, hp12, hp1, hρp⟩ := hpar
  obtain ⟨μ, hμ, hmaj, hν⟩ := hB
  have hp0 : (0 : ℝ) < p := by linarith
  have hρ : 0 ≤ ρ := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (37 / 100 * ρ + 26 / 100 * p - 85 / 167) / 2 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hC : (0 : ℝ) < 2 * (100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1))) := by positivity
  obtain ⟨N₁, hN₁⟩ := KappaOmega2.logx_pow_le_rpow b (by omega) hδpos 1 hC
  obtain ⟨N₂, hN₂⟩ := KappaOmega2.logx_large b (by omega) 1
  unfold FamMaj
  refine ⟨p, 100 * ((H : ℝ) + 1), δ, hp0, hp1, ?_, hδpos, N₁ + N₂ + 6, fun N hN => ?_⟩
  · have : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    linarith
  have hN1 : N₁ ≤ N := by omega
  have hN2 : N₂ ≤ N := by omega
  have hN6 : 6 ≤ N := by omega
  have hcos := hN₁ N hN1
  have hlog1 := hN₂ N hN2
  rw [pow_one] at hcos
  have hx : 0 < KappaOmega2.xx b N := KappaOmega2.xx_pos b N (by omega)
  have hMK : mK N / K * K ≤ mK N := Nat.div_mul_le_self _ _
  have hlow : mK N < mK N / K * K + K := Nat.lt_div_mul_add (by omega)
  have hW2 : 2 * b ^ 2 ≤ WK b N := by
    unfold WK
    exact (two_mul_sq_le_pow b hb).trans (Nat.pow_le_pow_right (by omega) (ell_ge_three N hN6))
  have hc := hMaj b H K (mK N / K) N g p μ hb hg hH hp12 hp1 hμ hmaj hMK hW2
  have hV := V_bound b H K N (mK N / K) μ p ρ hb hp0.le hρ hlow (hν (mK N / K))
  have hC0 : 0 ≤ 100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) := by positivity
  have hCL : 100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) * (1 + Real.log (KappaOmega2.xx b N)) ≤
      KappaOmega2.xx b N ^ δ := by
    have h1 : 100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) * (1 + Real.log (KappaOmega2.xx b N)) ≤
        2 * (100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1))) * Real.log (KappaOmega2.xx b N) := by
      nlinarith [mul_nonneg hC0 (sub_nonneg.2 hlog1)]
    linarith
  have hsplit : KappaOmega2.xx b N ^ (-(37 / 100 * ρ + 26 / 100 * p)) =
      KappaOmega2.xx b N ^ (-δ) * KappaOmega2.xx b N ^ (-(85 / 167 + δ)) := by
    rw [← Real.rpow_add hx]
    congr 1
    linarith
  have hxδ : KappaOmega2.xx b N ^ δ * KappaOmega2.xx b N ^ (-δ) = 1 := by
    rw [← Real.rpow_add hx]; simp
  have h2 : 100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) * (1 + Real.log (KappaOmega2.xx b N)) *
      KappaOmega2.xx b N ^ (-δ) ≤ 1 := by
    calc _ ≤ KappaOmega2.xx b N ^ δ * KappaOmega2.xx b N ^ (-δ) :=
          mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hx.le _)
      _ = 1 := hxδ
  have hfin : 100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) * (1 + Real.log (KappaOmega2.xx b N)) *
      KappaOmega2.xx b N ^ (-(37 / 100 * ρ + 26 / 100 * p)) ≤
      KappaOmega2.xx b N ^ (-(85 / 167 + δ)) := by
    calc 100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) * (1 + Real.log (KappaOmega2.xx b N)) *
          KappaOmega2.xx b N ^ (-(37 / 100 * ρ + 26 / 100 * p))
        = (100 * (b : ℝ) ^ (ρ * ((K : ℝ) + 1)) * (1 + Real.log (KappaOmega2.xx b N)) *
            KappaOmega2.xx b N ^ (-δ)) * KappaOmega2.xx b N ^ (-(85 / 167 + δ)) := by
          rw [hsplit]; ring
      _ ≤ 1 * KappaOmega2.xx b N ^ (-(85 / 167 + δ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx.le _)
      _ = KappaOmega2.xx b N ^ (-(85 / 167 + δ)) := one_mul _
  exact cosMaj_mono hc (hV.trans hfin)
