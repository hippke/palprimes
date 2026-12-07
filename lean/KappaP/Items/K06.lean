import KappaP.Statements
import KappaOmega2.Items.LK10_Aux

/-!
# K06: the choice of `j` for every size of moduli

With `L = 2N+1`, `m = mK N`, `ℓ = ellK N`, `W = b^ℓ`, `u = x^(1/200)`, `x = b^L`: the choice `j < m` of
`KappaOmega2.LK10_large_choice` gives the window of `WinK` with `(D² + X) E` bounded by three terms, each at most
`C D u⁻¹` with `C = b⁴ + 2b³ + 3b`, `σ = 1/200`. The exponents: `D u ≤ b^(63L/100) ≤ b^m b^ℓ`, `u ≤ b · b^⌊ℓ/2⌋`.
-/

namespace KappaP.K06
open Finset

lemma K06_xx_rpow (b N : ℕ) (r : ℝ) :
    KappaOmega2.xx b N ^ r = (b : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * r) := by
  unfold KappaOmega2.xx
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]

lemma K06_mono (D W B c b : ℝ) (hb : 1 ≤ b) (hW : 0 < W) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    (D ^ 2 + W * B) * (c / W) ≤ (D ^ 2 + b * W * B) * (c / W) := by
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hc hW.le)
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hb) hW.le) hB]

lemma K06_terms (b m ℓ k L D : ℕ) (hb : 3 ≤ b) (hL : 63 * L ≤ 100 * (m + ℓ))
    (hk : 13 * L ≤ 100 * (k + 1)) (hD : 1 ≤ D)
    (hu : (b : ℝ) ^ ((L : ℝ) * (1 / 200)) ≤ D) (hx : (D : ℝ) ≤ (b : ℝ) ^ ((L : ℝ) * (85 / 167))) :
    ((b : ℝ) ^ 4 + b) + 2 * (b : ℝ) * (D : ℝ) ^ 2 / ((b : ℝ) ^ m * (b : ℝ) ^ ℓ)
        + 2 * (b : ℝ) ^ 2 * D / (b : ℝ) ^ k
      ≤ ((b : ℝ) ^ 4 + 2 * (b : ℝ) ^ 3 + 3 * b) * D * ((b : ℝ) ^ ((L : ℝ) * (1 / 200)))⁻¹ := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (b : ℝ) ^ ((L : ℝ) * (1 / 200)) := ⟨_, rfl⟩
  rw [← hu_def] at hu ⊢
  have hu0 : 0 < u := by rw [hu_def]; exact Real.rpow_pos_of_pos hb0 _
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hV1 : 1 ≤ (D : ℝ) * u⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hu0]; linarith
  have T1 : (b : ℝ) ^ 4 + b ≤ ((b : ℝ) ^ 4 + b) * ((D : ℝ) * u⁻¹) :=
    le_mul_of_one_le_right (by positivity) hV1
  have hPpos : 0 < (b : ℝ) ^ m * (b : ℝ) ^ ℓ := by positivity
  have hDu : (D : ℝ) * u ≤ (b : ℝ) ^ m * (b : ℝ) ^ ℓ := by
    have h1 : (D : ℝ) * u ≤ (b : ℝ) ^ ((L : ℝ) * (85 / 167)) * u :=
      mul_le_mul_of_nonneg_right hx hu0.le
    have h2 : (b : ℝ) ^ ((L : ℝ) * (85 / 167)) * u
        = (b : ℝ) ^ ((L : ℝ) * (85 / 167) + (L : ℝ) * (1 / 200)) := by
      rw [hu_def, Real.rpow_add hb0]
    have h3 : (b : ℝ) ^ ((L : ℝ) * (85 / 167) + (L : ℝ) * (1 / 200)) ≤ (b : ℝ) ^ ((m + ℓ : ℕ) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hb1
      have : (63 : ℝ) * L ≤ 100 * ((m : ℝ) + ℓ) := by exact_mod_cast hL
      push_cast
      linarith
    have h4 : (b : ℝ) ^ ((m + ℓ : ℕ) : ℝ) = (b : ℝ) ^ m * (b : ℝ) ^ ℓ := by
      rw [Real.rpow_natCast, pow_add]
    linarith
  have T2 : 2 * (b : ℝ) * (D : ℝ) ^ 2 / ((b : ℝ) ^ m * (b : ℝ) ^ ℓ) ≤ 2 * (b : ℝ) * ((D : ℝ) * u⁻¹) := by
    have key : (D : ℝ) / ((b : ℝ) ^ m * (b : ℝ) ^ ℓ) ≤ u⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hPpos hu0]; linarith
    have e : 2 * (b : ℝ) * (D : ℝ) ^ 2 / ((b : ℝ) ^ m * (b : ℝ) ^ ℓ)
        = (2 * (b : ℝ) * D) * ((D : ℝ) / ((b : ℝ) ^ m * (b : ℝ) ^ ℓ)) := by ring
    rw [e]
    calc (2 * (b : ℝ) * D) * ((D : ℝ) / ((b : ℝ) ^ m * (b : ℝ) ^ ℓ))
        ≤ (2 * (b : ℝ) * D) * u⁻¹ := mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2 * (b : ℝ) * ((D : ℝ) * u⁻¹) := by ring
  have hku : u ≤ (b : ℝ) * (b : ℝ) ^ k := by
    have h1 : u ≤ (b : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
      rw [hu_def]
      apply Real.rpow_le_rpow_of_exponent_le hb1
      have : (13 : ℝ) * L ≤ 100 * ((k : ℝ) + 1) := by exact_mod_cast hk
      push_cast
      linarith
    have h2 : (b : ℝ) ^ ((k + 1 : ℕ) : ℝ) = (b : ℝ) * (b : ℝ) ^ k := by
      rw [Real.rpow_natCast]; ring
    linarith
  have T3 : 2 * (b : ℝ) ^ 2 * D / (b : ℝ) ^ k ≤ 2 * (b : ℝ) ^ 3 * ((D : ℝ) * u⁻¹) := by
    have hQ : 0 < (b : ℝ) ^ k := by positivity
    rw [div_le_iff₀ hQ]
    have hinv : 1 ≤ (b : ℝ) * (b : ℝ) ^ k * u⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hu0]; linarith
    have h5 : 2 * (b : ℝ) ^ 2 * D ≤ 2 * (b : ℝ) ^ 2 * D * ((b : ℝ) * (b : ℝ) ^ k * u⁻¹) :=
      le_mul_of_one_le_right (by positivity) hinv
    calc 2 * (b : ℝ) ^ 2 * D ≤ 2 * (b : ℝ) ^ 2 * D * ((b : ℝ) * (b : ℝ) ^ k * u⁻¹) := h5
      _ = 2 * (b : ℝ) ^ 3 * ((D : ℝ) * u⁻¹) * (b : ℝ) ^ k := by ring
  have e : ((b : ℝ) ^ 4 + 2 * (b : ℝ) ^ 3 + 3 * b) * D * u⁻¹
      = ((b : ℝ) ^ 4 + b) * ((D : ℝ) * u⁻¹) + 2 * (b : ℝ) * ((D : ℝ) * u⁻¹)
        + 2 * (b : ℝ) ^ 3 * ((D : ℝ) * u⁻¹) := by ring
  rw [e]
  linarith [T1, T2, T3]

end KappaP.K06

open KappaP KappaP.K06 Finset in
theorem KappaP.itemK06 : KappaP.ItemK06 := by
  intro hW b g hb hg hm4
  refine ⟨1 / 200, (b : ℝ) ^ 4 + 2 * (b : ℝ) ^ 3 + 3 * b, by norm_num, by positivity, 2, ?_⟩
  intro N hN D hD1 hD2
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hx0 : 0 ≤ KappaOmega2.xx b N := by unfold KappaOmega2.xx; positivity
  rw [K06_xx_rpow] at hD1 hD2
  rw [Real.rpow_neg hx0, K06_xx_rpow]
  have hm1 : 1 ≤ mK N := by unfold mK; omega
  have hDn : 1 ≤ D := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * (1 / 200)) :=
      Real.one_le_rpow hb1 (by positivity)
    have : (1 : ℝ) ≤ D := le_trans h1 hD1
    exact_mod_cast this
  obtain ⟨j, hjm, hjb⟩ := KappaOmega2.LK10_large_choice b (mK N) (ellK N) D (by omega) hm1 hDn
  have hWR : (WK b N : ℝ) = (b : ℝ) ^ ellK N := by simp [WK]
  have hmK : mK N = 37 * (2 * N + 1) / 100 := rfl
  have hell : ellK N = 2 * N + 1 - 2 * mK N := rfl
  have hL : 63 * (2 * N + 1) ≤ 100 * (mK N + ellK N) := by omega
  have hk : 13 * (2 * N + 1) ≤ 100 * (ellK N / 2 + 1) := by omega
  have hterms := K06_terms b (mK N) (ellK N) (ellK N / 2) (2 * N + 1) D hb hL hk hDn hD1 hD2
  refine ⟨WK b N * b ^ (2 * j), (1 / (b : ℝ)) ^ j / (WK b N : ℝ), hW b N j g (by omega) hg hm4 hjm, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, hWR, one_div (b : ℝ)]
  calc ((D : ℝ) ^ 2 + (b : ℝ) ^ ellK N * (b : ℝ) ^ (2 * j)) * (((b : ℝ)⁻¹) ^ j / (b : ℝ) ^ ellK N)
      ≤ ((D : ℝ) ^ 2 + (b : ℝ) * (b : ℝ) ^ ellK N * (b : ℝ) ^ (2 * j)) * (((b : ℝ)⁻¹) ^ j / (b : ℝ) ^ ellK N) :=
        K06_mono _ _ _ _ _ hb1 (pow_pos hb0 _) (by positivity) (by positivity)
    _ = ((D : ℝ) ^ 2 + (b : ℝ) * (b : ℝ) ^ ellK N * (b : ℝ) ^ (2 * j)) * ((b : ℝ)⁻¹) ^ j / (b : ℝ) ^ ellK N := by
        ring
    _ ≤ _ := hjb
    _ ≤ _ := hterms
