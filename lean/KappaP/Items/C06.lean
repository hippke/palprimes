import KappaP.Statements

/-!
# C06: numerics of the κ block for bases `b ≥ 5`, rate `27/40`

`τ₀ ≤ b^{−27/40}` through `τ₀⁴⁰ b²⁷ ≤ 1` (for `b ≤ 8` by explicit evaluation, for `b ≥ 9` from `τ₀ b ≤ 2.01`),
and `GoodPar` with `H = recHK b`, `K = 1`, `p = 1 − b^{−6}`, `ρ = 27/40`.
-/

namespace KappaP.C06

open KappaOmega2 (recTauK recPK recHK recPolyK fejTau)

lemma C06_recPK_bounds (b : ℕ) (hb : 5 ≤ b) :
    recPK b = 1 - 1 / (b : ℝ) ^ 6 ∧ 0 < 1 / (b : ℝ) ^ 6 ∧ 1 / (b : ℝ) ^ 6 ≤ 1 / 15625 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine ⟨rfl, one_div_pos.mpr (pow_pos hb0 6), ?_⟩
  have hb' : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h6 : (15625 : ℝ) ≤ (b : ℝ) ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) hb' 6
    norm_num at this; linarith
  exact one_div_le_one_div_of_le (by norm_num) h6

lemma C06_fejTau_zero (m : ℕ) : fejTau m 0 = 1 / (m : ℝ) := by
  simp [fejTau]

lemma C06_P0 (b : ℕ) (hb : 5 ≤ b) : 0 < recPolyK b 0 ∧ recPolyK b 0 * b ≤ 2 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  unfold recPolyK
  split_ifs with hodd
  · simp only [C06_fejTau_zero]
    have hm : (2 : ℝ) * (((b + 1) / 2 : ℕ) : ℝ) = b + 1 := by
      have : 2 * ((b + 1) / 2) = b + 1 := by omega
      exact_mod_cast this
    have hm0 : (0 : ℝ) < (((b + 1) / 2 : ℕ) : ℝ) := by linarith
    refine ⟨one_div_pos.mpr hm0, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
    linarith
  · simp only [C06_fejTau_zero]
    have hm : (2 : ℝ) * ((b / 2 : ℕ) : ℝ) = b := by
      have : 2 * (b / 2) = b := by omega
      exact_mod_cast this
    have hm0 : (0 : ℝ) < ((b / 2 : ℕ) : ℝ) := by linarith
    push_cast
    have hne : ((b / 2 : ℕ) : ℝ) ≠ 0 := hm0.ne'
    have hp1 : 0 < 1 / ((b / 2 : ℕ) : ℝ) := one_div_pos.mpr hm0
    have hp2 : 0 < 1 / (((b / 2 : ℕ) : ℝ) + 1) := one_div_pos.mpr (by linarith)
    have h1 : 1 / ((b / 2 : ℕ) : ℝ) * b = 2 := by
      rw [← hm]; field_simp
    have h2 : 1 / (((b / 2 : ℕ) : ℝ) + 1) * b ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
    refine ⟨by linarith, ?_⟩
    have key : (1 / ((b / 2 : ℕ) : ℝ) + 1 / (((b / 2 : ℕ) : ℝ) + 1)) / 2 * b =
        (1 / ((b / 2 : ℕ) : ℝ) * b + 1 / (((b / 2 : ℕ) : ℝ) + 1) * b) / 2 := by ring
    rw [key]
    linarith

lemma C06_tau0 (b : ℕ) : recTauK b 0 = 1 / (b : ℝ) ^ 6 + recPK b * recPolyK b 0 := by
  simp [recTauK, recPK]

/-- From `τ⁴⁰ b²⁷ ≤ 1` to `τ ≤ b^{−27/40}`. -/
lemma C06_rpow (b : ℕ) (hb : 1 ≤ b) (τ : ℝ) (hτ : 0 < τ) (h : τ ^ 40 * (b : ℝ) ^ 27 ≤ 1) :
    τ ≤ (b : ℝ) ^ (-(27 / 40 : ℝ)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h1 : τ = (τ ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
  have h2 : (b : ℝ) ^ (-(27 / 40 : ℝ)) = ((b : ℝ) ^ (-(27 : ℝ))) ^ ((1 : ℝ) / 40) := by
    rw [← Real.rpow_mul hb0.le]; norm_num
  have h3 : τ ^ (40 : ℕ) ≤ (b : ℝ) ^ (-(27 : ℝ)) := by
    rw [Real.rpow_neg hb0.le, show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h' : τ ^ 40 ≤ 1 / (b : ℝ) ^ 27 := by
      rw [le_div_iff₀ (pow_pos hb0 27)]; exact h
    rwa [one_div] at h'
  rw [h1, h2]
  exact Real.rpow_le_rpow (by positivity) h3 (by norm_num)

lemma C06_tau_pos (b : ℕ) (hb : 5 ≤ b) : 0 < recTauK b 0 := by
  obtain ⟨hp, hε0, hε1⟩ := C06_recPK_bounds b hb
  obtain ⟨hP0, _⟩ := C06_P0 b hb
  rw [C06_tau0 b, hp]
  have h1 : 0 < 1 - 1 / (b : ℝ) ^ 6 := by linarith
  have h2 : 0 < (1 - 1 / (b : ℝ) ^ 6) * recPolyK b 0 := mul_pos h1 hP0
  linarith

lemma C06_tau_rate (b : ℕ) (hb : 5 ≤ b) : recTauK b 0 ^ 40 * (b : ℝ) ^ 27 ≤ 1 := by
  obtain ⟨hp, hε0, hε1⟩ := C06_recPK_bounds b hb
  obtain ⟨hP0, hPb⟩ := C06_P0 b hb
  have hbR : (5 : ℝ) ≤ b := by exact_mod_cast hb
  have hτ0 : 0 ≤ recTauK b 0 := (C06_tau_pos b hb).le
  have hτle : recTauK b 0 ≤ 1 / (b : ℝ) ^ 6 + recPolyK b 0 := by
    rw [C06_tau0 b, hp]
    have : (1 - 1 / (b : ℝ) ^ 6) * recPolyK b 0 ≤ recPolyK b 0 := by
      have := hP0.le; nlinarith
    linarith
  by_cases hsmall : b ≤ 8
  · have hB : (1 / (b : ℝ) ^ 6 + recPolyK b 0) ^ 40 * (b : ℝ) ^ 27 ≤ 1 := by
      interval_cases b <;> norm_num [recPolyK, fejTau]
    calc recTauK b 0 ^ 40 * (b : ℝ) ^ 27 ≤ (1 / (b : ℝ) ^ 6 + recPolyK b 0) ^ 40 * (b : ℝ) ^ 27 := by
          gcongr
      _ ≤ 1 := hB
  · have hb9 : (9 : ℝ) ≤ b := by exact_mod_cast (show 9 ≤ b by omega)
    have hb0 : (0 : ℝ) < b := by linarith
    have hbne : (b : ℝ) ≠ 0 := hb0.ne'
    have he : 1 / (b : ℝ) ^ 6 * b ≤ 1 / 100 := by
      have h5 : (100 : ℝ) ≤ (b : ℝ) ^ 5 := by
        have := pow_le_pow_left₀ (by norm_num) hb9 5
        norm_num at this; linarith
      rw [show 1 / (b : ℝ) ^ 6 * b = 1 / (b : ℝ) ^ 5 by field_simp]
      exact one_div_le_one_div_of_le (by norm_num) h5
    have hτb : recTauK b 0 * b ≤ 201 / 100 := by
      have := mul_le_mul_of_nonneg_right hτle hb0.le
      nlinarith
    have hτb0 : 0 ≤ recTauK b 0 * b := mul_nonneg hτ0 hb0.le
    have h40 : (recTauK b 0 * b) ^ 40 ≤ (b : ℝ) ^ 13 :=
      calc (recTauK b 0 * b) ^ 40 ≤ (201 / 100 : ℝ) ^ 40 := pow_le_pow_left₀ hτb0 hτb 40
        _ ≤ (9 : ℝ) ^ 13 := by norm_num
        _ ≤ (b : ℝ) ^ 13 := pow_le_pow_left₀ (by norm_num) hb9 13
    have hb13 : (0 : ℝ) < (b : ℝ) ^ 13 := pow_pos hb0 13
    have : recTauK b 0 ^ 40 * (b : ℝ) ^ 27 * (b : ℝ) ^ 13 ≤ 1 * (b : ℝ) ^ 13 := by
      calc recTauK b 0 ^ 40 * (b : ℝ) ^ 27 * (b : ℝ) ^ 13 = (recTauK b 0 * b) ^ 40 := by ring
        _ ≤ (b : ℝ) ^ 13 := h40
        _ = 1 * (b : ℝ) ^ 13 := by ring
    exact le_of_mul_le_mul_right this hb13

end KappaP.C06

open KappaP KappaP.C06 Finset in
open KappaOmega2 (recTauK recPK recHK) in
theorem KappaP.itemC06 : KappaP.ItemC06 := by
  unfold KappaP.ItemC06
  intro b hb
  obtain ⟨hp, hε0, hε1⟩ := C06_recPK_bounds b hb
  refine ⟨?_, ?_⟩
  · exact C06_rpow b (by omega) (recTauK b 0) (C06_tau_pos b hb) (C06_tau_rate b hb)
  · unfold GoodPar
    refine ⟨?_, le_refl 1, ?_, ?_, ?_⟩
    · have hHb : recHK b ≤ b := by
        unfold recHK; split_ifs <;> omega
      have hbb : b ≤ (b - 1) ^ 2 * (b + 1) := by
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
        rw [show c + 5 - 1 = c + 4 by omega]
        nlinarith [Nat.zero_le (c ^ 3), Nat.zero_le (c ^ 2)]
      exact le_trans hHb hbb
    · rw [hp]; linarith
    · rw [hp]; linarith
    · rw [hp]; linarith
