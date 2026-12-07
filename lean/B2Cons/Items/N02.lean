import B2Cons.Statements

open Finset

namespace B2Cons.N02

lemma pow2_rpow (n : ℕ) (e : ℝ) : ((2 : ℝ) ^ n) ^ e = (2 : ℝ) ^ ((n : ℝ) * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

lemma pow2_sq (m : ℕ) : ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ ((m : ℝ) * 2) := by
  rw [← pow_mul, ← Real.rpow_natCast]
  norm_num

end B2Cons.N02

theorem B2Cons.itemN02 : B2Cons.ItemN02 := by
  intro N hN
  obtain ⟨f, hf⟩ : ∃ f, f = (2 * N + 1) / 50 := ⟨_, rfl⟩
  have hA : 50 * f ≤ 2 * N + 1 := by omega
  have hB : 2 * N + 1 < 50 * f + 50 := by omega
  have hf80 : 80 ≤ f := by omega
  have hfN : f ≤ N := by omega
  have hcn : coreN N = N - f := by unfold coreN; omega
  have hfm : freeM N = f - 2 := by unfold freeM; omega
  have hcR : ((coreN N : ℕ) : ℝ) = (N : ℝ) - f := by
    rw [hcn, Nat.cast_sub hfN]
  have hmR : ((freeM N : ℕ) : ℝ) = (f : ℝ) - 2 := by
    rw [hfm, Nat.cast_sub (by omega : 2 ≤ f)]
    norm_num
  have hAR : (50 : ℝ) * f ≤ 2 * N + 1 := by exact_mod_cast hA
  have hBR : (2 : ℝ) * N + 1 < 50 * f + 50 := by exact_mod_cast hB
  have hNR : (2000 : ℝ) ≤ N := by exact_mod_cast hN
  have e_x : B2Level.xN N ^ (17 / 50 : ℝ) = (2 : ℝ) ^ ((2 * (N : ℝ) + 1) * (17 / 50)) := by
    unfold B2Level.xN
    rw [B2Cons.N02.pow2_rpow]
    norm_num
  have P1 : B2Level.xN N ^ (17 / 50 : ℝ)
      ≤ ((2 : ℝ) ^ freeM N) ^ 2 * ((2 : ℝ) ^ (2 * coreN N + 1)) ^ (157 / 500 : ℝ) := by
    rw [e_x, B2Cons.N02.pow2_sq, B2Cons.N02.pow2_rpow, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    rw [hcR, hmR]
    linarith
  have P2 : B2Level.xN N ^ (17 / 50 : ℝ) ≤ ((2 : ℝ) ^ coreN N) ^ (4 / 5 : ℝ) := by
    rw [e_x, B2Cons.N02.pow2_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hcR]
    linarith
  have P3 : ((2 : ℝ) ^ coreN N) ^ (47 / 100 : ℝ) * 2 ≤ ((2 : ℝ) ^ (2 * coreN N + 1)) ^ (6 / 25 : ℝ) := by
    rw [B2Cons.N02.pow2_rpow, B2Cons.N02.pow2_rpow]
    have h2 : (2 : ℝ) ^ (((coreN N : ℕ) : ℝ) * (47 / 100)) * 2
        = (2 : ℝ) ^ (((coreN N : ℕ) : ℝ) * (47 / 100) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    rw [hcR]
    linarith
  exact ⟨P1, P2, P3⟩
