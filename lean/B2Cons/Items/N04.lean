import B2Cons.Statements

open Finset

namespace B2Cons.N04

lemma pow2_rpow (n : ℕ) (e : ℝ) : ((2 : ℝ) ^ n) ^ e = (2 : ℝ) ^ ((n : ℝ) * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

lemma rpow_pow2 (e : ℝ) (n : ℕ) : ((2 : ℝ) ^ e) ^ n = (2 : ℝ) ^ (e * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

lemma two_pow_rpow_eq (n : ℕ) (κ : ℝ) : ((2 : ℝ) ^ n) ^ (-κ) = ((2 : ℝ) ^ (-κ)) ^ n := by
  rw [pow2_rpow, rpow_pow2]
  congr 1
  ring

end B2Cons.N04

theorem B2Cons.itemN04 : B2Cons.ItemN04 := by
  intro κ hκ
  have hρ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-κ) := by positivity
  have hρ1 : (2 : ℝ) ^ (-κ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨n₁, hn₁⟩ := Palprimes.eventually_poly_geom 32 3 _ hρ0 hρ1 1 one_pos
  refine ⟨max 2000 (2 * n₁), fun N hN => ?_⟩
  have hN2000 : 2000 ≤ N := le_trans (le_max_left _ _) hN
  have hNn₁ : 2 * n₁ ≤ N := le_trans (le_max_right _ _) hN
  have hcore : n₁ ≤ coreN N := by unfold coreN; omega
  have hNc : N ≤ 2 * coreN N := by unfold coreN; omega
  have hC := hn₁ (coreN N) hcore
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hxlog : Real.log (B2Level.xN N) = ((2 * N + 1 : ℕ) : ℝ) * Real.log 2 := by
    unfold B2Level.xN
    rw [Real.log_pow]
  set L := Real.log (B2Level.xN N) with hL
  have hL0 : 0 < L := by
    rw [hxlog]
    exact mul_pos (by positivity) hlog2
  have hLle : L ≤ 4 * ((coreN N : ℝ) + 1) := by
    rw [hxlog]
    have hN2 : (N : ℝ) ≤ 2 * (coreN N : ℝ) := by exact_mod_cast hNc
    have hc : ((2 * N + 1 : ℕ) : ℝ) ≤ 4 * ((coreN N : ℝ) + 1) := by
      push_cast
      linarith
    calc ((2 * N + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((2 * N + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2le (by positivity)
      _ ≤ 4 * ((coreN N : ℝ) + 1) := by linarith
  have hL2 : L ^ 2 ≤ (4 * ((coreN N : ℝ) + 1)) ^ 2 := by
    nlinarith [hL0, hLle]
  rw [B2Cons.N04.two_pow_rpow_eq, le_div_iff₀ (pow_pos hL0 2)]
  calc 2 * ((coreN N : ℝ) + 1) * ((2 : ℝ) ^ (-κ)) ^ coreN N * L ^ 2
      ≤ 2 * ((coreN N : ℝ) + 1) * ((2 : ℝ) ^ (-κ)) ^ coreN N * (4 * ((coreN N : ℝ) + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = 32 * ((coreN N : ℝ) + 1) ^ 3 * ((2 : ℝ) ^ (-κ)) ^ coreN N := by ring
    _ ≤ 1 := hC
