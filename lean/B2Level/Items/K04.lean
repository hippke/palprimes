import B2Level.Statements

namespace B2Level.K04
open B2Level Finset

lemma pow_bound (N j : ℕ) (h : (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ (2 * N + 1)) ^ (157 / 500 : ℝ)) :
    (j : ℝ) ≤ (2 * (N : ℝ) + 1) * (157 / 500) := by
  have hX : ((2 : ℝ) ^ (2 * N + 1)) ^ (157 / 500 : ℝ) =
      (2 : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * (157 / 500 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hJ : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  rw [hX, hJ] at h
  have h2 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h
  push_cast at h2
  linarith

end B2Level.K04

theorem B2Level.itemK04 : B2Level.ItemK04 := by
  intro N j k h hk
  have h1 := B2Level.K04.pow_bound N j h
  by_contra hc
  have hc2 : N + 1 ≤ j + k := by omega
  have hc' : (N : ℝ) + 1 ≤ (j : ℝ) + (k : ℝ) := by exact_mod_cast hc2
  have hk' : (3 : ℝ) * (k : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hk
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith
