import B2Level.Statements

set_option linter.style.longLine false

open Finset

namespace B2Level.K02

lemma exp_bound (N n k : ℕ) (hN : N ≤ n + k) :
    (2 * (N : ℝ) + 1) * Real.log 2 * (157 / 500) + -(43534 / 100000) * (n : ℝ) ≤ (k : ℝ) + 1 := by
  have hN' : (N : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hN
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hNL : (N : ℝ) * Real.log 2 ≤ (N : ℝ) * 0.6931471808 := mul_le_mul_of_nonneg_left hl2.le hN0
  have hNk : (N : ℝ) * 0.6931471808 ≤ ((n : ℝ) + (k : ℝ)) * 0.6931471808 := by
    nlinarith
  linarith

end B2Level.K02

theorem B2Level.itemK02 : B2Level.ItemK02 := by
  intro N n k R0 hR hR0 hN
  have hx : (0 : ℝ) < (2 : ℝ) ^ (2 * N + 1) := by positivity
  rw [Real.rpow_def_of_pos hx, Real.log_pow] at hR0
  push_cast at hR0
  have hfin := mul_le_mul_of_nonneg_right hR0 (Real.exp_nonneg (-(43534 / 100000) * (n : ℝ)))
  rw [← Real.exp_add] at hfin
  refine le_trans hfin (Real.exp_le_exp.2 ?_)
  have := B2Level.K02.exp_bound N n k hN
  linarith
