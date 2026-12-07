import B3Block.Statements

namespace B3Block.N09
open B3Block Finset

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := Real.one_sub_le_exp_neg x
  rw [Real.exp_neg] at h1
  exact le_inv_of_le_inv₀ (sub_pos.mpr hx) h1

end B3Block.N09

theorem B3Block.itemN09 : B3Block.ItemN09 := by
  intro s h0 h2
  have hexp : Real.exp (s / 40) ≤ (1 - s / 40)⁻¹ := B3Block.N09.exp_le_inv_one_sub (by linarith)
  have hden : 0 < 1 - s / 40 := by linarith
  by_cases hs : s ≤ 5 / 3
  · have habs : |1 - (3 / 5 : ℝ) * s| = 1 - (3 / 5 : ℝ) * s := abs_of_nonneg (by linarith)
    rw [habs]
    have hmul : (1 - (3 / 5 : ℝ) * s) * Real.exp (s / 40) ≤ (1 - (3 / 5 : ℝ) * s) * (1 - s / 40)⁻¹ :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    refine hmul.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hden]
    have hpoly : (1 - (27 / 100 : ℝ) * s) ^ 2 * (1 - s / 40) - (1 - (3 / 5 : ℝ) * s) =
        s * (7 / 200 + s * (54 / 625 - 729 / 400000 * s)) := by ring
    have hrhs : 0 ≤ s * (7 / 200 + s * (54 / 625 - 729 / 400000 * s)) := by
      refine mul_nonneg h0 ?_
      have : 0 ≤ s * (54 / 625 - 729 / 400000 * s) := mul_nonneg h0 (by linarith)
      linarith
    linarith
  · have habs : |1 - (3 / 5 : ℝ) * s| = (3 / 5 : ℝ) * s - 1 := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs]
    have h1 : (3 / 5 : ℝ) * s - 1 ≤ 1 / 5 := by linarith
    have h2' : Real.exp (s / 40) ≤ 20 / 19 := by
      have hexp20 : Real.exp (s / 40) ≤ Real.exp (1 / 20) := Real.exp_le_exp.mpr (by linarith)
      have hexp_ub : Real.exp (1 / 20 : ℝ) ≤ (1 - (1 / 20 : ℝ))⁻¹ := B3Block.N09.exp_le_inv_one_sub (by norm_num)
      linarith [show (1 - (1 / 20 : ℝ))⁻¹ = 20 / 19 by norm_num]
    have hmul : ((3 / 5 : ℝ) * s - 1) * Real.exp (s / 40) ≤ (1 / 5) * (20 / 19) :=
      mul_le_mul h1 h2' (Real.exp_pos _).le (by norm_num)
    have hsq : (23 / 50 : ℝ) ^ 2 ≤ (1 - (27 / 100 : ℝ) * s) ^ 2 := by
      gcongr
      linarith
    linarith
