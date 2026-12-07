import B4Block.Statements

namespace B4Block.W01
open B4Block Finset

lemma gW_vals' : gW 0 = 1 / 5 ∧ gW 1 = 3 / 10 ∧ gW 2 = 3 / 10 ∧ gW 3 = 1 / 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma conv2_vals :
    conv 2 0 = 4 / 100 ∧ conv 2 1 = 12 / 100 ∧ conv 2 2 = 21 / 100 ∧ conv 2 3 = 26 / 100 ∧
    conv 2 4 = 21 / 100 ∧ conv 2 5 = 12 / 100 ∧ conv 2 6 = 4 / 100 := by
  obtain ⟨h0, h1, h2, h3⟩ := gW_vals'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [conv, Fin.sum_univ_four, h0, h1, h2, h3]

lemma conv2_sq_sum : ∑ s ∈ Finset.range (3 * 2 + 1), conv 2 s ^ 2 = 1878 / 10000 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := conv2_vals
  norm_num [Finset.sum_range_succ, c0, c1, c2, c3, c4, c5, c6]

end B4Block.W01

open B4Block in
theorem B4Block.itemW01 : B4Block.ItemW01 := by
  unfold B4Block.ItemW01 B4Block.psiw
  rw [B4Block.W01.conv2_sq_sum]
  have hlog : Real.logb 4 (1878 / 10000) ≤ -(6 / 5) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    have hr : ((4 : ℝ) ^ (-(6 / 5) : ℝ)) ^ 5 = 1 / 4096 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show (-(6 / 5) : ℝ) * ((5 : ℕ) : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    have hle : (1878 / 10000 : ℝ) ^ 5 ≤ ((4 : ℝ) ^ (-(6 / 5) : ℝ)) ^ 5 := by
      rw [hr]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp hle
  linarith
