import B4Block.Statements

namespace B4Block.F02
open B4Block

lemma item_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 5 / 4) :
    fsq s ≤ Real.exp (-s) := by
  unfold fsq
  have h1 : 1 - s / 2 ≤ Real.exp (-s / 2) := by
    linarith [Real.add_one_le_exp (-s / 2)]
  have h2 : 1 - 4 / 5 * s ≤ Real.exp (-(4 / 5 * s)) := by
    linarith [Real.add_one_le_exp (-(4 / 5 * s))]
  have h2_nn : 0 ≤ 1 - 4 / 5 * s := by linarith
  have hsq : (1 - 4 / 5 * s) ^ 2 ≤ Real.exp (-(8 / 5 * s)) := by
    have hmul := mul_self_le_mul_self h2_nn h2
    rw [← sq, ← Real.exp_add] at hmul
    have heq : -(4 / 5 * s) + -(4 / 5 * s) = -(8 / 5 * s) := by ring
    rwa [heq] at hmul
  have hprod : (1 - s / 2) * (1 - 4 / 5 * s) ^ 2 ≤
      Real.exp (-s / 2) * Real.exp (-(8 / 5 * s)) :=
    mul_le_mul h1 hsq (sq_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add] at hprod
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  linarith

lemma item_ge {s : ℝ} (hs1 : 5 / 4 ≤ s) (hs2 : s ≤ 2) :
    fsq s ≤ Real.exp (-s) := by
  unfold fsq
  have h_ab : (1 - s / 2) * (4 / 5 * s - 1) ≤ 9 / 160 := by
    have hsq := sq_nonneg ((1 - s / 2) - 3 / 16)
    linarith
  have hb_nn : 0 ≤ 4 / 5 * s - 1 := by linarith
  have hb_le : 4 / 5 * s - 1 ≤ 3 / 5 := by linarith
  have hfsq : (1 - s / 2) * (1 - 4 / 5 * s) ^ 2 ≤ 27 / 800 := by
    have heq : (1 - s / 2) * (1 - 4 / 5 * s) ^ 2 =
        ((1 - s / 2) * (4 / 5 * s - 1)) * (4 / 5 * s - 1) := by ring
    rw [heq]
    have hmul := mul_le_mul h_ab hb_le hb_nn (by norm_num)
    linarith
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 8 := by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hexp_neg2 : 1 / 8 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 2) hexp2.le
  have hexp_s : Real.exp (-2) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  linarith

end B4Block.F02

open B4Block in
theorem B4Block.itemF02 : B4Block.ItemF02 := by
  intro s hs0 hs2
  rcases le_total s (5 / 4) with h | h
  · exact F02.item_le hs0 h
  · exact F02.item_ge h hs2
