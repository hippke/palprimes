import B3Block.Statements

namespace B3Block.K04
open B3Block

lemma exp_six_fifths_le_five : Real.exp (6 / 5 : ℝ) ≤ 5 := by
  have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have h6 : (Real.exp (6 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    norm_num
  have hpow : (Real.exp (6 / 5 : ℝ)) ^ 5 ≤ (5 : ℝ) ^ 5 := by
    rw [h6]
    calc (Real.exp 1) ^ 6 ≤ (2.72 : ℝ) ^ 6 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 6
      _ ≤ (5 : ℝ) ^ 5 := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow

lemma one_fifth_le_exp_neg_six_fifths : (1 / 5 : ℝ) ≤ Real.exp (-(6 / 5 : ℝ)) := by
  rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _)]
  exact exp_six_fifths_le_five

end B3Block.K04

theorem B3Block.itemK04 : B3Block.ItemK04 := by
  intro θ
  unfold B3Block.digitF
  set s : ℝ := 1 - Real.cos θ
  have hs_le : s ≤ 2 := by
    have := Real.neg_one_le_cos θ
    linarith
  have hcos : 2 / 5 + 3 / 5 * Real.cos θ = 1 - 3 / 5 * s := by
    dsimp [s]; ring
  have hexp : -(3 / 5 : ℝ) * (1 - Real.cos θ) = -(3 / 5 * s) := by
    dsimp [s]; ring
  rw [hcos, hexp, abs_le]
  constructor
  · have h1 : (3 / 5 * s - 1 : ℝ) ≤ 1 / 5 := by linarith
    have h2 : (1 / 5 : ℝ) ≤ Real.exp (-(6 / 5 : ℝ)) := B3Block.K04.one_fifth_le_exp_neg_six_fifths
    have h3 : Real.exp (-(6 / 5 : ℝ)) ≤ Real.exp (-(3 / 5 * s)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  · have h1 := Real.add_one_le_exp (-(3 / 5 * s))
    linarith
