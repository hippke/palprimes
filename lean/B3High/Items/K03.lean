import B3High.Statements

namespace B3High.K03
open B3High

lemma two_le_base : (2 : ℝ) ≤ 15 * Real.exp (-(9 / 10)) * th1 := by
  unfold th1
  have hmul : Real.exp (-(9 / 10 : ℝ)) * Real.exp (-(7472 / 10000 : ℝ)) =
      Real.exp (-(9 / 10 : ℝ) + -(7472 / 10000 : ℝ)) := (Real.exp_add _ _).symm
  have hexp_le : Real.exp (-2 : ℝ) ≤ Real.exp (-(9 / 10 : ℝ) + -(7472 / 10000 : ℝ)) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hexp2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have he1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he2_lt : Real.exp (2 : ℝ) < 7.5 := by
    rw [hexp2]
    nlinarith
  have he2_pos : 0 < Real.exp (2 : ℝ) := Real.exp_pos 2
  have h15 : (2 : ℝ) ≤ 15 * Real.exp (-2 : ℝ) := by
    rw [Real.exp_neg, le_mul_inv_iff₀ he2_pos]
    linarith
  calc (2 : ℝ) ≤ 15 * Real.exp (-2 : ℝ) := h15
    _ ≤ 15 * Real.exp (-(9 / 10 : ℝ) + -(7472 / 10000 : ℝ)) := by linarith
    _ = 15 * Real.exp (-(9 / 10)) * Real.exp (-(7472 / 10000)) := by
      rw [← hmul]; ring

lemma pow_fourteen_le_two_pow : ∀ n : ℕ, 1000 ≤ n → ((n : ℝ) + 1) ^ 14 ≤ (2 : ℝ) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (((1000 : ℕ) : ℝ) + 1) ^ 14 ≤ (2 : ℝ) ^ 140 := by norm_num
    have h2 : (2 : ℝ) ^ 140 ≤ (2 : ℝ) ^ 1000 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans h2
  | succ k hk ih =>
    have hk' : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep1 : (k : ℝ) + 2 ≤ (103 / 100 : ℝ) * ((k : ℝ) + 1) := by linarith
    have hstep2 : ((k : ℝ) + 2) ^ 14 ≤ ((103 / 100 : ℝ) * ((k : ℝ) + 1)) ^ 14 :=
      pow_le_pow_left₀ (by positivity) hstep1 14
    have hstep3 : ((103 / 100 : ℝ) * ((k : ℝ) + 1)) ^ 14 ≤ 2 * ((k : ℝ) + 1) ^ 14 := by
      rw [mul_pow]
      have hconst : (103 / 100 : ℝ) ^ 14 ≤ 2 := by norm_num
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) 14]
    have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    rw [hcast, hpow]
    linarith

end B3High.K03

theorem B3High.itemK03 : B3High.ItemK03 := by
  intro n hn
  have h1 := B3High.K03.pow_fourteen_le_two_pow n hn
  have h2 : (2 : ℝ) ^ n ≤ (15 * Real.exp (-(9 / 10)) * B3High.th1) ^ n :=
    pow_le_pow_left₀ (by norm_num) B3High.K03.two_le_base n
  exact h1.trans h2
