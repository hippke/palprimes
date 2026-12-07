import B4Block.Statements

namespace B4Block.K03
open B4Block

lemma two_le_seven_mul_th1 : (2 : ℝ) ≤ 7 * th1 := by
  unfold th1
  norm_num

lemma pow_six_le_two_pow : ∀ n : ℕ, 1000 ≤ n → ((n : ℝ) + 1) ^ 6 ≤ (2 : ℝ) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (((1000 : ℕ) : ℝ) + 1) ^ 6 ≤ (2 : ℝ) ^ 60 := by norm_num
    have h2 : (2 : ℝ) ^ 60 ≤ (2 : ℝ) ^ 1000 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans h2
  | succ k hk ih =>
    have hk' : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep1 : ((k : ℝ) + 2) ≤ (11 / 10 : ℝ) * ((k : ℝ) + 1) := by linarith
    have hstep2 : ((k : ℝ) + 2) ^ 6 ≤ ((11 / 10 : ℝ) * ((k : ℝ) + 1)) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hstep1 6
    have hstep3 : ((11 / 10 : ℝ) * ((k : ℝ) + 1)) ^ 6 ≤ 2 * ((k : ℝ) + 1) ^ 6 := by
      rw [mul_pow]
      have hconst : (11 / 10 : ℝ) ^ 6 ≤ 2 := by norm_num
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) 6]
    have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    rw [hcast, hpow]
    linarith

end B4Block.K03

open B4Block in
theorem B4Block.itemK03 : B4Block.ItemK03 := by
  intro n hn
  have h1 := K03.pow_six_le_two_pow n hn
  have h2 : (2 : ℝ) ^ n ≤ (7 * th1) ^ n :=
    pow_le_pow_left₀ (by norm_num) K03.two_le_seven_mul_th1 n
  exact h1.trans h2
