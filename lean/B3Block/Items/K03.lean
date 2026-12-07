import B3Block.Statements

namespace B3Block.K03
open B3Block

lemma two_le_five_mul_q0 : (2 : ℝ) ≤ 5 * q0 := by
  unfold q0
  norm_num

lemma pow_four_le_two_pow : ∀ n : ℕ, 1000 ≤ n → ((n : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (((1000 : ℕ) : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ 40 := by norm_num
    have h2 : (2 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 1000 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans h2
  | succ k hk ih =>
    have hk' : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep1 : ((k : ℝ) + 2) ≤ (11 / 10 : ℝ) * ((k : ℝ) + 1) := by linarith
    have hstep2 : ((k : ℝ) + 2) ^ 4 ≤ ((11 / 10 : ℝ) * ((k : ℝ) + 1)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hstep1 4
    have hstep3 : ((11 / 10 : ℝ) * ((k : ℝ) + 1)) ^ 4 ≤ 2 * ((k : ℝ) + 1) ^ 4 := by
      rw [mul_pow]
      have hconst : (11 / 10 : ℝ) ^ 4 ≤ 2 := by norm_num
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) 4]
    have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    rw [hcast, hpow]
    linarith

end B3Block.K03

theorem B3Block.itemK03 : B3Block.ItemK03 := by
  intro n hn
  have h1 := B3Block.K03.pow_four_le_two_pow n hn
  have h2 : (2 : ℝ) ^ n ≤ (5 * B3Block.q0) ^ n :=
    pow_le_pow_left₀ (by norm_num) B3Block.K03.two_le_five_mul_q0 n
  exact h1.trans h2
