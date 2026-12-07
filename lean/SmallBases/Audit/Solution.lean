import Mathlib
import SmallBases.Final

/-! Solution for `lake comparator` (Ω ≤ 3 in the bases 3 and 4 and in every base `b ≥ 3`). -/

/-- Infinitely many `n` have a palindromic base-3 digit list and at most three prime factors counted with
multiplicity (`n ≠ 0 ∧ Ω n ≤ 3`). -/
theorem palindromes_omega_le_three_base3 :
    {n : ℕ | (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite :=
  SmallBases.infinite_palindromes_Omega_le_three_base3

/-- Infinitely many base-3 palindromes `n` with `Ω(n) ≤ 3` and every prime factor above `n^{1/250}`. -/
theorem palindromes_omega_le_three_large_factors_base3 :
    {n : ℕ | (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.IsAtMostAlmostPrime 3 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ)}.Infinite :=
  SmallBases.infinite_palindromes_Omega_le_three_large_factors_base3

/-- Among the base-3 palindromes with `2N + 1` digits coprime to 6, at least `c (5/2)^N / N` have `Ω ≤ 3` and all
prime factors above `x^{1/250}`, `x = 3^{2N+1}`. -/
theorem palindromes_omega_le_three_count_base3 : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (5 / 2 : ℝ) ^ N / N ≤
    (Finset.card (((Finset.Ico (3 ^ (2 * N)) (3 ^ (2 * N + 1))).filter
        (fun n => (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.Coprime n 6)).filter
        (fun n => ArithmeticFunction.cardFactors n ≤ 3 ∧
          ∀ p ∈ n.primeFactors, ((3 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 250) < (p : ℝ))) : ℝ) :=
  SmallBases.many_palindromes_Omega_le_three_base3

/-- Infinitely many `n` have a palindromic base-4 digit list and at most three prime factors counted with
multiplicity (`n ≠ 0 ∧ Ω n ≤ 3`). -/
theorem palindromes_omega_le_three_base4 :
    {n : ℕ | (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite :=
  SmallBases.infinite_palindromes_Omega_le_three_base4

/-- Infinitely many base-4 palindromes `n` with `Ω(n) ≤ 3` and every prime factor above `n^{1/250}`. -/
theorem palindromes_omega_le_three_large_factors_base4 :
    {n : ℕ | (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.IsAtMostAlmostPrime 3 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ)}.Infinite :=
  SmallBases.infinite_palindromes_Omega_le_three_large_factors_base4

/-- Among the base-4 palindromes with `2N + 1` digits coprime to 60, at least `c (10/3)^N / N` have `Ω ≤ 3` and all
prime factors above `x^{1/250}`, `x = 4^{2N+1}`. -/
theorem palindromes_omega_le_three_count_base4 : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (10 / 3 : ℝ) ^ N / N ≤
    (Finset.card (((Finset.Ico (4 ^ (2 * N)) (4 ^ (2 * N + 1))).filter
        (fun n => (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.Coprime n 60)).filter
        (fun n => ArithmeticFunction.cardFactors n ≤ 3 ∧
          ∀ p ∈ n.primeFactors, ((4 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 250) < (p : ℝ))) : ℝ) :=
  SmallBases.many_palindromes_Omega_le_three_base4

/-- In every base `b ≥ 3` there are infinitely many palindromes with at most three prime factors counted with
multiplicity. -/
theorem palindromes_omega_le_three_every_base : ∀ b : ℕ, 3 ≤ b →
    {n : ℕ | (Nat.digits b n).reverse = Nat.digits b n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite :=
  fun b hb => SmallBases.infinite_palindromes_Omega_le_three b hb

/-- In every base `b ≥ 3`, infinitely many palindromes `n` with `Ω(n) ≤ 3` and every prime factor above `n^{1/250}`. -/
theorem palindromes_omega_le_three_large_factors_every_base : ∀ b : ℕ, 3 ≤ b →
    {n : ℕ | (Nat.digits b n).reverse = Nat.digits b n ∧ Nat.IsAtMostAlmostPrime 3 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ)}.Infinite :=
  fun b hb => SmallBases.infinite_palindromes_Omega_le_three_large_factors b hb

/-- In every base `b ≥ 3`, among the palindromes with `2N + 1` digits coprime to `b³ − b`, at least `c (5/2)^N / log x`,
`x = b^{2N+1}`, have `Ω ≤ 3` and all prime factors above `x^{1/250}`. -/
theorem palindromes_omega_le_three_count_every_base : ∀ b : ℕ, 3 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (5 / 2 : ℝ) ^ N / Real.log ((b : ℝ) ^ (2 * N + 1)) ≤
    (Finset.card (((Finset.Ico (b ^ (2 * N)) (b ^ (2 * N + 1))).filter
        (fun n => (Nat.digits b n).reverse = Nat.digits b n ∧ Nat.Coprime n (b ^ 3 - b))).filter
        (fun n => ArithmeticFunction.cardFactors n ≤ 3 ∧
          ∀ p ∈ n.primeFactors, ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 250) < (p : ℝ))) : ℝ) :=
  fun b hb => SmallBases.many_palindromes_Omega_le_three b hb
