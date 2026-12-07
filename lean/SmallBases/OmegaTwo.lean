import KappaP.Final

/-!
# Every base `b ≥ 3`: Ω ≤ 2 for partly mirrored digits and near palindromes

`Ω ≤ 2` for infinitely many palindromes is open in every base. Proved here, from the library `KappaP`, for every base `b ≥ 3`:

* `infinite_kappa_palindromes_Omega_le_two`: infinitely many integers with `Ω ≤ 2` whose outer share `37/50` of the digits is
  mirrored (`KappaOmega2` has `7/10`);
* `infinite_near_palindromes_Omega_le_two`: infinitely many `n` with `Ω(n) ≤ 2` and a palindrome `m`, `|n - m| < n^(13/100)`;
* `many_kappa_palindromes_Omega_le_two`, `many_near_palindromes_Omega_le_two`: the counting forms, for the odd lengths `2N + 1`,
  with every prime factor above `x^(1/167)`, `x = b^(2N+1)`.

The constants `c`, `N₀` depend on `b` and are not explicit, and the counts are below the expected order by a power of `x`. The
counting form for `7/10` (`KappaOmega2.many_kappaPal_Omega_le_two`) has prime factors above `x^(1/100)`, so it does not follow from
the one here. All statements use Mathlib definitions only; `ArithmeticFunction.cardFactors` is `Ω`.
-/

open Finset

set_option linter.style.longLine false

namespace SmallBases

/-- **κ-palindromes, κ = 37/50.** For every base `b ≥ 3` there are infinitely many `n` with at most two prime factors counted with
multiplicity whose last `⌊37L/100⌋` digits mirror their first `⌊37L/100⌋` digits (`L` = number of digits). -/
theorem infinite_kappa_palindromes_Omega_le_two (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (∀ i < 37 * (Nat.digits b n).length / 100,
        (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
      Nat.IsAtMostAlmostPrime 2 n}.Infinite :=
  KappaP.infinite_kappaPal_Omega_le_two b hb

/-- **κ-palindromes, κ = 37/50, counting form.** With `m = ⌊37(2N+1)/100⌋`, `W = b^(2N+1-2m)` and `x = b^(2N+1)`: at least
`c 2^m W / log x` integers with `2N + 1` digits, coprime to `b³ - b`, have their first `m` digits mirroring the last `m`, `Ω ≤ 2`, and
every prime factor `> x^(1/167)`, for every `N ≥ N₀`. -/
theorem many_kappa_palindromes_Omega_le_two (b : ℕ) (hb : 3 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ (37 * (2 * N + 1) / 100) * ((b ^ (2 * N + 1 - 2 * (37 * (2 * N + 1) / 100)) : ℕ) : ℝ) /
          Real.log ((b : ℝ) ^ (2 * N + 1)) ≤
        (#(((Ico (b ^ (2 * N)) (b ^ (2 * N + 1))).filter
          (fun n => (∀ i < 37 * (Nat.digits b n).length / 100,
              (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
            Nat.Coprime n (b ^ 3 - b))).filter
          (fun n => ArithmeticFunction.cardFactors n ≤ 2 ∧
            ∀ p ∈ n.primeFactors, ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 167) < (p : ℝ))) : ℝ) :=
  kappa_palindromes_37_50_omega_le_two_count b hb

/-- **`Ω ≤ 2` near a palindrome.** For every base `b ≥ 3` there are infinitely many `n` with at most two prime factors counted with
multiplicity and a base-`b` palindrome `m` with `|n - m| < n^(13/100)`. -/
theorem infinite_near_palindromes_Omega_le_two (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | Nat.IsAtMostAlmostPrime 2 n ∧ ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧
      |(n : ℝ) - m| < (n : ℝ) ^ ((13 : ℝ) / 100)}.Infinite :=
  KappaP.infinite_nearPal_Omega_le_two b hb

open Classical in
/-- **`Ω ≤ 2` near a palindrome, counting form.** With `f = ⌊13N/50⌋` and `x = b^(2N+1)`: at least `c 2^(N-f) b^(2f) / log x` integers
`n` with `2N + 1` digits have `Ω ≤ 2`, every prime factor `> x^(1/167)`, and agree with a base-`b` palindrome except possibly in their
lowest `f` digits, for every `N ≥ N₀`. -/
theorem many_near_palindromes_Omega_le_two (b : ℕ) (hb : 3 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ (N - 13 * N / 50) * (b : ℝ) ^ (2 * (13 * N / 50)) / Real.log ((b : ℝ) ^ (2 * N + 1)) ≤
        (#((Ico (b ^ (2 * N)) (b ^ (2 * N + 1))).filter (fun n => ArithmeticFunction.cardFactors n ≤ 2 ∧
          (∀ p ∈ n.primeFactors, ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 167) < (p : ℝ)) ∧
          ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧
            n / b ^ (13 * N / 50) = m / b ^ (13 * N / 50))) : ℝ) :=
  KappaP.many_nearPal_Omega_le_two b hb

end SmallBases
