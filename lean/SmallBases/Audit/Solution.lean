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

/-! Base 2: the level of distribution 0.314 and its consequences. -/

/-- Level of distribution, base 2, in elementary terms, for every `θ ≤ 157/500`. -/
theorem palindromes_level_base2 (θ : ℝ) (hθ : θ ≤ 157 / 500) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ,
      S = (Finset.Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
        (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6) →
      ∑ q ∈ (Finset.Icc 1 ⌊((2 : ℝ) ^ (2 * N + 1)) ^ θ⌋₊).filter (fun q => Nat.Coprime q 6),
          (3 : ℝ) ^ q.primeFactors.card * |((S.filter fun n => q ∣ n).card : ℝ) - (S.card : ℝ) / q|
        ≤ (S.card : ℝ) / Real.log ((2 : ℝ) ^ (2 * N + 1)) ^ 3 :=
  SmallBases.level_elementary_base2 θ hθ

/-- Squares of primes, base 2: for every `c₀ > 0` there is `η > 0` such that, for large `N`,
`∑_{x^c₀ < p ≤ x^0.314} #{n : p² ∣ n} ≤ 2^N x^(-η)`, `n` over the binary palindromes with `2N + 1` digits coprime to 6. -/
theorem palindromes_squares_base2 (c₀ : ℝ) (h0 : 0 < c₀) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∑ p ∈ (Finset.Icc 1 ⌊((2 : ℝ) ^ (2 * N + 1)) ^ (157 / 500 : ℝ)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ ((2 : ℝ) ^ (2 * N + 1)) ^ c₀ < (p : ℝ)),
        ((((Finset.Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter fun n => p ^ 2 ∣ n).card : ℝ)
        ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ (2 * N + 1)) ^ (-η) :=
  SmallBases.squares_base2 c₀ h0

open Classical in
/-- The divisor form behind the dichotomy: at least `c 2^N / N` binary palindromes with `2N + 1` digits coprime to 6 have
every divisor `d > 1` larger than `x^(0.314 (83 Ω(d) - 82)/85)`. -/
theorem palindromes_divisors_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ N / N ≤
        (Finset.card (((Finset.Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter
          (fun n => ∀ d : ℕ, d ∣ n → 1 < d →
            ((2 : ℝ) ^ (2 * N + 1)) ^ (157 / 500 * ((83 * (ArithmeticFunction.cardFactors d : ℝ) - 82) / 85)) < (d : ℝ))) : ℝ) :=
  SmallBases.many_palindromes_divisors_base2

/-- Dichotomy, base 2. Infinitely many binary palindromes `n` have at most three prime factors, or have exactly four
(counted with multiplicity), where every prime factor is below `n^(48/125) = n^0.384` and the product of any two of them is
above `n^(31/100)`. (The theorem does not say which alternative occurs infinitely often.) -/
theorem palindromes_dichotomy_base2 :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧
      (Nat.IsAtMostAlmostPrime 3 n ∨
        (Nat.IsAlmostPrime 4 n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) < (n : ℝ) ^ ((48 : ℝ) / 125)) ∧
          ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 2 d → (n : ℝ) ^ ((31 : ℝ) / 100) < (d : ℝ)))}.Infinite :=
  SmallBases.infinite_palindromes_dichotomy_base2

open Classical in
/-- Dichotomy, base 2, counting form. At least `c 2^N / N` of the binary palindromes with `2N + 1` digits coprime to 6 are
as in `palindromes_dichotomy_base2` and have every prime factor `> x^(1/300)`. -/
theorem palindromes_dichotomy_count_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ N / N ≤
        (Finset.card (((Finset.Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter
          (fun n => (Nat.IsAtMostAlmostPrime 3 n ∨
              (Nat.IsAlmostPrime 4 n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) < (n : ℝ) ^ ((48 : ℝ) / 125)) ∧
                ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 2 d → (n : ℝ) ^ ((31 : ℝ) / 100) < (d : ℝ))) ∧
            ∀ p ∈ n.primeFactors, ((2 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 300) < (p : ℝ))) : ℝ) :=
  SmallBases.many_palindromes_dichotomy_base2

/-- Second dichotomy, base 2: large least prime factor. Infinitely many binary palindromes `n` have every prime factor
above `n^(157/2000) = n^0.0785`, and at most three prime factors, or exactly four, where among any three of them (with
multiplicity) one is above `n^(7/25) = n^0.28`. -/
theorem palindromes_dichotomy_large_factors_base2 :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧
      (∀ p ∈ n.primeFactors, (n : ℝ) ^ ((157 : ℝ) / 2000) < (p : ℝ)) ∧
      (Nat.IsAtMostAlmostPrime 3 n ∨
        (Nat.IsAlmostPrime 4 n ∧ ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 3 d →
          ∃ p ∈ d.primeFactors, (n : ℝ) ^ ((7 : ℝ) / 25) < (p : ℝ)))}.Infinite :=
  SmallBases.infinite_palindromes_dichotomy_large_factors_base2

open Classical in
/-- Second dichotomy, base 2, counting form. At least `c 2^N / N` of the binary palindromes with `2N + 1` digits coprime to
6 have every prime factor `≥ x^0.0785` and the shape of `palindromes_dichotomy_large_factors_base2`. -/
theorem palindromes_dichotomy_large_factors_count_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ N / N ≤
        (Finset.card (((Finset.Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter
          (fun n => (Nat.IsAtMostAlmostPrime 3 n ∨
              (Nat.IsAlmostPrime 4 n ∧ ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 3 d →
                ∃ p ∈ d.primeFactors, (n : ℝ) ^ ((7 : ℝ) / 25) < (p : ℝ))) ∧
            ∀ p ∈ n.primeFactors, ((2 : ℝ) ^ (2 * N + 1)) ^ ((157 : ℝ) / 2000) ≤ (p : ℝ))) : ℝ) :=
  SmallBases.many_palindromes_dichotomy_large_factors_base2

/-- `Ω ≤ 4` with large prime factors, base 2. Infinitely many binary palindromes `n` have at most four prime factors and
every prime factor `> n^(1/8)`. (`Palprimes.MT.infinite_palindromes_Omega_le_four_large_factors`: `n^0.0326`, every base.) -/
theorem palindromes_omega_le_four_large_factors_base2 :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.IsAtMostAlmostPrime 4 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 8) < (p : ℝ)}.Infinite :=
  SmallBases.infinite_palindromes_Omega_le_four_large_factors_base2

open Classical in
/-- `Ω ≤ 4` with large prime factors, base 2, counting form. At least `c 2^N / N` of the binary palindromes with `2N + 1`
digits coprime to 6 have `Ω ≤ 4` and every prime factor `≥ x^(1/8)`. -/
theorem palindromes_omega_le_four_large_factors_count_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ N / N ≤
        (Finset.card (((Finset.Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter
          (fun n => Nat.IsAtMostAlmostPrime 4 n ∧
            ∀ p ∈ n.primeFactors, ((2 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 8) ≤ (p : ℝ))) : ℝ) :=
  SmallBases.many_palindromes_Omega_le_four_large_factors_base2

/-- Almost-palindromes, base 2. Infinitely many `n` with at most three prime factors agree with a binary palindrome `m`
except possibly in their lowest `⌊L/50⌋` bits, `L` the number of binary digits of `n` (dividing by `2^f` deletes the lowest `f`
bits). The same digit by digit, with `m` of the same length:
`almost_palindromes_omega_le_three_digits_base2`. -/
theorem almost_palindromes_omega_le_three_base2 :
    {n : ℕ | Nat.IsAtMostAlmostPrime 3 n ∧ ∃ m : ℕ, (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
      n / 2 ^ ((Nat.digits 2 n).length / 50) = m / 2 ^ ((Nat.digits 2 n).length / 50)}.Infinite :=
  SmallBases.infinite_almost_palindromes_Omega_le_three_base2

/-- Almost-palindromes, base 2, digit by digit. For infinitely many `n` with at most three prime factors there is a binary
palindrome `m` with the same number `L` of binary digits whose digits at the positions `i ≥ ⌊L/50⌋` (position 0 is the lowest)
are those of `n`. -/
theorem almost_palindromes_omega_le_three_digits_base2 :
    {n : ℕ | Nat.IsAtMostAlmostPrime 3 n ∧ ∃ m : ℕ, (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
      (Nat.digits 2 m).length = (Nat.digits 2 n).length ∧
      ∀ i, (Nat.digits 2 n).length / 50 ≤ i → (Nat.digits 2 n).getD i 0 = (Nat.digits 2 m).getD i 0}.Infinite :=
  SmallBases.infinite_almost_palindromes_Omega_le_three_digits_base2

open Classical in
/-- Almost-palindromes, base 2, counting form. With `f = ⌊(2N+1)/50⌋`: at least `c 2^(N+f) / N` integers `n` with `2N + 1`
binary digits have `Ω ≤ 3`, every prime factor `> x^(1/250)`, and agree with a binary palindrome except possibly in their lowest
`f` bits. -/
theorem almost_palindromes_omega_le_three_count_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ (N + (2 * N + 1) / 50) / N ≤
        (Finset.card ((Finset.Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter (fun n => Nat.IsAtMostAlmostPrime 3 n ∧
          (∀ p ∈ n.primeFactors, ((2 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 250) < (p : ℝ)) ∧
          ∃ m : ℕ, (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
            n / 2 ^ ((2 * N + 1) / 50) = m / 2 ^ ((2 * N + 1) / 50))) : ℝ) :=
  SmallBases.many_almost_palindromes_Omega_le_three_base2

open Classical in
/-- `Ω ≤ 3` next to a palindrome, base 2. At least `δ 2^N` of the `2^N` binary palindromes `m` with `2N + 1` digits have an
`n` with at most three prime factors and `|n - m| < 2 m^(1/50)`, for every `N ≥ N₀`. -/
theorem near_palindromes_omega_le_three_base2 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      δ * (2 : ℝ) ^ N ≤
        (Finset.card ((Finset.Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter (fun m => (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
          ∃ n : ℕ, Nat.IsAtMostAlmostPrime 3 n ∧ |(n : ℝ) - m| < 2 * (m : ℝ) ^ ((1 : ℝ) / 50))) : ℝ) :=
  SmallBases.near_palindromes_Omega_le_three_base2
