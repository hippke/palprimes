import B4Level.Final
import SmallBases.Common

/-!
# Base 4: palindromes with at most three prime factors, and the level of distribution behind them

The proof: `B4Block.main` (a block of degree 6 with exponent 0.999 and rate 0.687, and the no-carry lemma) and `B4Level`
(a block gives a level of distribution, the squares of primes, and with the sieve of `Omega3` the bound `Ω ≤ 3`).

`level_base4` and `squares_base4` are about the *digit-weighted* palindromes: a base-4 palindrome with `2N + 1` digits and
coprime to 60 has the weight `∏ g(d_k)` over its digits `d_0, …, d_N` (one half and the middle), where
`g = (1/5, 3/10, 3/10, 1/5)`. They say nothing about the palindromes counted with equal weights.
-/

open Finset

namespace SmallBases

/-! ## Blocks -/

/-- **Block theorem, base 4** (part of `B4Block.main`): for `K ≥ 10^232` divisible by 120 a nonnegative trigonometric
polynomial of degree 6 in `K` variables majorises the product of the digit transforms `|G|` of the weights
`(1/5, 3/10, 3/10, 1/5)`, and its constant coefficient is at most `4^(-0.688 K)`. -/
theorem block_base4 : ∀ K : ℕ, 120 ∣ K → 10 ^ 232 ≤ K → ∃ τ : (Fin K → ℤ) → ℝ,
    B4Block.IsBlock4 1 6 K τ ∧ 0 < τ 0 ∧ τ 0 ≤ (4 : ℝ) ^ (-(688 / 1000 : ℝ) * (K : ℝ)) :=
  B4Block.main.1

/-- **Block theorem, base 4, exponent 0.999** (part of `B4Block.main`): the same for `∏ |G|^0.999`, `K ≥ 10^235` divisible
by 120000 and the rate 0.687; `psiT` is the rate, `lA = 0` says that the coefficients have total mass 1. -/
theorem block_base4_exponent : ∀ K : ℕ, 120000 ∣ K → 10 ^ 235 ≤ K → ∃ τ : (Fin K → ℤ) → ℝ,
    B4Block.IsBlock4 (999 / 1000) 6 K τ ∧ 0 < τ 0 ∧ τ 0 ≤ (4 : ℝ) ^ (-(687 / 1000 : ℝ) * (K : ℝ)) ∧
      687 / 1000 ≤ B4Block.psiT K τ ∧ B4Block.lA 6 K τ = 0 :=
  B4Block.main.2.2.1

/-- **No carries in base 4** (part of `B4Block.main`): integer coefficients of size at most 12 on the numbers
`4^k + 4^(2N-k)` (`k < N`) and `4^N` give 0 only if all of them are 0. -/
theorem noCarry_base4 (N : ℕ) (u : Fin N → ℤ) (w : ℤ) (hu : ∀ k, |u k| ≤ 12) (hw : |w| ≤ 12)
    (h : ∑ k : Fin N, u k * (4 ^ (k : ℕ) + 4 ^ (2 * N - (k : ℕ))) + w * 4 ^ N = 0) : u = 0 ∧ w = 0 :=
  B4Block.main.2.2.2.2 N u w hu hw h

/-! ## Level of distribution of the digit-weighted palindromes -/

/-- **Level of distribution, base 4**: for the palindromes with `2N + 1` digits coprime to 60, *weighted by their digits*
with `(1/5, 3/10, 3/10, 1/5)`, every `θ < 687/2000 = 0.3435` is a level of distribution with `3^ω` weights, for all moduli
coprime to 60: `∑_{q ≤ x^θ, (q,60) = 1} 3^ω(q) |A_q - A_1/q| ≤ exp(-c √log x)`, `x = 4^(2N+1)`. -/
theorem level_base4 (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 687 / 2000) : B4Level.LevelAt θ :=
  B4Level.main_level θ h0 h1

/-- **Squares of primes, base 4**: for the palindromes *weighted by their digits* with `(1/5, 3/10, 3/10, 1/5)`,
`∑_{x^c₀ < p ≤ x^c₁} A_{p²} ≤ x^(-η)` with some `η > 0`, for all `0 < c₀ < c₁ < 687/2000`. -/
theorem squares_base4 (c₀ c₁ : ℝ) (h0 : 0 < c₀) (h01 : c₀ < c₁) (h1 : c₁ < 687 / 2000) : B4Level.SquaresAt c₀ c₁ :=
  B4Level.main_squares c₀ c₁ h0 h01 h1

/-! ## At most three prime factors -/

/-- `B4Level.palSet` is the set `Π*` of Palprimes (`4³ - 4 = 60`). -/
theorem palSet_eq_piStar_base4 (N : ℕ) : B4Level.palSet N = Palprimes.piStar 4 N := by
  have h60 : Palprimes.bigB 4 = 60 := by norm_num [Palprimes.bigB]
  ext n
  unfold B4Level.palSet Palprimes.piStar
  rw [mem_filter, mem_filter]
  exact and_congr_right fun _ => and_congr_right fun _ => by rw [h60]

/-- **Main theorem, base 4.** There are infinitely many base-4 palindromes with at most three prime factors counted with
multiplicity. -/
theorem infinite_palindromes_Omega_le_three_base4 :
    {n : ℕ | (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite :=
  B4Level.omega3_base4

/-- **Counting form, base 4.** At least `c (10/3)^N / N` base-4 palindromes with `2N + 1` digits, coprime to 60, have
`Ω ≤ 3` and every prime factor `> x^{1/250}`, `x = 4^{2N+1}`. (The set is `Palprimes.piStar 4 N`, see
`palSet_eq_piStar_base4`.) -/
theorem many_palindromes_Omega_le_three_base4 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (10 / 3 : ℝ) ^ N / N ≤
        (Finset.card (((Finset.Ico (4 ^ (2 * N)) (4 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.Coprime n 60)).filter
          (fun n => ArithmeticFunction.cardFactors n ≤ 3 ∧
            ∀ p ∈ n.primeFactors, ((4 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 250) < (p : ℝ))) : ℝ) :=
  B4Level.main_count

/-- **Large prime factors, base 4.** Infinitely many base-4 palindromes `n` with `Ω(n) ≤ 3` and every prime factor
`> n^{1/250}`. -/
theorem infinite_palindromes_Omega_le_three_large_factors_base4 :
    {n : ℕ | (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.IsAtMostAlmostPrime 3 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ)}.Infinite := by
  obtain ⟨c, hc, N₀, h⟩ := many_palindromes_Omega_le_three_base4
  refine infinite_large_factors_of_exists (b := 4) (N₀ := max N₀ 1) (by norm_num) fun N hN => ?_
  have hN1 : (0 : ℝ) < N := by exact_mod_cast (le_max_right N₀ 1).trans hN
  obtain ⟨n, hn⟩ := exists_of_card_pos (by positivity) (h N ((le_max_left N₀ 1).trans hN))
  rw [mem_filter, mem_filter] at hn
  exact ⟨n, hn.1.1, hn.1.2.1, hn.2.1, by exact_mod_cast hn.2.2⟩

end SmallBases
