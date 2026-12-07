import B3High.Final
import B3Level.Final
import SmallBases.Common

/-!
# Base 3: palindromes with at most three prime factors, and the level of distribution behind them

The proof: `B3High.main` (a block of degree 14 with carry rate `6801/10000 > 17/25`) and `B3Level` (a block gives a
level of distribution, the squares of primes, and with the sieve of `Omega3` the bound `Ω ≤ 3`).

`level_base3`, `squares_base3` and `level_of_block_base3` are about the *digit-weighted* palindromes: a base-3 palindrome
with `2N + 1` digits and coprime to 6 has the weight `∏ g(d_k)` over its digits `d_0, …, d_N` (one half and the middle),
where `g = (3/10, 2/5, 3/10)`. They say nothing about the palindromes counted with equal weights.
-/

open Finset

namespace SmallBases

/-! ## Blocks -/

/-- **Block theorem, base 3, degree 8** (`B3Block.main`): for `K ≥ 10^294` divisible by 200 a nonnegative trigonometric
polynomial of degree 8 in `K` variables majorises the product of the digit transforms `|2/5 + 3/5 cos|`, and its carry
quantity is at most `3^(-0.6739 K M)`. -/
theorem block_base3_degree8 : ∀ K : ℕ, 200 ∣ K → 10 ^ 294 ≤ K → ∃ μ : (Fin K → ℤ) → ℝ,
    B3Block.IsBlock B3Block.digitF 8 K μ ∧
    ∀ N M : ℕ, M * K ≤ N → B3Block.carryNu 8 K μ N M ≤ (3 : ℝ) ^ (-(6739 / 10000 : ℝ) * ((K : ℝ) * (M : ℝ))) :=
  B3Block.main

/-- **Block theorem, base 3, degree 14** (`B3High.main`): the same with degree 14, `K ≥ 10^556` divisible by 400 and the
rate `0.6801`. -/
theorem block_base3_degree14 : ∀ K : ℕ, 400 ∣ K → 10 ^ 556 ≤ K → ∃ μ : (Fin K → ℤ) → ℝ,
    B3Block.IsBlock B3Block.digitF 14 K μ ∧
    ∀ N M : ℕ, M * K ≤ N → B3Block.carryNu 14 K μ N M ≤ (3 : ℝ) ^ (-(6801 / 10000 : ℝ) * ((K : ℝ) * (M : ℝ))) :=
  B3High.main

/-- The degree-14 block in the form used by `B3Level`. -/
theorem blockHyp_base3 : ∃ K : ℕ, 1 ≤ K ∧ B3Level.BlockHyp 14 K (6801 / 10000) := by
  have hK1 : (400 : ℕ) ∣ 400 * 10 ^ 556 := Dvd.intro _ rfl
  have hK2 : (10 : ℕ) ^ 556 ≤ 400 * 10 ^ 556 := Nat.le_mul_of_pos_left _ (by norm_num)
  have hK0 : 1 ≤ 400 * 10 ^ 556 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact ⟨400 * 10 ^ 556, hK0, B3High.main _ hK1 hK2⟩

/-! ## Level of distribution of the digit-weighted palindromes -/

/-- **Theorem A, base 3, general form.** A block of any degree `H` and length `K ≥ 1` with carry rate `ρ` gives, for the
palindromes weighted by their digits with `(3/10, 2/5, 3/10)`, the level of distribution `θ` for every `θ < 1/2` with
`2θ < ρ`: `∑_{q ≤ x^θ, (q,6) = 1} 3^ω(q) |A_q - (7/25)/q| ≤ exp(-c √log x)`, `x = 3^(2N+1)`. -/
theorem level_of_block_base3 (H K : ℕ) (ρ θ : ℝ) (hK : 1 ≤ K) (hB : B3Level.BlockHyp H K ρ) (h0 : 0 < θ)
    (h1 : θ < 1 / 2) (h2 : 2 * θ < ρ) : B3Level.LevelAt θ :=
  B3Level.main_level H K ρ θ hK hB h0 h1 h2

/-- **Level of distribution, base 3**: for the palindromes with `2N + 1` digits coprime to 6, *weighted by their digits*
with `(3/10, 2/5, 3/10)`, every `θ < 6801/20000 = 0.34005` is a level of distribution with `3^ω` weights, for all moduli
coprime to 6: `∑_{q ≤ x^θ, (q,6) = 1} 3^ω(q) |A_q - (7/25)/q| ≤ exp(-c √log x)`, `x = 3^(2N+1)`. -/
theorem level_base3 (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 6801 / 20000) : B3Level.LevelAt θ := by
  obtain ⟨K, hK, hB⟩ := blockHyp_base3
  exact level_of_block_base3 14 K _ θ hK hB h0 (by linarith) (by linarith)

/-- **Squares of primes, base 3**: for the palindromes *weighted by their digits* with `(3/10, 2/5, 3/10)`,
`∑_{x^c₀ < p ≤ x^c₁} A_{p²} ≤ x^(-η)` with some `η > 0`, for all `0 < c₀ < c₁ < 6801/20000`. -/
theorem squares_base3 (c₀ c₁ : ℝ) (h0 : 0 < c₀) (h01 : c₀ < c₁) (h1 : c₁ < 6801 / 20000) :
    B3Level.SquaresAt c₀ c₁ := by
  obtain ⟨K, hK, hB⟩ := blockHyp_base3
  exact B3Level.main_squares 14 K _ c₀ c₁ hK hB h0 h01 (by linarith) (by linarith)

/-! ## At most three prime factors -/

/-- `B3Level.palSet` is the set `Π*` of Palprimes (there: coprime to `3³ - 3 = 24`, which is the same as coprime to 6). -/
theorem palSet_eq_piStar_base3 (N : ℕ) : B3Level.palSet N = Palprimes.piStar 3 N := by
  have h24 : Palprimes.bigB 3 = 6 * 2 ^ 2 := by norm_num [Palprimes.bigB]
  have h6 : ∀ n : ℕ, Nat.Coprime n 6 ↔ Nat.Coprime n (Palprimes.bigB 3) := fun n => by
    rw [h24, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by norm_num)]
    exact ⟨fun h => ⟨h, h.coprime_dvd_right (by norm_num)⟩, fun h => h.1⟩
  ext n
  unfold B3Level.palSet Palprimes.piStar
  rw [mem_filter, mem_filter]
  exact and_congr_right fun _ => and_congr_right fun _ => h6 n

/-- **Main theorem, base 3.** There are infinitely many base-3 palindromes with at most three prime factors counted with
multiplicity. -/
theorem infinite_palindromes_Omega_le_three_base3 :
    {n : ℕ | (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite := by
  obtain ⟨K, hK, hB⟩ := blockHyp_base3
  exact B3Level.main_omega3 14 K _ hK (by norm_num) hB

/-- **Counting form, base 3.** At least `c (5/2)^N / N` base-3 palindromes with `2N + 1` digits, coprime to 6, have `Ω ≤ 3`
and every prime factor `> x^{1/250}`, `x = 3^{2N+1}`. (The set is `Palprimes.piStar 3 N`, see `palSet_eq_piStar_base3`.) -/
theorem many_palindromes_Omega_le_three_base3 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (5 / 2 : ℝ) ^ N / N ≤
        (Finset.card (((Finset.Ico (3 ^ (2 * N)) (3 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.Coprime n 6)).filter
          (fun n => ArithmeticFunction.cardFactors n ≤ 3 ∧
            ∀ p ∈ n.primeFactors, ((3 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 250) < (p : ℝ))) : ℝ) := by
  obtain ⟨K, hK, hB⟩ := blockHyp_base3
  exact B3Level.main_count 14 K _ hK (by norm_num) hB

/-- **Large prime factors, base 3.** Infinitely many base-3 palindromes `n` with `Ω(n) ≤ 3` and every prime factor
`> n^{1/250}`. -/
theorem infinite_palindromes_Omega_le_three_large_factors_base3 :
    {n : ℕ | (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.IsAtMostAlmostPrime 3 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ)}.Infinite := by
  obtain ⟨c, hc, N₀, h⟩ := many_palindromes_Omega_le_three_base3
  refine infinite_large_factors_of_exists (b := 3) (N₀ := max N₀ 1) (by norm_num) fun N hN => ?_
  have hN1 : (0 : ℝ) < N := by exact_mod_cast (le_max_right N₀ 1).trans hN
  obtain ⟨n, hn⟩ := exists_of_card_pos (by positivity) (h N ((le_max_left N₀ 1).trans hN))
  rw [mem_filter, mem_filter] at hn
  exact ⟨n, hn.1.1, hn.1.2.1, hn.2.1, by exact_mod_cast hn.2.2⟩

end SmallBases
