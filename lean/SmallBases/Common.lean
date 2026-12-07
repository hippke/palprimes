import Palprimes.Defs

/-!
# From the counting form to large prime factors

If for all large `N` some palindrome with `2N + 1` digits has `Ω ≤ 3` and all prime factors above `x^{1/250}`,
`x = b^{2N+1}`, then infinitely many palindromes `n` have `Ω(n) ≤ 3` and all prime factors above `n^{1/250}`
(`n < x`). The argument is that of `Omega3.largeFactors_of_count`, for any base.
-/

open Finset

namespace SmallBases

theorem infinite_large_factors_of_exists {b N₀ : ℕ} (hb : 2 ≤ b)
    (h : ∀ N ≥ N₀, ∃ n ∈ Ico (b ^ (2 * N)) (b ^ (2 * N + 1)), (Nat.digits b n).reverse = Nat.digits b n ∧
      ArithmeticFunction.cardFactors n ≤ 3 ∧
      ∀ p ∈ n.primeFactors, ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 250) < (p : ℝ)) :
    {n : ℕ | (Nat.digits b n).reverse = Nat.digits b n ∧ Nat.IsAtMostAlmostPrime 3 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ)}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  obtain ⟨n, hn, hpal, h3, hbig⟩ := h (max N₀ (M + 1)) (le_max_left _ _)
  set N := max N₀ (M + 1) with hN
  obtain ⟨h1, h2⟩ := mem_Ico.1 hn
  have hpow : 1 ≤ b ^ (2 * N) := Nat.one_le_pow _ _ (by omega)
  have hle : n ≤ M := by
    refine hM ⟨hpal, ⟨by omega, h3⟩, fun p hp => lt_of_le_of_lt ?_ (hbig p hp)⟩
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2.le) (by norm_num)
  have hlt : M < b ^ (2 * N) := by
    calc M < N := by omega
      _ < 2 ^ N := Nat.lt_two_pow_self
      _ ≤ b ^ N := Nat.pow_le_pow_left hb _
      _ ≤ b ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- A positive lower bound for a count gives an element. -/
theorem exists_of_card_pos {s : Finset ℕ} {r : ℝ} (hr : 0 < r) (h : r ≤ (s.card : ℝ)) : ∃ n, n ∈ s :=
  Finset.card_pos.1 (by exact_mod_cast hr.trans_le h)

end SmallBases
