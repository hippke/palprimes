import Omega3.Final
import SmallBases.Base2
import SmallBases.Base3
import SmallBases.Base4
import SmallBases.OmegaTwo

/-!
# Ω ≤ 3 in every base `b ≥ 3`

Bases 3 and 4 from `SmallBases.Base3` and `SmallBases.Base4`, bases `b ≥ 5` from `Omega3.Final`.
`SmallBases.Base2` (weaker theorems in base 2) and `SmallBases.OmegaTwo` (`Ω ≤ 2` for integers that are only partly or nearly palindromes)
are imported so that this module contains all public theorems.
-/

open Finset

namespace SmallBases

/-- **Main theorem.** For every base `b ≥ 3` there are infinitely many palindromes with at most three prime factors
counted with multiplicity. -/
theorem infinite_palindromes_Omega_le_three (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | Palprimes.IsPalindrome b n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite := by
  rcases (by omega : b = 3 ∨ b = 4 ∨ 5 ≤ b) with rfl | rfl | h
  · exact infinite_palindromes_Omega_le_three_base3
  · exact infinite_palindromes_Omega_le_three_base4
  · exact Omega3.infinite_palindromes_Omega_le_three b h

/-- `c rᴺ / N ≤ a` with `r ≥ 5/2` gives `c (5/2)ᴺ / log b^{2N+1} ≤ a`. -/
private theorem count_aux {b N : ℕ} (hb : 3 ≤ b) (hN : 1 ≤ N) {c r a : ℝ} (hc : 0 < c) (hr : 5 / 2 ≤ r)
    (h : c * r ^ N / N ≤ a) : c * (5 / 2 : ℝ) ^ N / Real.log ((b : ℝ) ^ (2 * N + 1)) ≤ a := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hx : (N : ℝ) ≤ Real.log ((b : ℝ) ^ (2 * N + 1)) := by
    rw [Real.log_pow]; push_cast; nlinarith
  refine le_trans ?_ h
  gcongr

/-- **Counting form.** For every base `b ≥ 3`, at least `c (5/2)^N / log x` palindromes with `2N + 1` digits, coprime to
`b³ − b`, have `Ω ≤ 3` and every prime factor `> x^{1/250}`, `x = b^{2N+1}`. The growth rates in the sources are better:
`5/2` for `b = 3`, `10/3` for `b = 4`, `3` for `b ≥ 5` (`Omega3.many_palindromes_Omega_le_three`). -/
theorem many_palindromes_Omega_le_three (b : ℕ) (hb : 3 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (5 / 2 : ℝ) ^ N / Real.log ((b : ℝ) ^ (2 * N + 1)) ≤
        (#((Palprimes.piStar b N).filter (fun n => ArithmeticFunction.cardFactors n ≤ 3 ∧
          ∀ p ∈ n.primeFactors, ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 250) < (p : ℝ))) : ℝ) := by
  rcases (by omega : b = 3 ∨ b = 4 ∨ 5 ≤ b) with rfl | rfl | h
  · obtain ⟨c, hc, N₀, h⟩ := many_palindromes_Omega_le_three_base3
    refine ⟨c, hc, max N₀ 1, fun N hN => count_aux le_rfl ((le_max_right _ _).trans hN) hc le_rfl ?_⟩
    rw [← palSet_eq_piStar_base3]
    exact_mod_cast h N ((le_max_left _ _).trans hN)
  · obtain ⟨c, hc, N₀, h⟩ := many_palindromes_Omega_le_three_base4
    refine ⟨c, hc, max N₀ 1, fun N hN =>
      count_aux (r := 10 / 3) (by norm_num) ((le_max_right _ _).trans hN) hc (by norm_num) ?_⟩
    rw [← palSet_eq_piStar_base4]
    exact_mod_cast h N ((le_max_left _ _).trans hN)
  · obtain ⟨c, hc, N₀, h⟩ := Omega3.many_palindromes_Omega_le_three b h
    refine ⟨c, hc, N₀, fun N hN => le_trans ?_ (h N hN)⟩
    have hL : 0 ≤ Real.log ((b : ℝ) ^ (2 * N + 1)) :=
      Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b)))
    unfold Omega3.xx
    gcongr
    norm_num

/-- **Large prime factors.** For every base `b ≥ 3` there are infinitely many palindromes with `Ω ≤ 3` and every prime
factor `> n^{1/250}`. -/
theorem infinite_palindromes_Omega_le_three_large_factors (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | Palprimes.IsPalindrome b n ∧ Nat.IsAtMostAlmostPrime 3 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ)}.Infinite := by
  rcases (by omega : b = 3 ∨ b = 4 ∨ 5 ≤ b) with rfl | rfl | h
  · exact infinite_palindromes_Omega_le_three_large_factors_base3
  · exact infinite_palindromes_Omega_le_three_large_factors_base4
  · exact Omega3.infinite_palindromes_Omega_le_three_large_factors b h

end SmallBases
