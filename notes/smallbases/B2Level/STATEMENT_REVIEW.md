# What the target statements say

## `LevelB2`
The conclusion of `Palprimes.level_theta` (`palprimes/lean/Palprimes/TL1/LevelTheta.lean:243`) with `b := 2`, `θ := 157/500`, letter for letter; the skeleton obtains it by applying that theorem.
- **Sequence.** `piStar 2 N`: the n in [2^(2N), 2^(2N+1)) whose binary digits are a palindrome and which are coprime to `bigB 2 = 2³ - 2 = 6`. So: exactly 2N+1 digits, odd (automatic) and not divisible by 3. N = 1: {5, 7}; N = 2: {17, 31} (tested). Even lengths are not covered (they are all divisible by 3).
- **Moduli.** All q ≤ x^θ coprime to 6, x = 2^(2N+1), squarefree or not, q = 1 included (its term is 0).
- **Weights.** 3^ω(q), ω = number of distinct primes (`cardDistinctFactors` is `primeFactors.card`, tested by `rfl`).
- **Remainder.** A_q - A_1/q with A_q = #{n : q ∣ n}, A_1 = #piStar: density exactly 1/q.
- **Saving.** A_1/(log x)³, natural logarithm. The paper has exp(-c √log x); `level_theta` delivers only the cube. Not uniform: N₀ is not explicit (it is astronomically large: the block length k = 10^10 enters).
- For small N the right side is small and the inequality fails (N = 6..14: left side about 0.5 to 1.3 times A_1). It is an asymptotic statement.

## `LevelElem`
`∀ θ ≤ 157/500, LevelAt θ`, where `LevelAt` uses only `Nat.digits`, `Nat.Coprime _ 6`, `primeFactors.card`, `Real.log`. `LevelAt (157/500) ↔ LevelB2` is proved in `TestStatements.lean`. For θ < 157/500 the sum has fewer nonnegative terms.
Real θ ≤ 0 are included: then at most q = 1 occurs and the sum is 0. θ < 6/25, which `level_theta` excludes, is covered for the same reason.
`θ < 0.314` ("every θ below") follows (tested); the closed end point is included.

## `TL1B2`
The hypothesis `hTL` of `level_theta` with κ = 10⁻⁸ (PF Theorem 1 at θ = 157/500). Points to watch, all checked against the Lean text:
- R0 is a natural number, (2^N)^0.47 ≤ R0 ≤ x^θ; q ranges over any finite set in [R0, 2R0] (closed), coprime to b = 2; h over reduced residues in [0, q); β any real.
- `Fprod 2 N α = ∏_{1 ≤ k < N} |cos(π c_k α)|`: digit 0 (fixed to 1) and the middle digit are left out. PF's F is the same.
- PF writes [D, 2D) in 2.4 and [D, 2D] in 3.3; Lean uses the closed interval throughout (`ls_bound` allows it).

## Items that could be misread
- `nuW`, `Wn`, `ang` use the n innermost positions k = N-n, ..., N-1. `N - n` is truncated subtraction: every use has n ≤ N.
- `K03` quantifies over all n with N ≤ n + k, also n > N: the left side decreases in n, so this is harmless. A, A' are arbitrary reals.
- `K05` at N = 0: R0 ≥ 1, the claim is 0 ≤ θ₂/3 · log R0. True.
- `D09` asks for one level with charge ≤ 0.01: this is PF's g_min, used for the constant types (the true minimum is 0.000248).
- The states in `relStates` are defined by a test (|c|, |r| ≤ 9, 3 ∣ c + r, not ±(9,-9)). That accepted runs stay inside is item C02 (proved); the table `rowsN` is checked against the automaton in D10 (kernel).
