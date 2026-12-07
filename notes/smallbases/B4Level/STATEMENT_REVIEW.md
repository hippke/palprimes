# Review of the target statements (`B4Level/Defs.lean`)

0. **Trust.** `omega3_base4` mentions only Mathlib notions and has no hypothesis, so nothing below matters for its truth once `check_final.sh` passes. The set:
   n with `Nat.digits 4 n` equal to its reverse (= `List.Palindrome`, tested) and `Nat.IsAtMostAlmostPrime 3 n` (n ≠ 0 and Ω(n) ≤ 3, with multiplicity). Leading zeros do not occur in `Nat.digits`.
1. **`BlockHyp p H K ρ`** = `B4Block.IsBlock4 p H K μ` (same five fields, digit function written as `Omega3.Gg 4 g4`) and μ(0) ≤ 4^(-ρK). `Bridge.gg_eq` proves Omega3.Gg 4 g4 = B4Block.Gg;
   `noCarry_iff` is `Iff.rfl`. Not vacuous: the point mass has rate 0 (tested). K = 0 allows every rate (tested), hence 1 ≤ K everywhere.
   One μ for all N (needed for Lemma SS). No constant in front of 4^(-ρK): `MainB4p` has none.
2. **`palSet`, `palWeight`, `wA`**: n in [4^(2N), 4^(2N+1)), palindrome, coprime to 60; weight ∏_{k ≤ N} g(digit k), middle digit once. Enumerated at N = 0, 1, 2. `palSet N = piStar 4 N` by `rfl`.
3. **`LevelAt θ`**: ∑_{q ≤ x^θ, (q,60)=1} 3^ω(q) |A_q - A_1/q| ≤ exp(-c√log x) for N ≥ N₀. c, N₀ after θ. All q, squarefree or not, class 0 (T09 2.2 (2)). q = 1 contributes 0.
   Main term A_1/q with the true A_1 of that N, not its limit 4/15: this is what `Omega3.RW` and the sieve have (X is a free parameter ≥ 0 of `Item_AbsCountB`, chosen after y).
4. **`LevelSieveB4`**: `levelSumB 4 (palSet N) (palWeight N) (wA N 1) ⌊x^(17/50)⌋`, literally the sieve's expression, plus wA N 1 ≥ c > 0 (without it the sieve's main term could vanish).
5. **`SquaresAt c₀ c₁`**: lower end strict, upper end ≤, as in `L0194.Pset`. Sieve range (x^(1/250), x^(83/250)] (tested); 2·83/250 = 0.664 < 0.687.
6. **`LevelB4`, `SquaresB4`**: θ, c₁ < 0.3435 = 0.687/2, strict. Both unconditional after `B4Block.main`. **`LevelTheorem`, `SquaresTheorem`**: general p, H ≤ 12, K, ρ.
7. **`CountB4`**: ≥ c(10/3)^N/N palindromes of 2N+1 digits. At N = 0 the division by 0 is harmless (N₀ ≥ 1 in the proof).
8. **Items**: `ItemR01` is true for all μ, K = 0, M = 0 included. `Q03` asks Q ≥ 5 (a prime ≥ 5 does not divide 4).
