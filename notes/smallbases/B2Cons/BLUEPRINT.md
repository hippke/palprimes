# Blueprint: consequences of the base-2 level 0.314 (package `B2Cons`)

Design 2026-12-07. r2c = `b2_o3_2026-12-07/r2c_near_miss` (REPORT.txt, PROOF_T1.txt). θ = 157/500 = 0.314 throughout.

## 1. Critical reading of r2c
| Claim | Verdict |
|---|---|
| Theorem 5 (dichotomy), "Greaves' inequality without the size of n" | **Correct.** `Shape.lean` is r2c's Lean file with the namespace changed: the inequality (item S01R2) and the sieve (`item_AbsCountR2`) are kernel-checked for every finite set. Nothing about the size of n enters. |
| Squares up to x^θ (PROOF_T1 §3, last paragraph, β = 0) | **Correct.** In Lean: j = ⌊log₂ p⌋ - 1 innermost positions; the exact Parseval identity mod p² is `Omega3.itemQ03`, which holds for b = 2. The cut of `B2Level.tl1` serves unchanged. Below (2^N)^0.47 a shorter core (N' = 2⌊log₂ p⌋), as r2c says. |
| Lemma 1 (frequencies of ends and core do not interact) | **Correct**, also by brute force. 6 unused outermost core positions are enough at H = 10 (item R01). `B2Level.point_le` allows this: it works with the innermost positions. |
| Theorem 1 (level of the almost palindromes) | **Correct, with one simplification.** r2c bounds the Dirichlet kernel of a free end by a sum of Fejér kernels. Here the free ends carry the Fejér weight (low end 1 + 2(a+b), high end 2^(m+1) + a' + b'), so the transform IS a product of Fejér kernels, nonnegative with mean 2^(-m); the sieve accepts weights, each value has weight ≤ 4^m, so the count loses a constant. |
| | (Lev_θ) is not used as such: moduli ≤ x_core^0.24 by `Palprimes.farey_total_le` at the core length (drop the ends, they are ≤ 1), all larger ones by the new dyadic bound. |
| "The squares for that sequence" | **Correct**: same bound with the ends' gain, squares up to x^0.332. |
| Corollary 1(a) | **Correct**; needs an upper bound sieve in intervals (item U01, Selberg from `Palprimes`). 1(b) is not formalised. |
| Theorem 6 | **Correct** and works at θ = 0.314: b = 0.898 gives 0.314(2/4 + 3b) = 1.0029 > 1 and log(449/51) < log 9. |
| Theorem 8 at x^(1/8) | **Correct** at θ = 0.314: 0.40901 < 0.41343 (item W06). It does not follow from the certificate; it needs the linear sieve with Richert's weights (items W01 to W07). |
| Theorem 7, `cert_S*.json` | Not used: needs f(5), F on [3,4] and 78 steps; Theorem 6 gives more for p₁, p₃ at this θ. |

Nothing failed. Ω ≤ 3 for true palindromes is not claimed.

## 2. Route
`GG n m` (Defs) is the normalised transform of a symmetric core of 2n+1 bits with m+2 weighted free bits at each end. m = 0: palindromes (`GG n 0 α = Fprod 2 n (4α)`, and the factor 4 disappears because multiplication by 2 permutes fractions with odd denominator, P01).
- **`tlAt`** (`SkelTL.lean`), for n ≥ n₀, m ≤ n, (2^n)^0.47 ≤ R0 ≤ 4^m (2^(2n+1))^0.314, R0 ≤ 2^(0.8n): the sum of `GG n m` over h/q + β, R0 ≤ q ≤ 2R0 odd, is ≤ R0 2^(-κ₀n); and ∑_p p^(-2) ∑_{h mod p²} GG n m (h/p²) ≤ 2^(-κ₀n), p prime in [R0, 2R0). κ₀ = 10⁻⁸.
  Adapted from `B2Level.tl1`, with its `point_le`, K01, K02 (at R0/4^m), K03, K05 unchanged.
- **Squares** (`SkelSq.lean`): dyadic blocks (N01), shorter core (P04). `SquaresB2`.
- **Dichotomy** (`SkelDich.lean`): `B2Level.main_level`, `SquaresB2`, `Shape`.
- **Almost palindromes** (`SkelAP.lean`): N, f = ⌊(2N+1)/50⌋, m = f - 2, n = N - f. Level x^0.34 (`levelAP`), squares up to x^0.332 (`squaresAP`), `Shape` at y = x^(17/50): the divisor condition with d = n excludes Ω ≥ 4.
- **Linear sieve** (`SkelW.lean`): Rosser's sums and `Palprimes.E1.rosserAsymp_of_two_le`, weights a - b·log p/log y on [y^(1/s₀), y^v), 2 < s₀ ≤ 4. (s₀, v, a, b) = (314/125, 21/25, 3297/3985, 785/797) for Ω ≤ 4; (4, 449/500, 1/3, 0) for the second dichotomy.

## 3. Numbers and margins
| Quantity | Value | Margin |
|---|---|---|
| β = 1/50 | limit 0.01895 | 0.00105 |
| N02: x^0.34 against 4^m x_core^0.314 | 0.34 against 0.34144 (exponent of x), minus O(1) bits | 0.00144, hence N ≥ 2000 |
| p₄ < n^0.384 | 0.38308 | 9·10⁻⁴ |
| p₁p₂ > n^0.31 | 0.31031 | 3·10⁻⁴ |
| W06 | 0.40901 < 0.41343 | 4.4·10⁻³ |
| second dichotomy: Ω ≤ 4 | 1.0029 > 1 | 2.9·10⁻³ |
| second dichotomy: main term | 449/51 = 8.80 < 9 | 0.2 |
| second dichotomy: p₃ > n^0.28 | 0.28197 | 2·10⁻³ |

## 4. Items (30: 13 E, 16 M, 1 H; about 2350 lines; installed: P03, W06)
| Item | Tag | Lines | What | Used for |
|---|---|---|---|---|
| E01 | M | 110 | exponential sum of the almost palindromes | 4 |
| E02 | M | 80 | remainder A_q - A_1/q by exponential sums | 4 |
| E03 | E | 35 | multiples of q by exponential sums | 4 |
| E04 | E | 45 | the same for palindromes | 1, 2, 3 |
| S01 | M | 120 | almost palindromes: size, parity, palindrome except for the low bits | 4 |
| S02 | M | 60 | each value ≤ 4^m times | 4 |
| S03 | M | 60 | half of the values not divisible by 3 | 4 |
| R01 | E | 45 | relation lemma | all |
| R02 | E | 50 | Fejér kernel as a cosine sum | all |
| R03 | M | 130 | sum over fractions (twin: B2Level F03) | all |
| R04 | M | 90 | product of kernels as a cosine sum | all |
| P01 | E | 60 | multiplication by 2^f permutes fractions | all |
| P02 | M | 70 | Parseval mod p² | all |
| P03 | E | done | period 1 | all |
| P04 | E | 45 | shorter core | all |
| F01 | M | 80 | 3^ω/q weights, dyadic (twin: `Palprimes.farey_high`) | 4 |
| F02 | M | 100 | small moduli (twin: `Palprimes.level_theta`) | 4 |
| F03 | M | 100 | asymptotics of the level | 4 |
| N01 | E | 50 | dyadic sum over primes | all |
| N02 | E | 60 | exponents for β = 1/50 | 4 |
| N03 | E | 45 | asymptotics, squares | 1, 2, 3 |
| N04 | E | 55 | asymptotics, squares | 4 |
| U01 | M | 110 | upper bound sieve in an interval | 4 (near) |
| W01 | M | 130 | Rosser's sieve, finite form | 3, second dichotomy |
| W02 | M | 130 | the same with weights | 3, second dichotomy |
| W03 | H | 150 | asymptotics of the sums (twin: `Palprimes.MT.bigLeaf_approx`) | 3, second dichotomy |
| W04 | M | 130 | prime sum to integral (from W07) | 3, second dichotomy |
| W05 | E | 50 | the integral | 3, second dichotomy |
| W06 | E | done | numerical condition | 3 |
| W07 | M | 90 | Mertens on [y^a, y^v) | 3, second dichotomy |

"Used for": 1 = SquaresB2, 2 = DichotomyB2 etc., 3 = Omega4LargeFactorsB2, 4 = AlmostPalB2, NearPalB2.
**Targets 1 and 2 (the dichotomy) need only E04, R01 to R04, P01 to P04, N01, N03.** Do these first.
All items can run in parallel. Order of risk: W03, R03, W04, W01, W02, S01, E01.

## 5. Integration into the public repository
Module names and namespace `B2Cons` (with `B2Cons.Shape`) collide with nothing. No absolute path in any Lean file. Import chain: `B2Level.Final`, `Omega3.Items.Q03` → `SkelTL` → `SkelSq` → `SkelDich` (also `Shape`, `Palprimes.Omega4.Corollaries`) → `SkelAP`, `SkelW` → `Skeleton` → `Final`.
The library needs `roots = ["B2Cons.Final"]`, `globs = ["B2Cons.+"]`. `#print axioms` occurs in `TestStatements.lean` only. `Shape.lean` compiles in about 1 minute, `SkelTL.lean` in 30 s, the rest in seconds.
