# What the target statements say

Notation: x = `xN N` = 2^(2N+1); `palSet N` = binary palindromes with exactly 2N+1 digits coprime to 6 (`palSet N = Palprimes.piStar 2 N` by `rfl`); c, η, δ, N₀ are not explicit. All counting forms hold for EVERY N ≥ N₀.
Sizes: `palSet N` has about (2/3)·2^N elements, `Palprimes.card_piStar_lower` gives ≥ c·2^N; log x = (2N+1) log 2. So "≥ c 2^N/N" is "≥ c' X/log x". Even lengths are not covered (those palindromes are divisible by 3).
`Nat.IsAtMostAlmostPrime k n` is n ≠ 0 ∧ Ω n ≤ k, `Nat.IsAlmostPrime k n` is n ≠ 0 ∧ Ω n = k (Mathlib; with multiplicity).

## `DichotomyB2`, `DichotomyCountB2`, `DivisorsB2`
Infinitely many binary palindromes n have Ω(n) ≤ 3, or Ω(n) = 4 with (a) every prime factor < n^0.384 and (b) every divisor d with Ω(d) = 2 larger than n^0.31. No digits are excluded; n > 0 by the first alternative's n ≠ 0.
- The exponents use n, not x. Level 0.314 gives 1 - 167θ/85 = 0.38308 (for x, hence for n < x) and 84θ/85 = 0.31031; the rounding to 0.384 and 0.31 is on the safe side.
- Counting form: additionally every prime factor > x^(1/300) (the sieve gives x^0.003694).
- `DivisorsB2` is the strongest form, from which the others follow: every divisor d > 1 exceeds x^(0.314(83Ω(d) - 82)/85). With d = n it contains Ω(n) ≤ 4.
- `d ∣ n → IsAlmostPrime 2 d` covers d = p² too.
- The theorem does not say which alternative occurs infinitely often, and not that Ω ≤ 3 has positive relative frequency.

**New against the repository.** `Palprimes.MT.infinite_palindromes_Omega_le_four` (b = 2): Ω ≤ 4, no shape. `..._large_factors`, `many_palindromes_Omega_le_four`: in addition every prime factor > n^0.0326. In these four primes may have any sizes above that; the largest may be up to n^0.902.
`DichotomyB2` implies the first (tested) and restricts the four-prime case to p₄ < n^0.384, p₁p₂ > n^0.31. r2c's Lean probe (not published) had p₄ < n^0.5 from level 0.2558. In bases ≥ 3 the repository has Ω ≤ 3, so the dichotomy is of interest for base 2 only.

## `Dichotomy2B2`, `Dichotomy2CountB2` (the variant with a large least prime)
Every prime factor > n^0.0785 (0.0785 = 0.314/4), and Ω ≤ 3, or Ω = 4 and among any three prime factors (with multiplicity: every d ∣ n with Ω(d) = 3) one is > n^0.28. That is r2c's Theorem 6 (p₁ ≥ x^(θ/4), p₃ ≥ x^(0.898θ)), NOT Theorem 7 and not the certificates `cert_S*.json`: Theorem 6 needs only the linear sieve functions on s ≤ 4, which are in closed form in Lean.
It is not comparable with `DichotomyB2` (there p₁p₂ and p₄ are bounded, here p₁ and p₃); r2c's numbers: p₁ 0.0785, p₃ 0.282.

## `Omega4LargeFactorsB2`, `Omega4CountB2`
Ω ≤ 4 and every prime factor > n^(1/8) (counting form: ≥ x^(1/8)). r2c Theorem 8 with exactly 1/8. Before: n^0.0326. Contains `Palprimes.MT.infinite_palindromes_Omega_le_four_large_factors` at b = 2 (tested).

## `SquaresB2`
For every c₀ > 0 (the interesting case is small; for c₀ > 0.314 the sum is empty): ∑ over primes x^c₀ < p ≤ x^0.314 of #{n ∈ palSet N : p² ∣ n} ≤ 2^N x^(-η), η > 0 depending on c₀. The upper end is closed and equals the level. Before: `Palprimes.squares_piStar2`, primes in [x^(1/40), x^0.2499], saving (log x)³.

## `AlmostPalB2`, `AlmostPalCountB2`: "palindrome except for the lowest bits"
`PalExcept f n`: there is a binary palindrome m with n / 2^f = m / 2^f (natural division = deleting the f lowest bits). So n and m agree in all bits except possibly the lowest f. `PalExcept 0 n` is "n is a palindrome" (tested).
- In `AlmostPalB2` f = ⌊L/50⌋, L = number of binary digits of n. For L < 50 this is f = 0, i.e. a true palindrome; the statement is about large n.
- m has the same number of bits as n when f < L (the top bits agree); this is not stated, it follows (and is proved in `nearPalB2`).
- Without the condition Ω ≤ 3 the set is trivially infinite; with it, it is not known for f = 0 in base 2.
- Counting form: at least c·2^(N+f)/N of the integers in [2^(2N), 2^(2N+1)) with all prime factors > x^(1/250). The set {n odd, PalExcept f n} has 2^(N+f)/2 elements, so this is the right order X_f/log x.
- β = 1/50 is against the limit (0.34 - 0.314)/(2(1 - 0.314)) = 0.01895. β = 0.019 would also work.

## `NearPalB2`
At least δ·2^N of the 2^N binary palindromes m with 2N+1 bits (N ≥ N₀) have an n with Ω(n) ≤ 3 and |n - m| < 2 m^(1/50). The m include those divisible by 3; n = m is allowed. The constant 2: |n - m| < 2^f ≤ 2^((2N+1)/50) ≤ 2 (2^(2N))^(1/50).

## Items that could be misread
- `GG n m`, `apVal n m`: total length 2N+1 with N = n + m + 2, m + 2 free bits at each end. `coreN N`, `freeM N` use truncated subtraction; all uses have N ≥ 2000 (`params` in `SkelAP.lean`).
- `E02`: `Σ_{r ∈ {1,3}} Σ_{h1 < r}` has 1 + 3 = 4 terms; the condition 2 ∤ v(t) does not occur because all v(t) are odd (S01).
- `F01`: κ, then C, then g, D, D₁, E. At D = 0 both sides are 0.
- `N01`: P0, P1 real, possibly negative (then the sum is empty or the hypothesis covers it).
- `U01`: one C for all f ≥ 1 and all a. x = 0 fails the condition (every prime divides 0), x = 1 satisfies it.
- `W01`: the lower bound needs w ≤ D, the upper bound does not. `ros σ D w` is a finite recursion (`Palprimes.Greaves.Sg`), no limit.
- `W03`: p ranges over all naturals in [y^(1/s₀), y^v), prime or not (harmless).
- `W04`: f need not be positive.
