# What the target statements say

Notation: base b ≥ 3, x = `xx b N` = b^(2N+1). `Nat.IsAtMostAlmostPrime 2 n` is n ≠ 0 ∧ Ω(n) ≤ 2 (Mathlib, with multiplicity); `bigB b` = b³ − b. c > 0 and N₀ depend on b and are not explicit. All counting forms hold for EVERY N ≥ N₀. All theorems are for every b ≥ 3 and have no further hypotheses.
Status: all four statements are proved in Lean, for every b ≥ 3, with the standard axioms only (`lean/KappaP/Final.lean`; audit `../LEAN_AUDIT_KAPPAP.md`).

## T1: `MainTheoremK`, `MainCountK` (κ = 37/50)
```lean
def IsKappaPal (b n : ℕ) : Prop :=
  ∀ i < 37 * (Nat.digits b n).length / 100,
    (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0
def MainTheoremK : Prop :=
  ∀ b : ℕ, 3 ≤ b → {n : ℕ | IsKappaPal b n ∧ Nat.IsAtMostAlmostPrime 2 n}.Infinite
```
Plain reading: in every base b ≥ 3 there are infinitely many integers n ≥ 1 with at most two prime factors (with multiplicity) such that, L being the number of base-b digits of n, the first ⌊37L/100⌋ digits are the last ⌊37L/100⌋ digits read backwards. The other digits (about 26 % of them, in the middle) are arbitrary. Both outer parts together are the share κ = 37/50.

Counting form `MainCountK`: for every N ≥ N₀ at least c·2^m·W/log x integers with exactly 2N+1 digits, coprime to b³ − b, are κ-palindromes with Ω ≤ 2 and all prime factors above x^(1/167). m = `mK N` = ⌊37(2N+1)/100⌋, W = `WK b N` = b^(2N+1−2m).

Not vacuous: `Nat.digits b n` has no leading zeros, so L is the true length and the `getD` default is never used for i < L. For L < 3 the bound ⌊37L/100⌋ is 0 and every n qualifies, so the content is in large n; that large n occur is what `Infinite` says, and the counting form gives them explicitly: for N ≥ N₀ its left side is positive (c > 0, log x > 0), so there is such an n in [b^(2N), b^(2N+1)) for every N ≥ N₀. n = 0 is excluded by n ≠ 0.

### Against the published κ = 7/10 theorem (`KappaOmega2`)
| | published | here |
|---|---|---|
| mirrored pairs | `7 * L / 20` | `37 * L / 100` |
| `mK N` | `7 * (2N+1) / 20` | `37 * (2N+1) / 100` |
| infinitude | `{n ∣ IsKappaPal b n ∧ Nat.IsAtMostAlmostPrime 2 n}.Infinite`, all b ≥ 3 | identical text |
| counting form | `c * 2 ^ mK N * WK b N / log (xx b N) ≤ #...`, 2N+1 digits, coprime to b³−b | identical text, other `mK`, `WK` |
| prime factors in the counting form | above x^(1/100) | above x^(1/167): **weaker** |
| Mathlib-only forms | `kappa_palindromes_omega_le_two`, `..._count` | `kappa_palindromes_37_50_omega_le_two`, `..._count` (`Final.lean`) |

- `MainTheoremK` here implies the published `KappaOmega2.MainTheoremK` (⌊7L/20⌋ ≤ ⌊37L/100⌋). Proved in `TestStatements.lean`.
- `MainCountK` here does NOT imply the published counting form: the exponent 1/167 < 1/100 is the sieve's (P⁻ > y^(1/85), y = x^(85/167)), and 2^m W is a smaller number (m is larger). A reader must be told both.
- 2^m W is a lower bound of the right order in N only for the weighted count; the true number of κ-palindromes is about b^m W. So for b ≥ 3 the counting form is weaker than the order X/log x by a power of x. This is the same loss as in the published form (there the weights are bounded by 1/2).

### Against the paper (R1B Theorem K2 and 4.2)
Weaker: κ = 37/50 in place of every κ < 0.744022 (85/167) or < 0.751937 (the paper sieve t21). Odd lengths 2N+1 only in the counting form (the infinitude says nothing about the length). No statement for b = 2. Equal otherwise.

## T2: `MainNear`, `MainNearCount` (distance n^(13/100))
```lean
def MainNear : Prop :=
  ∀ b : ℕ, 3 ≤ b → {n : ℕ | Nat.IsAtMostAlmostPrime 2 n ∧ ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧
    |(n : ℝ) - m| < (n : ℝ) ^ (13 / 100 : ℝ)}.Infinite
def PalExcept (b f n : ℕ) : Prop := ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧ n / b ^ f = m / b ^ f
def MainNearCount : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ nN N * (b : ℝ) ^ (2 * fN N) / Real.log (xx b N) ≤
      (#((Ico (b ^ (2 * N)) (b ^ (2 * N + 1))).filter fun n => Ω n ≤ 2 ∧
        (∀ p ∈ n.primeFactors, xx b N ^ (1 / 167 : ℝ) < (p : ℝ)) ∧ PalExcept b (fN N) n) : ℝ)
```
Plain reading: in every base b ≥ 3 there are infinitely many integers n ≥ 1 with Ω(n) ≤ 2 for which some base-b palindrome m satisfies |n − m| < n^(13/100). Counting form: for every N ≥ N₀, with f = ⌊13N/50⌋ (13 % of 2N), at least c·2^(N−f)·b^(2f)/log x integers n with exactly 2N+1 digits have Ω(n) ≤ 2, all prime factors above x^(1/167), and agree with a palindrome in all digits except possibly the lowest f.

Not vacuous: the exponent and the subtraction are real (no truncated subtraction). The palindrome m is not restricted, but it cannot be degenerate for large n: m = 0 (a palindrome, since `Nat.digits b 0 = []`) would need n < n^0.13, impossible for n ≥ 1. n = m is allowed, and it is not known that this happens, i.e. Ω ≤ 2 for true palindromes is open. Without the condition Ω ≤ 2 the set is trivially infinite; the palindromes near a given n have spacing about n^(1/2), so the distance n^(13/100) is a real restriction: about x^(0.63) of the integers up to x qualify. Infinitude comes from the counting form as in T1.

### Against `B2Cons.AlmostPalB2` (base 2, Ω ≤ 3) and `B2Cons.NearPalB2`
| | base 2 package | here |
|---|---|---|
| base, Ω | b = 2, Ω ≤ 3 | every b ≥ 3, Ω ≤ 2 |
| set | `{n ∣ IsAtMostAlmostPrime 3 n ∧ ∃ m, palindrome m ∧ n / 2^(L/50) = m / 2^(L/50)}.Infinite` | `{n ∣ IsAtMostAlmostPrime 2 n ∧ ∃ m, palindrome m ∧ ∣n − m∣ < n^(13/100)}.Infinite` |
| free digits | lowest 2 % | lowest 13 % (in the counting form `PalExcept b (fN N) n`) |
| counting form | `c 2^(N+f)/N ≤ #...`, true order X/log x | `c 2^(N−f) b^(2f)/log x ≤ #...`: **weaker order** for b ≥ 3 (the true order is b^(N+f)/log x; loss because the core carries digit weights ≤ 1/2, as in T1) |
| distance | `NearPalB2`: for a positive proportion of the palindromes m there is such an n, `∣n − m∣ < 2 m^(1/50)` | infinitely many n, `∣n − m∣ < n^(13/100)`, no factor 2; **no positive-proportion statement** (it would need an upper-bound sieve) |

- The `MainNear` form follows the request (distance form); the digit form is in `MainNearCount`. `PalExcept b 0 n` is "n is a palindrome" (tested).
- f = ⌊13N/50⌋ ≤ (13/100)(2N), so b^f ≤ (b^(2N))^(13/100) ≤ n^(13/100) for n ≥ b^(2N): no constant is lost (`near_of_palExcept` in `Skeleton.lean`, proved).

### Against the paper (S2 1(c), Theorem N)
Weaker: 13/100 in place of every β > (1−κ₂)/2 (0.1280 at b = 3 with 85/167, 0.1241 with t21). The law used in Lean is a thinner set than S2's: the low end has f−1 free digits (digit f−1 is 0), the leading digit is 1, the outermost core digit is 0. This makes all carries between the ends and the core disappear (S2's "carries change the energy by a bounded factor" is not needed) and costs only constants.

## What is not in this package
Base 2. The case Ω ≤ 2 for true palindromes (open). t21 (the sharper sieve) and hence κ = 3/4 and n^(1/8).
