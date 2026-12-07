# Base 2: proposed text for the README

This text was put into the main `README.md` on 2026-12-07 (commit "README: base-2 results and their audit"); the README is the
version that counts. How the code was moved here: `INTEGRATION_BASE2.md`.

## (a) Rows for the table "Results"

The first four rows fit after the Ω ≤ 4 rows ("Stronger form: infinitely many palindromes n with Ω(n) ≤ 4 …"), the last two after the
row on the level 0.2608.

```markdown
| **Base 2, a dichotomy: infinitely many binary palindromes n have at most 3 prime factors, or exactly 4 (with multiplicity), where every prime factor is below n^{0.384} and the product of any two is above n^{0.31}.** It is not known which case occurs infinitely often. Counting form: for N ≥ N₀, at least c·2^N/N of the binary palindromes with 2N + 1 digits coprime to 6 are of this kind, with every prime factor > x^{1/300}, x = 2^{2N+1}. Second form: every prime factor > n^{0.0785}, and Ω(n) ≤ 3, or Ω(n) = 4 and among any three prime factors one is above n^{0.28} | **proved in Lean** (`SmallBases.infinite_palindromes_dichotomy_base2`, `SmallBases.many_palindromes_dichotomy_base2`; second form `SmallBases.infinite_palindromes_dichotomy_large_factors_base2`, `SmallBases.many_palindromes_dichotomy_large_factors_base2`) |
| Ω ≤ 4 with large prime factors in base 2: infinitely many binary palindromes n with Ω(n) ≤ 4 and every prime factor > n^{1/8} (in every base: n^{0.0326}, see above). Counting form: for N ≥ N₀, at least c·2^N/N of the binary palindromes with 2N + 1 digits coprime to 6, with every prime factor ≥ x^{1/8} | proved in Lean (`SmallBases.infinite_palindromes_Omega_le_four_large_factors_base2`, `SmallBases.many_palindromes_Omega_le_four_large_factors_base2`) |
| Almost-palindromes in base 2: infinitely many n with Ω(n) ≤ 3 that agree with a binary palindrome except possibly in their lowest ⌊L/50⌋ bits (L = number of bits of n). Counting form: for N ≥ N₀ and f = ⌊(2N + 1)/50⌋, at least c·2^{N+f}/N such n with 2N + 1 bits, with every prime factor > x^{1/250} | proved in Lean (`SmallBases.infinite_almost_palindromes_Omega_le_three_base2`, `SmallBases.many_almost_palindromes_Omega_le_three_base2`) |
| Ω ≤ 3 near palindromes in base 2: for N ≥ N₀, at least δ·2^N of the 2^N binary palindromes m with 2N + 1 digits have an n with Ω(n) ≤ 3 and \|n − m\| < 2m^{1/50} (δ > 0 is not explicit) | proved in Lean (`SmallBases.near_palindromes_Omega_le_three_base2`) |
| Binary palindromes (counted equally) have level of distribution θ = 157/500 = 0.314 with weights 3^ω (moduli coprime to 6), against 0.2608 in every base | proved in Lean (`SmallBases.level_base2`; for every θ ≤ 0.314 with Mathlib definitions only: `SmallBases.level_elementary_base2`) |
| Prime-square divisors of binary palindromes: for every c₀ > 0 there is η > 0 with Σ A_{p²} ≤ 2^N·x^{−η} over the primes x^{c₀} < p ≤ x^{0.314}, N ≥ N₀ (in every base: up to x^{0.2499} with the saving log³x) | proved in Lean (`SmallBases.squares_base2`) |
```

## (b) Section for the README (after "Ω ≤ 3 in bases 3 and 4")

````markdown
### Base 2

Ω ≤ 3 is open in base 2. What is proved is a level of distribution 0.314 for the binary palindromes (`lean/B2Level/`) and its
consequences (`lean/B2Cons/`). The public statements are in `lean/SmallBases/Base2.lean`. The main one:

```lean
theorem infinite_palindromes_dichotomy_base2 :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧
      (Nat.IsAtMostAlmostPrime 3 n ∨
        (Nat.IsAlmostPrime 4 n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) < (n : ℝ) ^ ((48 : ℝ) / 125)) ∧
          ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 2 d → (n : ℝ) ^ ((31 : ℝ) / 100) < (d : ℝ)))}.Infinite
```

So there are infinitely many binary palindromes with at most three prime factors, or with exactly four of balanced sizes. The theorem
does not say which. Ω ≤ 3 itself is proved for integers that are almost palindromes: binary palindromes except possibly in their lowest
2 % of bits.

*The level.* The differences of type classes of bases 3 and 4 are used again, with polynomials of degree 10 and a ladder of charges for
the carries (119 states, 143 levels, checked by the Lean kernel). The points where the exponential sum is large are bounded by a fourth
moment, so no block in the sense above and no second law near the origin is needed. The palindromes are counted equally, without digit
weights.

*The consequences.* The dichotomy is Greaves' weighted sieve as in the Ω ≤ 3 proof, with a condition on the divisors of n in place of
the size of n. Ω ≤ 4 with large factors and the second dichotomy use the linear sieve. For almost-palindromes the free bits carry
Fejér weights, which raises the level to 0.34.

*Why not Ω ≤ 3.* The sieve of the Ω ≤ 3 proofs works at the level 0.34. The level 0.314 comes from bounds for the absolute values of the
exponential sums at the fractions h/q, and such bounds cannot give a level above 0.3323 if they also hold for slightly shifted
fractions. This is so for every choice of nonnegative weights on the binary palindromes. Bounds special to the exact fractions, and
arguments that use the signs of the sums, are not excluded. This analysis was made and checked by AI agents, partly in floating-point
arithmetic. It is not in Lean and has not been read by a human.

The constants c, δ, N₀ are not explicit, and N₀ is astronomically large. GRH is not used. The proofs were found, written and formalised
by AI agents, and the paper versions (`notes/smallbases/paper/r1a_b2_level/`, `r2c_near_miss/`) are unrefereed. What is claimed here is
the Lean proof.
````

The paragraph "Why not Ω ≤ 3" is the form that the audit (`../LEAN_AUDIT_BASE2.md`) confirmed against the referee report of the
project's working notes (not published). An earlier draft of this file said that such bounds stop at the level 0.3257 for equally
counted palindromes and gave 0.3327 for all nonnegative weights; the first is not proved for the actual sums, the second is 0.3323
with the scope stated above.

Other sentences of the README that change:
- Caption of the figure: the results for base 2 are not shown in it (the Ω ≤ 3 cell of base 2 stays open).
- "Remarks" of the section on bases 3 and 4, "Base 2 is not covered, and this method cannot reach it": add "(what it gives is in the next section)".
- "`lake build` overflows its stack for import depth ≥ 22; the library is at depth 21": no longer true since `allowNonModules = true`
  (`INTEGRATION.md`). `SmallBases.Audit.Solution` is now at depth 33 and builds.

## (c) Lines for "Verification", the commands and "Layout"

Verification (state before the audit of this branch):

```markdown
- **Base 2 (`lean/SmallBases/Base2.lean` with `B2Level` and `B2Cons`):** the theorems compile and depend on the three standard axioms
  only (`#print axioms`), with no `sorry` and no `native_decide`. `lake comparator` accepts them against `lean/SmallBases/Audit/Challenge.lean`, which
  states 13 of them with Mathlib definitions only. The kernel replay and the paranoid comparator run have not been done for them yet.
```

Commands: no new one. `lake build` (default targets) and `lake build SmallBases` include base 2, `lake env lean scripts/axioms.lean` prints
the axioms of the new theorems. The comparator of the small bases also covers base 2:

```bash
lake build SmallBases && lake comparator --config SmallBases/Audit/comparator.json --paranoid
```

`lean/scripts/smallbases/check.sh` does the build, the axiom check and the source scan for all small-base libraries.

Layout:

```
  B2Level/                   base 2: the level of distribution 0.314, with its integer certificate (Cert.lean, Cert/)
  B2Cons/                    base 2: squares of primes, the dichotomy, Ω ≤ 4 with large factors, almost-palindromes
```

and in the line for `SmallBases/`: "the Ω ≤ 3 theorems for b = 3, b = 4 and every b ≥ 3, the base-2 theorems, and the side results (public statements)".

## (d) Counts

| Library | Modules | Lines | Remark |
|---|---|---|---|
| `B2Level` | 60 | 7519 | 3778 of them generated or certificate data (`Cert.lean`, `Cert/`, `Items/AP*`) |
| `B2Cons` | 41 | 7381 | |
| `SmallBases/Base2.lean` | 1 | 227 | `Audit/Challenge.lean` and `Audit/Solution.lean` grow by 144 lines each |

Build time of `B2Level` and `B2Cons` from source, given the other libraries: about 4 minutes on 12 cores.
