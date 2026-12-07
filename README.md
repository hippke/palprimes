# palprimes

The aim of the project is to prove that **there are infinitely many palindromic primes in every
base b ≥ 2**.

## What is a palprime?

A *palindrome* is a number that reads the same forwards and backwards, like 121 or 7337.
A *prime* is a number greater than 1 that can only be divided evenly by 1 and by itself, like 2, 3, 5,
7, 11 or 13. A *palindromic prime*, or *palprime* for short, is a number that is both.

- The first palprimes are 2, 3, 5, 7, 11, 101, 131, 151, 181, 191, 313, 353, 373, 383, …
- 13 is a prime but not a palindrome (backwards it reads 31).
- 12321 is a palindrome but not a prime (it is 111 × 111).
- Apart from 11, every palprime has an odd number of digits. Every palindrome with an even number of
  digits, such as 1221 or 345543, is divisible by 11.

The same idea works in any base. In base 2 (binary), numbers are written with the digits 0 and 1:

- 5 is 101 in binary, 7 is 111, 17 is 10001 and 31 is 11111, so all four are binary palprimes.
- 11 is 1011 in binary, which is not a palindrome, so 11 is a palprime in base 10 but not in base 2.

Palprimes become rarer as the numbers grow. Whether they go on forever is still an open question
in every base.

This repository collects the results on the way there, with machine-checked proofs in Lean 4 where
available.

## Results

![Status of "infinitely many base-b palindromes with Ω ≤ k" for b = 2 to 5 and k = 1 to 6](figures/omega_vs_base.svg)

Status of the statement "infinitely many palindromes in base b with at most k prime factors (Ω ≤ k)". Green: known before
this project (Tuxanidy and Panario, Ω ≤ 6). Blue: proved here in Lean and kernel-audited (what has been checked is listed under Verification).
Ω ≤ 3 holds in every base b ≥ 3; the column b = 5 stands for all larger bases. Orange: open; "conditional" marks results that
rest on unproved hypotheses. The figure is about true palindromes; the Ω ≤ 2 results for κ-palindromes (part of the digits mirrored) and near palindromes are not shown.

| Result | Status |
|---|---|
| Infinitely many palindromic primes in every base | open (the goal; `Palprimes.PalprimesInfinite b` in `lean/Palprimes/Statements.lean`) |
| **Infinitely many palindromes with at most 3 prime factors (with multiplicity) in every base b ≥ 3** | **proved in Lean** (`SmallBases.infinite_palindromes_Omega_le_three`; the parts are `SmallBases.infinite_palindromes_Omega_le_three_base3`, `SmallBases.infinite_palindromes_Omega_le_three_base4` and, for b ≥ 5, `Omega3.infinite_palindromes_Omega_le_three`) |
| Stronger form in base 3: infinitely many palindromes n with Ω(n) ≤ 3 and every prime factor > n^{1/250}. Among the palindromes with 2N + 1 digits coprime to 6, at least c·(5/2)^N/N are of this kind, with every prime factor > x^{1/250}, x = 3^{2N+1}, for N ≥ N₀ (c > 0 and N₀ are not explicit) | proved in Lean (`SmallBases.infinite_palindromes_Omega_le_three_large_factors_base3`, `SmallBases.many_palindromes_Omega_le_three_base3`) |
| Stronger form in base 4: the same with palindromes coprime to 60, at least c·(10/3)^N/N of them, x = 4^{2N+1} | proved in Lean (`SmallBases.infinite_palindromes_Omega_le_three_large_factors_base4`, `SmallBases.many_palindromes_Omega_le_three_base4`) |
| Stronger form: infinitely many palindromes n with Ω(n) ≤ 3 and every prime factor > n^{1/250} in every base b ≥ 5. Among the palindromes with 2N + 1 digits coprime to b³ − b, at least c·3^N/log x, x = b^{2N+1}, are of this kind | proved in Lean (`Omega3.infinite_palindromes_Omega_le_three_large_factors`, `Omega3.many_palindromes_Omega_le_three`) |
| Level of distribution of the digit-weighted palindromes in base 3 (digit weights 3/10, 2/5, 3/10; not the palindromes counted equally): every θ < 0.34005 with weights 3^ω, over all moduli coprime to 6, error exp(−c√log x). General form: a majorant block of any degree with rate ρ gives every θ < 1/2 with 2θ < ρ | proved in Lean (`SmallBases.level_base3`, `SmallBases.level_of_block_base3`) |
| Level of distribution of the digit-weighted palindromes in base 4 (digit weights 1/5, 3/10, 3/10, 1/5): every θ < 0.3435 with weights 3^ω, over all moduli coprime to 60, error exp(−c√log x) | proved in Lean (`SmallBases.level_base4`) |
| Prime-square divisors of the same digit-weighted palindromes: Σ A_{p²} ≤ x^{−η} over the primes x^{c₀} < p ≤ x^{c₁}, for all 0 < c₀ < c₁ with c₁ < 0.34005 (base 3) or c₁ < 0.3435 (base 4), where A_{p²} is the total weight of the palindromes divisible by p² and η > 0 depends on c₀, c₁ | proved in Lean (`SmallBases.squares_base3`, `SmallBases.squares_base4`) |
| Majorant blocks for the exponential sums of the digit-weighted palindromes: base 3, degree 8, rate 0.6739 (length K ≥ 10^294, 200 ∣ K) and degree 14, rate 0.6801 (K ≥ 10^556, 400 ∣ K); base 4, degree 6, rate 0.687 at exponent 0.999 (K ≥ 10^235, 120000 ∣ K), where Σ u_k(4^k + 4^{2N−k}) = 0 with all \|u_k\| ≤ 12 forces u = 0 (no carries) | proved in Lean (`B3Block.main`, `B3High.main`, `B4Block.main`) |
| **Base 2, a dichotomy: infinitely many binary palindromes n have at most 3 prime factors, or exactly 4 (with multiplicity), where every prime factor is below n^{0.384} and the product of any two is above n^{0.31}.** It is not known which case occurs infinitely often. Counting form: for N ≥ N₀, at least c·2^N/N of the binary palindromes with 2N + 1 digits coprime to 6 are of this kind, with every prime factor > x^{1/300}, x = 2^{2N+1}. Second form: every prime factor > n^{0.0785}, and Ω(n) ≤ 3, or Ω(n) = 4 and among any three prime factors one is above n^{0.28} | **proved in Lean** (`SmallBases.infinite_palindromes_dichotomy_base2`, `SmallBases.many_palindromes_dichotomy_base2`; second form `SmallBases.infinite_palindromes_dichotomy_large_factors_base2`, `SmallBases.many_palindromes_dichotomy_large_factors_base2`) |
| Ω ≤ 4 with large prime factors in base 2: infinitely many binary palindromes n with Ω(n) ≤ 4 and every prime factor > n^{1/8} (in every base: n^{0.0326}, see below). Counting form: for N ≥ N₀, at least c·2^N/N of the binary palindromes with 2N + 1 digits coprime to 6, with every prime factor ≥ x^{1/8} | proved in Lean (`SmallBases.infinite_palindromes_Omega_le_four_large_factors_base2`, `SmallBases.many_palindromes_Omega_le_four_large_factors_base2`) |
| Almost-palindromes in base 2: infinitely many n with Ω(n) ≤ 3 that agree with a binary palindrome except possibly in their lowest ⌊L/50⌋ bits (L = number of bits of n). Counting form: for N ≥ N₀ and f = ⌊(2N + 1)/50⌋, at least c·2^{N+f}/N such n with 2N + 1 bits, with every prime factor > x^{1/250} | proved in Lean (`SmallBases.infinite_almost_palindromes_Omega_le_three_base2`, `SmallBases.many_almost_palindromes_Omega_le_three_base2`) |
| Ω ≤ 3 near palindromes in base 2: for N ≥ N₀, at least δ·2^N of the 2^N binary palindromes m with 2N + 1 digits have an n with Ω(n) ≤ 3 and \|n − m\| < 2m^{1/50} (δ > 0 is not explicit) | proved in Lean (`SmallBases.near_palindromes_Omega_le_three_base2`) |
| **Infinitely many κ-palindromes with at most 2 prime factors (with multiplicity) in every base b ≥ 3, for κ = 7/10: integers whose last ⌊7L/20⌋ digits mirror their first ⌊7L/20⌋ digits (L = number of digits)** | **proved in Lean** (`kappa_palindromes_omega_le_two`, `KappaOmega2.infinite_kappaPal_Omega_le_two`) |
| Counting form: among the integers with 2N + 1 digits coprime to b³ − b whose first m = ⌊7(2N + 1)/20⌋ digits mirror the last ones, at least c·2^m·W/log x, W = b^{2N+1−2m}, x = b^{2N+1}, have Ω ≤ 2 and every prime factor > x^{1/100} | proved in Lean (`kappa_palindromes_omega_le_two_count`, `KappaOmega2.many_kappaPal_Omega_le_two`) |
| **Infinitely many κ-palindromes with at most 2 prime factors (with multiplicity) in every base b ≥ 3, for κ = 37/50: integers whose last ⌊37L/100⌋ digits mirror their first ⌊37L/100⌋ digits (L = number of digits)** | **proved in Lean** (`kappa_palindromes_37_50_omega_le_two`, `KappaP.infinite_kappaPal_Omega_le_two`, `SmallBases.infinite_kappa_palindromes_Omega_le_two`) |
| Counting form: for N ≥ N₀, among the integers with 2N + 1 digits coprime to b³ − b whose first m = ⌊37(2N + 1)/100⌋ digits mirror the last ones, at least c·2^m·W/log x, W = b^{2N+1−2m}, x = b^{2N+1}, have Ω ≤ 2 and every prime factor > x^{1/167} (c > 0 and N₀ depend on b and are not explicit; not the expected order, and the κ = 7/10 form has x^{1/100}) | proved in Lean (`kappa_palindromes_37_50_omega_le_two_count`, `KappaP.many_kappaPal_Omega_le_two`, `SmallBases.many_kappa_palindromes_Omega_le_two`) |
| **Ω ≤ 2 near palindromes in every base b ≥ 3: infinitely many n with at most 2 prime factors (with multiplicity) and \|n − m\| < n^{13/100} for some base-b palindrome m** | **proved in Lean** (`near_palindromes_omega_le_two`, `KappaP.infinite_nearPal_Omega_le_two`, `SmallBases.infinite_near_palindromes_Omega_le_two`) |
| Counting form: for N ≥ N₀ and f = ⌊13N/50⌋, at least c·2^{N−f}·b^{2f}/log x integers n with 2N + 1 digits, x = b^{2N+1}, have Ω(n) ≤ 2 and every prime factor > x^{1/167}, and agree with a palindrome except possibly in their lowest f digits (c > 0 and N₀ depend on b and are not explicit; not the expected order) | proved in Lean (`KappaP.many_nearPal_Omega_le_two`, `SmallBases.many_near_palindromes_Omega_le_two`) |
| **Infinitely many palindromes with at most 4 prime factors (with multiplicity) in every base b ≥ 2** | **proved in Lean** (`Palprimes.MT.infinite_palindromes_Omega_le_four`) |
| Stronger form: infinitely many palindromes n with Ω(n) ≤ 4 and every prime factor > n^{0.0326}. Among the palindromes with 2N + 1 digits coprime to b³ − b, at least a proportion c/log x, x = b^{2N+1}, are of this kind (c > 0 depends on b and is not explicit) | proved in Lean (`Palprimes.MT.infinite_palindromes_Omega_le_four_large_factors`, `Palprimes.MT.many_palindromes_Omega_le_four`) |
| Infinitely many palindromes with at most 5 prime factors (with multiplicity) in every base b ≥ 2 | proved in Lean (`Palprimes.infinite_palindromes_Omega_le_five`) |
| Stronger form: infinitely many palindromes n with Ω(n) ≤ 5 and every prime factor ≥ n^{1/20}. Among the palindromes with 2N + 1 digits coprime to b³ − b, at least a proportion 1/(40 log x), x = b^{2N+1}, are of this kind | proved in Lean (`Palprimes.infinite_palindromes_Omega_le_five_large_factors`, `Palprimes.many_palindromes_Omega_le_five`) |
| Palindromes have level of distribution θ = 0.2608 with weights 3^ω (moduli coprime to b³ − b) in every base b ≥ 2 | proved in Lean (`Palprimes.MT.level_piStar_theta`, from L¹ majorants; the elementary proof of 6/25 is `Palprimes.level_piStar_weighted`) |
| Binary palindromes (counted equally) have level of distribution θ = 157/500 = 0.314 with weights 3^ω (moduli coprime to 6), against 0.2608 in every base | proved in Lean (`SmallBases.level_base2`; for every θ ≤ 0.314 with Mathlib definitions only: `SmallBases.level_elementary_base2`) |
| Prime-square divisors of palindromes: Σ_{x^{1/40} ≤ p ≤ x^{0.2499}} A_{p²} ≤ X/log³x (Proposition W) | proved in Lean (`Palprimes.squares_piStar2`; the range x^{1/20} to x^{23/100} is `Palprimes.squares_piStar`), the paper proof reaches any range up to x^{c}, c < 1/4 (`notes/PROP_W.md`) |
| Prime-square divisors of binary palindromes: for every c₀ > 0 there is η > 0 with Σ A_{p²} ≤ 2^N·x^{−η} over the primes x^{c₀} < p ≤ x^{0.314}, N ≥ N₀ (in every base: up to x^{0.2499} with the saving log³x) | proved in Lean (`SmallBases.squares_base2`) |
| Level of distribution 1/4 − ε for palindromes in every base, hence Ω ≤ 5 | paper proof (`papers/omega5-every-base`) |
| κ-palindromic primes: for every κ < 9/20 and every base there are infinitely many primes whose last ⌊κL/2⌋ digits mirror their first ⌊κL/2⌋ digits (L = number of digits). For bases that are powers of an odd prime, Harman (Acta Arith. 125, 2006) remarks without written proof that the method of preassigned digits reaches κ < 0.472, so the range 5/12 ≤ κ < 9/20 is new for b = 2 and the other bases | paper proof (`papers/kappa-palindromic-9-20`: `note.pdf`, full proof in `proof.md`) |
| The same on GRH for every κ < 2/3, with an asymptotic count | paper proof on GRH (`papers/grh-mirrored-primes`) |
| Function-field analogue: palindromic irreducible polynomials over F_q with coefficients in a restricted set S, asymptotic count for α_S < q^{−3/4} | paper proof (`papers/function-field`) |
| Almost primes with digits 0 and 1 in base r ≥ 3: level of distribution (#W)^{1/2−ε} (new for r ≥ 5), hence ≫ #W/log X such integers with at most k(r) ≤ 2 log₂ r + 1.13 prime factors (Dartyge–Mauduit 2000: k(r) ~ 8r/π), and k(4) = 4 (Dartyge–Mauduit: 5) | paper proof with interval-arithmetic certificates (`papers/digits01-almost-primes`) |
| Exact counts of palprimes in bases 2 to 16 up to 1.8·10¹⁹ | data (`data/palprime_counts.csv`) |

"Proved in Lean" means machine-checked as described under Verification. "Paper proof" means a written
proof that has passed independent audits within the project. These proofs have not been peer reviewed.

The GRH note uses the generalized Riemann hypothesis for Dirichlet L-functions. Levent Alpöge has
released a proof of it as a Lean library ([announcement](https://alpo.ge/remark.pdf)). The Lean and
Mathlib communities [certified the Lean verification of the Riemann hypothesis](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/),
and this project treats GRH as a theorem.

The Ω ≤ 4 theorem, which also covers base 2, as stated in `lean/Palprimes/Omega4/Final.lean`:

```lean
theorem infinite_palindromes_Omega_le_four (b : ℕ) (hb : 2 ≤ b) :
    {n : ℕ | IsPalindrome b n ∧ Nat.IsAtMostAlmostPrime 4 n}.Infinite
```

Here `IsPalindrome b n` means `(Nat.digits b n).reverse = Nat.digits b n`, and Mathlib's
`Nat.IsAtMostAlmostPrime 4 n` means `n ≠ 0 ∧ Ω n ≤ 4`. GRH is not used.

The proof combines Greaves' weighted sieve (Acta Arith. 40 (1982), Theorem 1) with a level of
distribution θ = 0.2608 for palindromes in every base. The level comes from L¹ bounds for the digit
exponential sums (TL¹), obtained from trigonometric majorants: an explicit Fejér family for b ≥ 10,
and computer-found majorants for b = 2 to 9, whose inequalities are checked by the Lean kernel
(`decide +kernel`, no `native_decide`). The other ingredients are Greaves' Lemma 4.2 (the
Rosser–Iwaniec linear sieve asymptotic, `Palprimes/E1/`), the main-term limit and its positivity
(`Palprimes/MainTerm/`), and Proposition W for prime squares up to x^{0.2499}.

The Ω ≤ 5 theorem, in `lean/Palprimes/AlmostPrime/OmegaLeFive.lean`, has a shorter proof (Richert
weights and level 6/25):

```lean
theorem infinite_palindromes_Omega_le_five (b : ℕ) (hb : 2 ≤ b) :
    {n : ℕ | IsPalindrome b n ∧ Nat.IsAtMostAlmostPrime 5 n}.Infinite
```

The stronger forms, in `lean/Palprimes/AlmostPrime/OmegaLeFiveCount.lean`:

```lean
theorem infinite_palindromes_Omega_le_five_large_factors (b : ℕ) (hb : 2 ≤ b) :
    {n : ℕ | IsPalindrome b n ∧ Nat.IsAtMostAlmostPrime 5 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 20) ≤ (p : ℝ)}.Infinite

theorem many_palindromes_Omega_le_five (b : ℕ) (hb : 2 ≤ b) :
    ∃ N₀, ∀ N ≥ N₀,
      1 / 40 * ((#(piStar b N) : ℝ) / Real.log ((b : ℝ) ^ (2 * N + 1))) ≤
        (#((piStar b N).filter (fun n => Nat.IsAtMostAlmostPrime 5 n ∧
          ∀ p ∈ n.primeFactors, ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 20) ≤ (p : ℝ))) : ℝ)
```

`piStar b N` is the set of base-b palindromes with exactly 2N + 1 digits that are coprime to b³ − b.

The Ω ≤ 3 theorem for b ≥ 5, in `lean/Omega3/Final.lean`:

```lean
theorem infinite_palindromes_Omega_le_three (b : ℕ) (hb : 5 ≤ b) :
    {n : ℕ | Palprimes.IsPalindrome b n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite
```

It uses a digit-weighted palindrome sequence with the Fejér digit weight (1, 2, …, m, …, 2, 1)/m², whose majorant
(1 − p) + pF_m needs no computer certificate except in bases 6 and 8, a level of distribution θ = 0.340, Greaves' weighted
sieve of 1986 (Acta Arith. 47) with additive Selberg weights on five bands, and an exact Parseval identity modulo p² for
the prime squares. The proof is split into 49 independently checked items (`lean/Omega3/Items/`), whose statements are
fixed in `lean/Omega3/Statements.lean` and composed in `lean/Omega3/Skeleton.lean`; the blueprint and the corrections
found on the way (among them three misprinted lemmas of Greaves 1986, Lemmas 2, 9 and 10, in cases the proof does not
use) are in `notes/omega3/`. GRH is not used.

### Ω ≤ 3 in bases 3 and 4

The Ω ≤ 3 theorem for every base b ≥ 3, in the library `lean/SmallBases/`:

```lean
theorem infinite_palindromes_Omega_le_three (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | Palprimes.IsPalindrome b n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite
```

For b ≥ 5 it is the theorem above. For b = 3 and b = 4 the sieve is the same one (level 17/50, `lean/Omega3/`), and what is
new is the level of distribution it needs. The one-digit majorants used for b ≥ 5 are replaced by majorants in many digits.

*Blocks.* Let f(t) be the modulus of the digit sum Σ_d g(d)e^{idt} of the weights g. A block of degree H and length K is a
probability law on {−H, …, H}^K whose Fourier transform T is real and satisfies T(x) ≥ f(x₁)⋯f(x_K) everywhere. Put M
independent copies on the digit positions k < N of a palindrome with 2N + 1 digits, and let ν(M) be the probability that
the resulting integers u_k satisfy Σ u_k(b^k + b^{2N−k}) = 0. The block has rate ρ if ν(M) ≤ b^{−ρKM}. The sieve needs
ρ > 2 · 17/50 = 0.68.

*Construction.* Take two independent uniform vectors with the same digit counts (a type class with N_m elements). Their
difference has the transform |S_m|² ≥ 0, with S_m the normalised sum of the characters of the class, and vanishes with
probability only 1/N_m. The block is a fixed mixture of products of such laws over about √K sub-blocks. To see that it lies
above the product of the f(x_j), take a polynomial P with |P|² ≥ f on the unit circle, expand ∏ P(x_j) over the type classes
and split each coefficient by Hölder with an exponent p in [1, 2]: up to a factor polynomial in the sub-block length, a
single class then carries the product. This needs, for every p, a polynomial whose coefficients have a small (weighted) ℓ^p norm. Finitely many
polynomials suffice (five at degree 8, seven at degree 14, three in base 4), and their inequalities are checked in Lean. The
gain vanishes at the origin, where a second explicit law takes over. Closing the gap between the two makes K astronomically
large.

*Carries.* In base 3 there are nonzero relations Σ u_k(3^k + 3^{2N−k}) = 0, for example with the digits (3, −7, −7, 3), and
they lower the rate. They are the runs of a finite automaton. At degree 8 (`lean/B3Block/`) a flat charge on the large digits
pays for them and the rate is 0.6739, which is not enough for the sieve. At degree 14 (`lean/B3High/`, 19 states) each type
class pays its own certified growth rate, and a ladder of 350 AM–GM bounds shows that the classes with a large charge are too
rare to matter. This gives the rate 0.6801. In base 4 (`lean/B4Block/`) coefficients of size at most 12 have no relation
at all, so the degree-6 block has no carry loss, and its rate is 0.687.

*From a block to Ω ≤ 3* (`lean/B3Level/`, `lean/B4Level/`). A block majorises the exponential sum of the weighted palindromes
raised to a power slightly below 1. Averaging it over fractions with denominators up to x^θ, 2θ < ρ, and bounding the large
values by a fourth moment gives the L¹ bound behind the level of distribution θ (Theorem A of the notes). The squares of primes
follow from the same majorant and the Parseval identity modulo p². The weighted sieve was already in Lean for the b ≥ 5 theorem.
The last step removes the weights by bounding each by its maximum, (2/5)^{N+1} or (3/10)^{N+1}, which is why the counting forms have
(5/2)^N and (10/3)^N instead of the order 3^N or 4^N of the number of palindromes.

The six libraries have about 24.6k lines in 230 modules: `B3Block` 8.0k, `B3High` 6.0k, `B3Level` 3.9k, `B4Block` 3.1k,
`B4Level` 3.2k and `SmallBases` 0.5k.

Remarks:

- The constants c and N₀ are not explicit, and the proofs only take effect for palindromes with an astronomically large
  number of digits: the block lengths are at least 10^556 in base 3 and 10^235 in base 4. This does not affect "infinitely many",
  but the theorems say nothing about palindromes of a size that can be computed.
- Base 2 is not covered, and this method cannot reach it. The zeroth Fourier coefficient of a block is at least the K-th power of
  the mean of f. With independent digit weights in base 2 that mean is smallest for equal weights, where it is the mean
  2/π of |cos(t/2)|. So the rate of any block, of any degree, is at most log₂(π/2) = 0.6515, and the level stays below 0.326,
  short of the 0.34 of the sieve.
- The paper proofs behind the formalisation were written and checked by AI agents and have not been read by a human. What is
  claimed here is the Lean proof.

Statements, proof structure and the paper proofs are in `notes/smallbases/`. GRH is not used.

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

### Ω ≤ 2 for κ-palindromes

The Ω ≤ 2 theorem for κ-palindromes, in `lean/KappaOmega2/FinalK.lean`:

```lean
theorem kappa_palindromes_omega_le_two (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (∀ i < 7 * (Nat.digits b n).length / 20,
        (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
      n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 2}.Infinite
```

The condition says that the outer 7/10 of the digits are mirrored, as in a palindrome, while the middle 3/10 are free.
For primes the known range is κ < 9/20 (κ < 2/3 on GRH, see the table), so this theorem goes beyond the prime range in
the number of mirrored digits, at the cost of a second prime factor. Its proof is a port of the Ω ≤ 3 proof:
Greaves' weighted sieve of 1986 with two prime factors (R = 2) at level θ = 103/200, above the threshold 0.5114 that
this sieve needs, the Fejér digit weight on the mirrored block in odd bases and a product weight in even bases, two
lemmas showing that the mirrored block and the free middle block do not resonate (`lean/KappaOmega2/LemmaR.lean`,
including an exact fourth moment), and the Parseval identity modulo p² for the prime squares. The κ items
(`Items/LK*`, `Items/QK*`) are new, while the sieve and main-term items are copies of the Ω ≤ 3 items, most of them
unchanged apart from the namespace, so the libraries `Omega3` and `KappaOmega2` overlap. Plan, status and the sieve port are in `notes/kappa2/`. GRH is not used, and base 2 is not
covered.

### Ω ≤ 2 with more mirrored digits, and near palindromes

The library `lean/KappaP/` raises the share of mirrored digits from 7/10 to 37/50 and adds a theorem on integers near palindromes. The public
statements are in `lean/SmallBases/OmegaTwo.lean`:

```lean
theorem infinite_kappa_palindromes_Omega_le_two (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (∀ i < 37 * (Nat.digits b n).length / 100,
        (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
      Nat.IsAtMostAlmostPrime 2 n}.Infinite

theorem infinite_near_palindromes_Omega_le_two (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | Nat.IsAtMostAlmostPrime 2 n ∧ ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧
      |(n : ℝ) - m| < (n : ℝ) ^ ((13 : ℝ) / 100)}.Infinite
```

Both come from one argument. The sieve of the Ω ≤ 3 proof (Greaves 1986, with the same weights and certificates) also gives two prime
factors, at the level 85/167 = 0.509 (`lean/KappaP/R2Sieve.lean`). The level comes from the majorant blocks of the Ω ≤ 3 theorems in
bases 3 and 4, and from the Fejér majorant for b ≥ 5. For the first theorem the outer digits are mirrored and the middle ones are free. For the second
the middle digits form a palindrome and the two ends are free. The proof is split into 64 items.

Remarks:

- The theorems are about integers that are only partly palindromes, or near palindromes. Ω ≤ 2 for palindromes themselves is open in every base.
- The κ = 37/50 theorem contains the κ = 7/10 theorem, but its counting form does not contain that of κ = 7/10, where the prime factors are above x^{1/100}
  instead of x^{1/167}. Both counting forms are for odd numbers of digits only, and their lower bounds are smaller than the expected order by a power
  of x, as for κ = 7/10.
- The theorem on near palindromes does not say that a positive proportion of the palindromes has such an n nearby, as the base-2 theorem on Ω ≤ 3
  near palindromes does.
- The constants c and N₀ are not explicit. Base 2 is not covered. GRH is not used.

The proofs were found, written and formalised by AI agents, and the paper versions (excerpts in `notes/kappap/paper/`) are unrefereed. What is
claimed here is the Lean proof. Guide and statement review: `notes/kappap/`.

## Verification

The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. It has no
`sorry`, no `native_decide` and no custom axioms. It passed the following checks (`notes/LEAN_AUDIT.md`):

- **Kernel replay:** `leanchecker` on every module, and `leanchecker --fresh Palprimes.Omega4.Final`
  (the whole closure, Mathlib included, replayed from an empty environment).
- **Comparator:** `lake comparator --paranoid` against `lean/Audit/Challenge.lean`, which states the
  seven theorems (Ω ≤ 5 and Ω ≤ 4, each with its counting and large-factor forms, and the level of
  distribution) with Mathlib definitions only. Five kernels accept all seven: Lean, Lean paranoid,
  nanoda, lean4lean and con-leche. con-ron accepts the Ω ≤ 5 theorems but runs out of memory (over
  40 GB) on four `decide +kernel` certificates of the Ω ≤ 4 proof, comparisons of powers with up to
  about 45 million bits, so it gives no verdict on the Ω ≤ 4 theorems.
- **Ω ≤ 3 (`lean/Omega3/`, `notes/LEAN_AUDIT_OMEGA3.md`):** `leanchecker` on all 131 modules and
  `leanchecker --fresh Omega3.Final`; `lake comparator` against `lean/Omega3/Audit/Challenge.lean` (main theorem,
  counting form and large-factor form with Mathlib definitions only), and all six kernels accept the export: Lean,
  Lean paranoid, nanoda, lean4lean, con-leche and con-ron.
- **Ω ≤ 2 for κ-palindromes (`lean/KappaOmega2/`, `notes/LEAN_AUDIT_KAPPA2.md`):** `leanchecker` on all 125 modules and
  `leanchecker --fresh KappaOmega2.FinalK`; `lake comparator` against `lean/KappaOmega2/Audit/Challenge.lean` (main
  theorem and counting form with Mathlib definitions only), and all six kernels accept the export.
- **Ω ≤ 3 in bases 3 and 4 (`lean/SmallBases/` with `B3Block`, `B3High`, `B3Level`, `B4Block`, `B4Level`;
  `notes/LEAN_AUDIT_SMALLBASES.md`):** `leanchecker` and `leanchecker-paranoid` on all 230 modules of the six libraries and
  `leanchecker --fresh SmallBases.Final`; `lake comparator --paranoid` against `lean/SmallBases/Audit/Challenge.lean` (main
  theorem, counting form and large-factor form in base 3, in base 4 and in every base b ≥ 3, with Mathlib definitions only),
  and all six kernels accept the export: Lean, Lean paranoid, nanoda, lean4lean, con-leche and con-ron. The side results
  (blocks, levels of distribution, squares of primes) are not in the comparator challenge: they are covered by `leanchecker`
  and the axiom check, and their statements use definitions of the libraries.
- **Base 2 (`lean/SmallBases/Base2.lean` with `B2Level` and `B2Cons`; `notes/LEAN_AUDIT_BASE2.md`):** `leanchecker` and
  `leanchecker-paranoid` on all 108 modules of `B2Level`, `B2Cons` and `SmallBases`, and `leanchecker --fresh SmallBases.Final`;
  `lake comparator --paranoid` against `lean/SmallBases/Audit/Challenge.lean`, which now has 22 theorems, 13 of them for base 2, with Mathlib
  definitions only, and all six kernels accept the export. `SmallBases.level_base2` is not in the challenge, but its elementary form is.
- **Ω ≤ 2 for κ = 37/50 and near palindromes (`lean/KappaP/`; `notes/LEAN_AUDIT_KAPPAP.md`):** `leanchecker` and `leanchecker-paranoid` on all 70
  modules and `leanchecker --fresh KappaP.Final`; `lake comparator --paranoid` against the statements of `lean/KappaP/Audit/Challenge.lean` (the two theorems,
  their counting forms, and the κ = 7/10 theorem as a consequence, with Mathlib definitions only), and all six kernels accept the export. These runs were made
  on the separate package before it was moved here. On this repository the library and everything it imports except Mathlib were rebuilt, and `leanchecker` and the
  comparator with Lean's default kernel were run again.

To reproduce, with Lean and Mathlib v4.37.0-rc1:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/axioms.lean
lake build Audit && lake comparator --config Audit/comparator.json --paranoid
lake build Omega3 Omega3.Audit.Challenge Omega3.Audit.Solution && lake comparator --config Omega3/Audit/comparator.json --paranoid
lake build KappaOmega2 && lake comparator --config KappaOmega2/Audit/comparator.json --paranoid
lake build SmallBases && lake comparator --config SmallBases/Audit/comparator.json --paranoid  # bases 2, 3 and 4
lake build KappaP && lake comparator --config KappaP/Audit/comparator.json --paranoid  # Ω ≤ 2, κ = 37/50 and near palindromes
```

The Ω ≤ 4 proof is large (about 39k lines in total, 244 modules). The kernel check of the base-2 and
base-3 majorant certificates (`Palprimes/Major2D/`) takes about 1.5 hours on one core, and the
comparator about 3 hours for its first kernel (Lean paranoid). Build `Palprimes/Major2D/` with few
parallel jobs, since a certificate module can need up to about 12 GB of memory.

Run `leanchecker` with explicit module names only, for example
`lake env leanchecker Palprimes.AlmostPrime.OmegaLeFive`. Without a module name it checks all
modules in parallel, each loading Mathlib, and needs a lot of memory.

## Layout

```
lean/                    Lean 4 project (libraries Palprimes, about 39k lines, Omega3, about 36k lines, KappaOmega2,
                         about 35k lines, the six libraries of the Ω ≤ 3 theorem in bases 3 and 4, about 25k lines,
                         the two libraries of the base-2 results, about 15k lines, and KappaP, about 11k lines)
  Palprimes/Defs.lean        palindromes, Π*_b, exponential-sum notation
  Palprimes/Statements.lean  target statements (definitions only)
  Palprimes/Digits/          digit API, Lemma 3 (injectivity), counting Π*_b
  Palprimes/ExpSum/          collision counts, large sieve, Farey sums, Col's bound
  Palprimes/Level/           divisor bound, level of distribution
  Palprimes/Squares/         Proposition W
  Palprimes/Sieve/           Mertens and Selberg (vendored from PNT+), weighted sieve, certificate
  Palprimes/AlmostPrime/     the Ω ≤ 5 theorems (existence, count, large prime factors)
  Palprimes/Greaves/         Greaves 1982: Brun's identity for the weighted Rosser sum, Lemmas 3.1-3.3
  Palprimes/E1/              Greaves' Lemma 4.2 (Rosser-Iwaniec linear sieve asymptotic)
  Palprimes/MainTerm/        Greaves' main term, its limit and positivity
  Palprimes/TL1/             block majorants, TL¹ criterion, level of distribution θ = 0.2608
  Palprimes/Major/           TL¹ for b ≥ 10 (Fejér family)
  Palprimes/Major1D/         TL¹ for b = 4 to 9 (kernel-checked 1D majorants, generated data)
  Palprimes/Major2D/         TL¹ for b = 2, 3 (kernel-checked 2D block majorants, generated data)
  Palprimes/Omega4/          the Ω ≤ 4 theorem (assembly) and its corollaries
  Audit/                     comparator challenge and solution
  Omega3/                    the Ω ≤ 3 theorem for b ≥ 5: definitions, frozen item statements, skeleton, 49 item proofs
                             (Items/, with a proof plan per hard item), final theorems, comparator challenge (Audit/)
  KappaOmega2/               the Ω ≤ 2 theorem for κ-palindromes (κ = 7/10, b ≥ 3): port of Omega3 to R = 2, κ items
                             (Items/LK*, Items/QK*), Lemmas R and E (LemmaR.lean), final theorems (FinalK.lean),
                             comparator challenge (Audit/)
  SmallBases/                the Ω ≤ 3 theorems for b = 3, b = 4 and every b ≥ 3, the base-2 theorems (Base2.lean), the Ω ≤ 2 theorems of
                             KappaP (OmegaTwo.lean), and the side results (public statements)
  B3Block/                   base 3: the block theorem at degree 8 (rate 0.6739), and the parts shared by the other blocks
  B3High/                    base 3: the block theorem at degree 14 (rate 0.6801), with its integer certificate (Cert.lean)
  B3Level/                   base 3: from a block to the level of distribution, squares of primes and Ω ≤ 3
  B4Block/                   base 4: the block theorem at degree 6 (rate 0.687), no carries
  B4Level/                   base 4: from the block to the level of distribution, squares of primes and Ω ≤ 3
  B2Level/                   base 2: the level of distribution 0.314, with its integer certificate (Cert.lean, Cert/)
  B2Cons/                    base 2: squares of primes, the dichotomies, Ω ≤ 4 with large factors, almost-palindromes
  KappaP/                    Ω ≤ 2 for κ-palindromes (κ = 37/50) and near palindromes, b ≥ 3: sieve at level 85/167 (R2Sieve.lean), 64 items
                             (Items/), final theorems, comparator challenge (Audit/)
  scripts/                   certificate generators (omega4/: the Ω ≤ 4 majorants; omega3/: band and h-table data,
                             statement sanity checks; kappa2/: sanity checks of the κ items and the
                             M12 restriction of the sieve port), axiom check
papers/                  paper drafts (TeX and PDF, or Markdown)
  omega5-every-base/         Palindromes with at most five prime factors in every base
  kappa-palindromic-9-20/    κ-palindromic primes for κ < 9/20 (Heath-Brown–Iwaniec method)
  grh-mirrored-primes/       Primes with mirrored digits on GRH (κ < 2/3)
  function-field/            Palindromic irreducible polynomials with restricted coefficients
  digits01-almost-primes/    Almost primes with digits 0 and 1 in every base (Dartyge–Mauduit problem)
notes/                   the mathematics behind the Lean proof: proofs, sieve route, plan, audit (omega3/: blueprint,
                         notes and statement corrections of the Ω ≤ 3 proof; kappa2/: plan, status and sieve port of the
                         κ-palindrome proof; smallbases/: guide to the Ω ≤ 3 proof in bases 3 and 4, with the paper proofs; kappap/: guide to
                         the Ω ≤ 2 proof for κ = 37/50 and near palindromes)
figures/                 status figure (Ω ≤ k against the base)
data/                    exact palprime counts (base, digits, palindromes, palprimes)
numerics/                Python checks used to design the sieve and audit Proposition W,
                         and the C programs that produced the counts
```

`lean/Palprimes/Sieve/Certificate.lean` is generated. To regenerate it, run
`python3 scripts/gen_cert.py && python3 scripts/gen_lean.py` in `lean/`. The majorant certificates of
`Palprimes/Major1D/` and `Palprimes/Major2D/` are generated by `lean/scripts/omega4/regen.sh`
(details in `lean/scripts/omega4/README.md`); the output is identical byte for byte.

## Credits and license

The Mertens and Selberg sieve files are adapted from
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) (see `NOTICE`).
The palindrome results build on Tuxanidy and Panario (arXiv 2307.16637).

Licensed under the Apache License 2.0 (`LICENSE`).
