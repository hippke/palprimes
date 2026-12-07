# Ω ≤ 3 in bases 3 and 4: guide

Infinitely many palindromes have at most three prime factors (with multiplicity) in base 3 and in base 4. With the theorem for
b ≥ 5 (`lean/Omega3/`) this covers every base b ≥ 3. Base 2 is open. Everything below is proved in Lean; the audit status is in
the section "Verification" of the main `README.md`.

## Statements

The public theorems are in `lean/SmallBases/` (namespace `SmallBases`). Notation: x = b^{2N+1}; the constants c, η > 0 and N₀ are
not explicit.

| Theorem | Statement |
|---|---|
| `infinite_palindromes_Omega_le_three` | for every b ≥ 3, infinitely many base-b palindromes n have Ω(n) ≤ 3 |
| `infinite_palindromes_Omega_le_three_base3`, `..._base4` | the same for b = 3 and b = 4, with the palindrome written as `(Nat.digits b n).reverse = Nat.digits b n` (Mathlib notions only) |
| `infinite_palindromes_Omega_le_three_large_factors_base3`, `..._base4` | infinitely many palindromes n with Ω(n) ≤ 3 and every prime factor > n^{1/250} |
| `many_palindromes_Omega_le_three_base3` | for N ≥ N₀, at least c·(5/2)^N/N palindromes with 2N + 1 digits in base 3, coprime to 6, have Ω ≤ 3 and every prime factor > x^{1/250} |
| `many_palindromes_Omega_le_three_base4` | the same in base 4, coprime to 60, at least c·(10/3)^N/N |
| `level_base3` | level of distribution of the weighted palindromes, every 0 < θ < 0.34005: for N ≥ N₀, Σ 3^{ω(q)} \|A_q − (7/25)/q\| ≤ exp(−c√log x), over all q ≤ x^θ coprime to 6 |
| `level_base4` | the same for every 0 < θ < 0.3435, over q coprime to 60, with main term A_1/q |
| `squares_base3`, `squares_base4` | for 0 < c₀ < c₁ and c₁ < 0.34005 (base 3) or c₁ < 0.3435 (base 4): Σ A_{p²} ≤ x^{−η} over the primes x^{c₀} < p ≤ x^{c₁}, N ≥ N₀ |
| `level_of_block_base3` | a base-3 block of any degree and any length K ≥ 1 with rate ρ gives the level θ for every 0 < θ < 1/2 with 2θ < ρ |

**The weighted palindromes.** The last five rows are not about palindromes counted equally. A palindrome with 2N + 1 digits that is
coprime to 6 (base 3) or 60 (base 4) has the weight ∏ g(digit k), k = 0, …, N, so each mirrored pair counts once and the middle digit
once. The digit weights g are (3/10, 2/5, 3/10) in base 3 and (1/5, 3/10, 3/10, 1/5) in base 4. A_q is the total weight of the
palindromes divisible by q. In base 3 the total weight A_1 is exactly 7/25 for N ≥ 1. In base 4 it depends on N and is bounded below.

**Blocks.** A block of degree H and length K is a probability law μ on {−H, …, H}^K, symmetric under v → −v, whose transform
T(x) = Σ μ(v) cos(v·x) satisfies T(x) ≥ ∏ f(x_j) for all real x, where f(t) = |Σ_d g(d) e^{idt}|. It has rate ρ if ν(M) ≤ b^{−ρKM}
for all M and N with MK ≤ N. Here ν(M) is the sum of ∏ μ(u^{(m)}) over all M-tuples of vectors whose coordinates, placed on the MK
digit positions next to the centre, satisfy Σ u_k(b^k + b^{2N−k}) = 0. If u = 0 is the only solution, ν(M) = μ(0)^M.

| Theorem | Base | Degree | Rate | Length K | Remark |
|---|---|---|---|---|---|
| `B3Block.main` | 3 | 8 | 0.6739 | K ≥ 10^294, 200 ∣ K | too small for the sieve, which needs more than 0.68 |
| `B3High.main` | 3 | 14 | 0.6801 | K ≥ 10^556, 400 ∣ K | used for Ω ≤ 3 |
| `B4Block.main` | 4 | 6 | 0.687 | K ≥ 10^235, 120000 ∣ K | block for f^{0.999}; the theorem is a conjunction that also contains the block for f (rate 0.688, K ≥ 10^232, 120 ∣ K) and the no-carry lemma |

**No carries in base 4** (`B4Block.NoCarryB4`, part of `B4Block.main`): if all |u_k| ≤ 12 and |w| ≤ 12, then
Σ_{k<N} u_k(4^k + 4^{2N−k}) + w·4^N = 0 only for u = 0, w = 0.

## Structure of the proof

1. **Far part of a block.** Laws of differences of two vectors from one type class (transform |S_m|²), mixed over the type classes
   of about √K sub-blocks. The key inequality expands a product of polynomials P with |P|² ≥ f over the type classes and splits the
   coefficients by Hölder. Base 3: `B3Block/SkelFar.lean`, items `T*`, `S*`; degree 14: `B3High/SkelFar.lean`.
2. **Polynomials.** Majorant and norm inequalities. Degree 8: items `AW*`, `BW*` of `B3Block`. Degree 14: items `AP*` and `D*` of
   `B3High`, with the integer data in `B3High/Cert.lean`, checked by `decide +kernel`. Base 4: items `A2`, `A3`, `B1` to `B3`, `F04`
   of `B4Block`.
3. **Near the origin.** A tile of fixed length (200, 400 or 120), averaged over random partitions. `B3Block/SkelNear.lean`,
   `B3High/SkelNear.lean`, items `N*`.
4. **Carries (base 3).** An automaton for the relations (7 relevant states at degree 8, 19 at degree 14). `B3Block/SkelCarry.lean`,
   `B3High/SkelCarry.lean`, items `C*`; the ladder of charges at degree 14 is `B3High/SkelLad.lean`, items `L01` to `L04`. In base 4
   this step is replaced by the no-carry lemma (`B4Block` item `R01`).
5. **Gluing and size of K.** `B3Block/Skeleton.lean`, `B3High/Skeleton.lean`, `B4Block/Skeleton.lean`, items `K*`.
6. **From a block to the level of distribution (Theorem A).** The block becomes a majorant for a power p < 1 of the exponential sum
   (base 3: T^p ≤ (1 − p) + pT; base 4: the block is already one for f^{0.999}). Averaging it over fractions bounds the small values,
   the fourth moment bounds the large ones. `B3Level` and `B4Level`, items `G*`, `B*`, `C*`, `L*`, `D*`.
7. **Squares of primes.** The same majorant and the exact Parseval identity modulo p² of `Omega3`. Items `Q*`.
8. **Sieve.** Greaves' weighted sieve at level 17/50, from the items of `Omega3`, applied to the weighted palindromes.
   `B3Level/Sieve/`, `B4Level/Sieve/`, items `O*`.

The public statements in `SmallBases` join 1 to 8 with the theorem for b ≥ 5.

The proofs only take effect when the palindromes have at least about as many digits as the block length, which is astronomically
large. Nothing follows for palindromes of a size that can be computed.

## History

- 2026-12-06: start of the search for long blocks in base 3. In the night to 2026-12-07 the mixture of type classes is found and
  the degree-8 block is proved on paper.
- 2026-12-07: paper proofs for degree 14 and for base 4; Lean proofs of the degree-8 block, the level of distribution, the degree-14
  block, the base-3 theorem, the base-4 block and the base-4 theorem, in this order except that the two base-4 packages overlapped
  with base 3.

The construction was found, checked on paper and formalised by AI agents (Claude and Gemini models) under the direction of the owner of
this repository. The paper proofs have not been read by a human. The Lean proof is what is claimed.

## Paper proofs

Working documents of 2026-12-07, kept as a record in `paper/`. They are unrefereed, they quote files that are not published here,
and the Lean proofs supersede them. Only a note was added at the top of each. Some constants differ from the Lean theorems.

| Document | Content | Verifier of its finite facts (Python standard library) |
|---|---|---|
| `paper/r8a_block_theorem_writeup/BLOCK_THEOREM.md` | block theorem in base 3 at degree 8 (rate 0.6735 for K ≥ 10^290; Lean: 0.6739 for K ≥ 10^294) | `python3 -I verify_block_theorem.py` |
| `paper/r10a_block_above_068/REPORT.txt` | degrees 14 and 16 (rates 0.6802 and 0.6824 for K ≥ 10^566; Lean: degree 14 only, 0.6801 for K ≥ 10^556) | `python3 -I verify_h.py cert_H14.json 0.6802`; the degree-16 certificate is not included |
| `paper/r10b_base4_typeclass/REPORT.txt` | base 4, four instances A to D, K ≥ 10^400 (Lean: instance A only, with three polynomials and a slightly smaller rate) | `python3 -I verify_b4.py` (data embedded; `verify_core.py` and `instances.json` are its parts) |

The verifiers check the numerical facts only, not the arguments. Do not run them with `python3 -O`, which switches off `assert`.
