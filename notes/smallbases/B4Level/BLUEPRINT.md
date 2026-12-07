# Blueprint

**Every link is provable as designed.** 20 of 21 items are proved already (ported from base 3), the remaining one (R01) is elementary.

## Route
`MainB4p` (exponent p = 0.999, zero-mass ≤ 4^(-0.687K)) is used **directly** as the majorant:
1. |f|^p ≤ ∏_m Ψ(block m) (G03, B04); average over fractions (B05–B07): diagonal ν(M) = ∑_{W(u)=0} ∏ μ, off-diagonal (number of q | W).
2. `NoCarryB4`, H = 6 ≤ 12: W(u) = 0 only for u = 0, so ν(M) = μ(0)^M **exactly** (R01). This is the whole carry problem in base 4.
3. `MajStmt` → TL1 (C01, C02) → `Omega3.itemL11` (SS), `itemL12` (Lemma K), L01–L03 → level; D03 digit strings = palindromes.
4. Squares: Q01–Q05 with `Omega3.itemQ03`. 5. Sieve: `Item_AbsCountB` at b = 4.

Why not the other routes. (a) `MainB4` (p = 1) with Bernoulli flattening: needs B01, B02, B03, B08 again; `B4Block` has already paid for p < 1 by its Lemma P.
(b) T09 Theorem 2.2 literally: `A1star`, the maximum over m ≤ 4, (ii*), (iii*) are not needed. Since lA = 0 and κ is ours to choose, the fourth moment (m = 2) and any κ small enough suffice;
2θ = 0.68 < 0.687 leaves room. So `MainT22` is not consumed.

## Items (21: E 6, M 15, H 0; about 1800 lines)
| Item | Tag | Content | Twin in B3Level | State |
|---|---|---|---|---|
| **R01** | M (80 lines) | ν(M) = μ(0)^M | none (new) | **open** |
| G01, G03 | E, M | weights; block positions | G01, G03 | proved |
| B04, B05, B06, B07, B09 | M, E, M, M, E | transform of the block product | same | proved |
| C01, C02 | M, M | TL1 | same; θ_w 1/4 → 1/5, constant 60 → 72 | proved |
| L01, L02, L03 | M, M, M | Farey total, regrouping, absorption | same; 12 divisors of 60 | proved |
| D03 | M | digit strings = palindromes | D03 | proved |
| Q01 to Q05 | M, E, M, M, M | squares of primes | same; Q04: Q^(1/8 + 3/40) = Q^(1/5) | proved |
| O01, O02 | E, E | weights; error < main term | same | proved |
Dropped from base 3: G02, B01, B02, B03, B08 (no flattening), D01, D02 (total weight: see below).

## What is specific to base 4
- **Total weight.** In base 3 X = 7/25 exactly. Here coprimality to 60 = 4³ - 4 is: last digit odd (n ≡ e_0 mod 4 for N ≥ 1); 2∑e_k + e_N ≢ 0 mod 3; 2∑(-1)^k e_k + (-1)^N e_N ≢ 0 mod 5. This involves all digits, so X = A_1 depends on N
  (0.3, 0.18, 0.264, ..., limit 4/15). The level is stated with X = `wA N 1`, and X ≥ c > 0 comes from `Omega3.itemL13` (general b ≥ 3, needs g(0), g(1) > 0).
- **Leading digit**: e_0 ≠ 0 follows from e_0 odd. **Middle digit**: any of 0..3 (tested), unlike base 3, where it must be 1.
- **Zeros of G**: G_g(1/2) = 0. Harmless: Lemma K is an upper bound and asks only g(0), g(1) ≥ 0 (positivity is used in L01).
- **Parity**: 4 and 2 never divide n, so the sieve density vanishes at 2, 3, 5 (`rhoB 4`).

## Reuse
Omega3 as it stands at b = 4: L09, L11, L12, L13, Q03; helper lemmas of L08, L10, L14, L15, L17, Q01, Q04; sieve items S01–S15, M01–M13. `B4Level/Sieve/` is
`B3Level/Sieve/` (three files) with only import lines changed: `Item_AbsCountB` is for every b ≥ 2, so **nothing changes for base 4**.
`B4Block`: `main` (its conjuncts `MainB4p`, `NoCarryB4`). `B3Block`: the definition `box`.

## Findings about the sources
1. T09 2.2: τ_0 > 0 is implicit (log τ_0). Not needed on our route.
2. T09's large sieve has constant 1; Omega3's has 6, so C01 has 6(4D² + 8·4^(2j)).
3. R10 6.2's "at most 2/c₀ primes" is replaced by log₂(Hx) as in base 3.
4. T09 (2) has a factor X_w on the right; it is bounded below and is absorbed in c.
5. No error found in the parts used. T09 sections 1, 3 and Propositions 2.4, 2.5 are not used and were not checked.
