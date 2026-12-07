# Blueprint

**Nothing in the sources turned out to be unprovable.** Theorem A holds for a block of any degree H given only by `BlockHyp` (constant 1, K ≥ 1). Two steps take a different formal
route (findings 1 and 2). Stages complete: all four (definitions and targets, level, squares, Ω ≤ 3 and Level8). `skeleton : AllItems → Ext → targets`, `level8`, `sieve8Input` compile with standard
axioms; `Ext` (proved inputs from Omega3 and item 0232) and `block8` are proved in `FinalExt.lean`, which compiles too.

## How the proof goes
1. **Block → majorant** (G, B; `SkelBlock.lean`). `MajStmt H p ψ C`: for every N there is P ≥ |f|^p whose average over fractions with denominators in any set Qs is ≤ (∑q)·C 3^(-ψN) + (max q)·(number of q dividing
   a nonzero |w| ≤ Hx). From here on the block is never mentioned again.
2. **Majorant → TL1** (C01, C02): Omega3's item L10 with P in place of the one-digit majorant; large values by `Omega3.itemL09`.
3. **TL1 → level**: `Omega3.itemL11` (Lemma SS), `itemL12` (Lemma K), then L01 (Farey total, = L15 with the true saving), L02 (regrouping, = L14 for all q), L03; D01–D03 translate digit strings to palindromes.
4. **Squares** (Q01–Q05): r9b 1.3 with Omega3's exact Parseval modulo p² (`itemQ03`).
5. **Ω ≤ 3** (O01, O02): `L0232.Item_AbsCountB` at b = 3.

## Items (27: 8 E, 19 M, 0 H; about 2150 lines)
| Item | Tag | Lines | What | Model in Omega3/Items |
|---|---|---|---|---|
| G01 | E | 35 | facts about the weights, m₄ ≤ 3^(-5/4) | |
| G02 | E | 30 | ‖G(t)‖ = f(2πt) | |
| G03 | M | 80 | ‖f‖ ≤ product of f over block positions | L10 |
| B01 | M | 80 | μ(0) > 0 | |
| B02 | M | 60 | flattened law: a law, transform ≥ F^p | L02 |
| B03 | E | 35 | ν of the flattened law | |
| B04 | M | 60 | product of cosine sums | |
| B05 | E | 40 | orthogonality | L08 |
| B06 | M | 60 | \|W\| ≤ Hx | L08 |
| B07 | M | 110 | average over fractions (TRANSFER 2.1) | L08 |
| B08 | E | 25 | choice of p (already proved) | |
| B09 | E | 25 | floor of N/K | |
| C01 | M | 110 | one dyadic block of moduli | L10 |
| C02 | M | 220 | TL1 | L10 (copy) |
| L01 | M | 240 | Farey total ≤ exp(-c√log x) | L15 (copy) |
| L02 | M | 110 | regrouping, all q | L14 (copy) |
| L03 | M | 70 | absorb (1 + log x)³ | |
| D01 | M | 60 | (n,24) = 1 iff e₀ ≠ 0, e_N = 1 | |
| D02 | M | 70 | X = 7/25 | |
| D03 | M | 80 | digit strings = palindromes | L17 |
| Q01 | M | 50 | Fourier bound of A_q | Q01 |
| Q02 | E | 40 | few p² divide w | Q02 |
| Q03 | M | 120 | one dyadic block of primes | Q04 |
| Q04 | M | 120 | its numerics | Q04 |
| Q05 | M | 120 | dyadic summation | Q04 |
| O01 | E | 35 | weights: ≤ (2/5)^(N+1), integrality | |
| O02 | M | 60 | error < main term | |

All items can run in parallel. Start with the longest: L01, C02 (both are adaptations of proofs that exist), then Q03, Q04, Q05, B07, C01. The only new ideas are in B01–B04, all short.

## Findings about the sources
1. **Super-blocks replaced.** TRANSFER 2.3 gains the exponent 1 - 1/Q by splitting into Q super-blocks (AM-GM) and pays with the positivity lemma 2.2. Formally shorter, same result: Bernoulli. T^p ≤ (1-p) + pT, and
   (1-p) + pT is the transform of the law pμ + (1-p)δ₀, again a law with T(0) = 1, whose ν is at most (1 + (1-p)/μ(0))^M ν(M), because pμ + (1-p)δ₀ ≤ (1 + (1-p)/μ(0)) μ pointwise. With K and μ fixed, p → 1 makes the
   loss per digit as small as we like. Sections 2.2 and 2.3 and the parameter Q disappear.
2. **μ(0) > 0** is used by TRANSFER (it divides by τ₀) but not stated. It follows from the majorant property (item B01).
3. **K ≥ 1** has to be a hypothesis (STATEMENT_REVIEW 1). TRANSFER has it.
4. **r9b 1.3** uses Parseval mod p² with more frequencies than p² (factor p² + M, M ≤ 6P²). Taking j = ⌊log₃Q⌋ - 1 instead of ⌊log₃Q⌋ makes the frequencies distinct mod p², and Omega3's exact `itemQ03` applies. The cut is t = Q^(-1/24) instead of Ξ^(-s).
5. r9b's count of p with p² | W ("at most 2/c₀") is replaced by log₂(Hx) = O(N), enough because the saving is a power.
6. Omega3's `TL1w` has κ fixed before ε and dyadic D only; that is enough, since L11 and L15 use dyadic D. r9a's repair of the quantifiers is respected (κ after θ₀).
7. The large sieve in Lean has the constant 6 (r238 has 1). Harmless.
8. `Omega3.itemL15` states only the saving 1/(log x)^A but proves exp(-c√log x) on the way; L01 asks for the latter so that `LevelTheorem` is (W1_w) as printed. If L01 resists, the fallback is L15 itself with A = 2, which is enough for the sieve (it
   would change `LevelAt`).
9. Only a = 3/10 is formalised (TRANSFER: a window), because `digitF` in B3Block is fixed.
10. T_c at θ = 0.3369: STATEMENT_REVIEW 6, last point. I did not check C-2462's certificate.
11. CHAIN.txt link 9 gives a wrong reason (r9b says so); it is not used, the Lean sieve contains the right one.
