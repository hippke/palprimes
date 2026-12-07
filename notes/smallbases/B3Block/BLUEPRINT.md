# Blueprint: the base-3 block theorem in Lean (package `B3Block`)

Design 2026-12-07, revised the same day (rate 0.6739, Theorem 2 dropped, large items split); the frozen files are final.
75 items: 42 E, 33 M; about 4500 lines estimated, of which about 1100 are generated (AW2-AW5, BW1-BW5) and about 110 are ready to copy (T04, N09, K08).
`Skeleton.lean` proves `AllItems → MainTheorem1` (axioms propext, Classical.choice, Quot.sound); every item is used.
The five BW items are installed. State of the rest: `scripts/status.sh`.

## 1. Target
`MainTheorem1`: for every K ≥ 10^294 with 200 ∣ K there is a block μ on [-8,8]^K for f = |2/5 + (3/5)cos θ| with
ν(M) ≤ 3^(-0.6739 K M) for all M (and all N ≥ MK). See `STATEMENT_REVIEW.md`.

Parameters: ε₁ = 0.004, ε = 0.00404, η = ε - ε₁ = 1/25000, h = 0.749 ≥ h₀, η₀ ≥ 4·10^-66, δ = η₀²/509440 ≥ 3.14·10^-137,
c₁ = (3/5)δη/(h+η) ≥ 1.006·10^-141 (the skeleton uses 10^-142), κ = ⌊√K⌋ ≥ 10^147, loss of all polynomial factors ≤ 10^-6 per coordinate.
Margins: K08 2.44·10^-5 in the logarithm (1.0·10^-5 after replacing 0.6739 by 31/46); K06 right side/left side 12.3 at κ = 10^147;
K07 5762 against 10^141 in the logarithm; K10 0.0046 in h₀ and a factor 1.089 in 100 e^{12/5} ≤ 1200.
BLOCK_THEOREM's supremum of the rate is 0.67395, so 0.6739 is close to the limit of the method: the whole room is 2·10^-5 in ε.

## 2. How the proof is cut
| Part | Skeleton file | BT | Items |
|---|---|---|---|
| laws as pairs (μ, T) with a real transform | all | 1, 3.1 | P01-P08 |
| type classes, Lemma 1 (`holder_weighted`, `one_block`) | SkelFar | 3, 4.4 | T01-T14 |
| selection, Proposition 5 (`select`, `far_select`, `far_lower`) | SkelFar | 5 | S01-S04 |
| polynomial hypothesis (`polyW`) | SkelPoly | 4 | A01, A02, AW*, B* |
| tile, Lemma 6, Proposition 7 (`tile_log`, `near`) | SkelNear | 6 | N01-N10 |
| carries (`nu_le`, `rowSum_type`, `rowSum_far`, `rowSum_near`) | SkelCarry | 1.3, 8 | C01-C17 |
| gluing, size of K, rates (`glue`, `main1`) | Skeleton | 7, 8.7, 9.1 | K01-K08, K10 |

Generality: P, T, S, B01, A01, N01, N03, N04, N06-N08, C03-C07, C13-C17 and all of SkelFar hold for every degree H, every nonnegative f,
every polynomial family (`PolyHyp`) and every penalty (`FarData`). H = 8 enters in Data, A*, B*, A02, C02, C08, C09, C12, K* and SkelPoly, Skeleton.

## 3. Items
"Hypotheses" are items that occur as hypotheses in the statement (the skeleton supplies them); otherwise items are independent.
"Used in" is the skeleton file.

| Item | Tag | Lines | Content | Hypotheses | Used in |
|---|---|---|---|---|---|
| P01 | M | 90 | P01. Type-class laws (BT 3.1). |  | SkelFar, SkelNear |
| P02 | M | 110 | P02. Products over sub-blocks. |  | SkelFar, SkelNear |
| P03 | E | 35 | P03. Mixtures. |  | SkelFar, SkelNear |
| P04 | E | 45 | P04. Permutations of the coordinates. |  | SkelNear |
| P05 | E | 50 | P05. Sign changes of the coordinates. |  | SkelNear |
| P06 | E | 20 | P06. A law on a small box is a law on a larger box. |  | Skeleton |
| P07 | E | 20 | P07. The point mass at 0. |  | SkelNear |
| P08 | E | 45 | P08. `T ≤ 1` for a pair; a pair with `T ≥ F` is a block. |  | SkelFar, Skeleton |
| T01 | M | 70 | T01. `\|C_m\|` is the multinomial coefficient. |  | SkelFar, SkelCarry, SkelNear |
| T02 | E | 40 | T02. The number of types. |  | SkelFar, SkelCarry |
| T03 | M | 70 | T03. Expansion of `∏ P(x_j)` over types (BT 3.2). |  | SkelFar |
| T04 | E | 45 | T04 (= pilot P2, unchanged). The Hölder split (BT 3.2). |  | SkelFar |
| T05 | M | 60 | T05. In a type class every coordinate takes the value `k` with frequency `m_k/n`. |  | SkelNear |
| T06 | E | 25 | T06. Zero-mass of a type-class law (BT 3.1). |  | SkelNear |
| T07 | E | 45 | T07. The type "all digits `k`" (BT 3.1). |  | SkelFar |
| T08 | E | 35 | T08. An exchangeable quadratic form with vanishing total sum (algebra behind BT 7.1 (ii)). |  | SkelFar |
| T12 | M | 35 | T12. The second moments of `ζ - ζ'` are invariant under permutations of the coordinates. |  | SkelFar |
| T13 | E | 20 | T13. Permutations act 2-transitively. |  | SkelFar, SkelNear |
| T14 | E | 25 | T14. All vectors of a type class have the same digit sum. |  | SkelFar |
| T09 | E | 45 | T09. `T_m` as an average of cosines. |  | SkelFar |
| T10 | M | 60 | T10. Reduction of the angles to `[-π, π]` (BT 7.1 (ii)). |  | SkelFar |
| T11 | E | 12 | T11. Trivial size bound. |  | SkelFar |
| S03 | E | 15 | S03. For every `τ` there is an active tuple. |  | SkelFar |
| S04 | M | 50 | S04. The set of `τ` with an active tuple of a given kind is closed (finitely many tuples). |  | SkelFar |
| S01 | M | 50 | S01. Either a good active tuple at an end of `[0,1]`, or a `τ` with active tuples of both signs of slope. | S03, S04 | SkelFar |
| S02 | M | 70 | S02. Exchange of one sub-block after the other (BT 5.2, case 3). |  | SkelFar |
| A01 | E | 40 | A01. `\|P\|²` as a cosine sum. |  | SkelPoly |
| A02 | E | 30 | A02. Chebyshev polynomials up to degree 8. |  | SkelPoly |
| AW1 | E | 20 | `\|P\|² ≥ f`, polynomial W1 |  | SkelPoly |
| AW2 | E | 150 | `\|P\|² ≥ f`, polynomial W2 |  | SkelPoly |
| AW3 | E | 150 | `\|P\|² ≥ f`, polynomial W3 |  | SkelPoly |
| AW4 | E | 150 | `\|P\|² ≥ f`, polynomial W4 |  | SkelPoly |
| AW5 | E | 150 | `\|P\|² ≥ f`, polynomial W5 |  | SkelPoly |
| B01 | M | 60 | B01. Log-convexity in `p` (BT Lemma 2). |  | SkelPoly |
| BW1 | E | 100 | norm condition at both ends, W1 |  | SkelPoly |
| BW2 | E | 100 | norm condition at both ends, W2 |  | SkelPoly |
| BW3 | E | 100 | norm condition at both ends, W3 |  | SkelPoly |
| BW4 | E | 100 | norm condition at both ends, W4 |  | SkelPoly |
| BW5 | E | 100 | norm condition at both ends, W5 |  | SkelPoly |
| N01 | M | 80 | N01. Sign average of `T_m` (BT 6.1). |  | SkelNear |
| N02 | M | 90 | N02. The tile on one coordinate (BT 6.1, third bullet). | T05 | SkelNear |
| N03 | M | 90 | N03. One step of BT Lemma 6, by finite differences. |  | SkelNear |
| N04 | M | 50 | N04. BT Lemma 6: `\|h\| ≤ C_h ∑_{i<j} s_i s_j`, `C_h = 32/η²` (written with ordered pairs, so `16/η²`). | N03 | SkelNear |
| N05 | E | 20 | N05. `1 - cos kx ≤ 4 (1 - cos x)` for `\|k\| ≤ 2`. |  | SkelNear |
| N06 | E | 20 | N06. Jensen for the logarithm, uniform average. |  | SkelNear |
| N07 | M | 50 | N07. `PermPair`, from 2-transitivity. | T13 | SkelNear |
| N08 | M | 110 | N08. BT Proposition 7 without the constants: Jensen over the random partitions. | N06 | SkelNear |
| N09 | E | 45 | N09 (= pilot P1, unchanged). The marginal inequality (BT 6.2). |  | SkelNear |
| N10 | E | 30 | N10. The tile entropy (BT (6.1)), with an explicit lower bound for `η₀`. |  | SkelNear |
| C01 | M | 110 | C01. BT Lemma 0: a relation is an accepted run. |  | SkelCarry |
| C02 | M | 110 | C02. BT Lemma 8: accepted runs with digits `\|d\| ≤ 8` stay inside the seven relevant states. |  | SkelCarry |
| C03 | M | 50 | C03. A vector of length `∑ κ_i` read in order is the concatenation of its sub-blocks. |  | SkelCarry |
| C15 | E | 15 | C15. Reading a concatenated word. |  | SkelCarry |
| C16 | E | 20 | C16. `runW` is linear in the final weight. |  | SkelCarry |
| C17 | E | 20 | C17. `runW` is monotone in the final weight on the relevant states. |  | SkelCarry |
| C04 | M | 80 | C04. Row sums are submultiplicative over consecutive sub-blocks. | C15, C16, C17 | SkelCarry |
| C05 | M | 70 | C05. Iteration of a one-digit inequality `A w ≤ Λ w`. |  | SkelCarry |
| C06 | M | 90 | C06. BT Lemma 9, the counting part. |  | SkelCarry |
| C07 | M | 110 | C07. BT Lemma 9: a type class is the most likely one for its own frequencies. |  | SkelCarry |
| C08 | M | 100 | C08. BT (8.1), with `y` at least the minimum. |  | SkelCarry |
| C09 | M | 60 | C09. The rows of the one-digit operator (BT 8.4), read off the 15 transitions. |  | SkelCarry |
| C10 | M | 60 | C10. The weight-vector inequality, BT (8.2). |  | SkelCarry |
| C11 | M | 110 | C11. The weight vector exists (BT Lemmas 10 and 11, with 100 in place of 62). | C10 | SkelCarry |
| C12 | M | 60 | C12. BT 8.6: with digits `\|d\| ≤ 2` only the zero word can be read. |  | SkelCarry |
| C13 | E | 20 | C13. `ϱ` is even and nonnegative. |  | SkelCarry |
| C14 | E | 35 | C14. `0 ≤ runW 1 ≤ 1`, and comparison of `runW 1` with `runW g`. |  | SkelCarry |
| K01 | M | 50 | K01. Sub-blocks of lengths `⌊√K⌋` and `⌊√K⌋ + 1` (BT 5.1). |  | Skeleton |
| K02 | M | 100 | K02. BT Lemma 4: a large class with digits in `{2,...,6}` (pigeonhole). |  | Skeleton |
| K03 | E | 25 | K03. BT Lemma 4, numerical part. |  | Skeleton |
| K04 | E | 30 | K04. BT 7.1 (i). |  | Skeleton |
| K05 | E | 35 | K05. BT 7.2, case 1. |  | Skeleton |
| K06 | M | 50 | K06. Size of `K`, far part (BT 7.3). |  | Skeleton |
| K07 | M | 45 | K07. Size of `K`, polynomial factors (BT 7.5, 8.7). |  | Skeleton |
| K08 | E | 25 | K08. The final rate, (BT 9.1): `ε = 0.00404`. |  | Skeleton |
| K10 | E | 30 | K10. `h₀ ≤ 0.749` and `100 e^{12/5} ≤ 1200`. |  | SkelCarry, Skeleton |

### Order of risk (start these first)
1. **C04**, **C03**, **P02**. Sums over dependent families `∀ i : Fin R, Fin (κ i) → ℤ`, concatenation of lists of different lengths.
2. **N02**, **N08**. Danger of evaluation over `Fin 200` (N02); triple reindexing (N08).
3. **C01**, **C02**, **C06**, **C07**, **K02**, **T01**, **P01**. Ordinary combinatorics, 70 to 110 lines each.
4. **C08**, **C11**. Many small real inequalities with square roots.

Ready: BW1-BW5 installed. AW2-AW5: `python3 -I scripts/gen_A.py X > B3Block/Items/X.lean` (all four outputs compiled). T04, N09, K08: the proof is in the brief.
Splits made in the revision: T08 → T08, T12, T13, T14; S01 → S01, S03, S04; C04 → C04, C15, C16, C17; N07 now uses T13.

## 4. Where BLOCK_THEOREM.md was unclear or needed another route
No false step was found. I checked statements, not every derivation: the items are unproved, and `scripts/sanity.py` is a float or
brute-force test on small cases.

1. **7.1 (ii), variance of a random arrangement.** BT quotes "the covariance of two entries is -σ²/(n-1)" and gets 1 - T_far ≤ 160 S.
   Lean uses a cruder form: ξ = ζ - ζ' has ∑ξ_j = 0 and E ξ_j² ≤ 64, so 1 - T_far ≤ 320 S. The gluing still works: 320α = 0.0064 < 0.00875.
2. **6.3, Lemma 6.** BT integrates mixed derivatives on a 200-dimensional cube. Lean uses finite differences,
   A(u,t) - A(u,0)A(0,t) = E(U-1)(G-1) - E(U-1)E(G-1), with the same constant 32/η₀². No calculus is needed. T̃ is evaluated only on subsets of coordinates set to 0.
3. **5.2, selection.** BT uses one-sided derivatives of a piecewise linear convex function. Lean uses connectedness of [0,1]: the sets of τ with an
   active tuple of slope ≥ 0, respectively ≤ 0, are closed and cover [0,1].
4. **Lemma 2.** BT: convexity in 1/p. Lean: log-convexity in p itself; the right side (p-1) ln θ₁ is affine in p too. Simpler, same strength.
5. **4.2, 4.3, ends of the p-intervals.** Replaced by one common point per pair of neighbours with a small denominator (13/12, 61/45, 13/8, 113/59), so that every power |z|^(a/b) is a comparison of rationals. Smallest margin 5.2e-5 (W5 at 113/59).
6. **(8.2).** 68 interval cells in BT. With Λ ≥ 1 + 12y/5 and √q ≤ (q/c + c)/2 three polynomial cells suffice (brief C10).
7. **Constants** 62 and 700 in 8.4 became 100 and 1200; h₀ in c₁ became 749/1000. All absorbed by the size of K.
8. **General ε is not formalised.** Lean fixes ε = 0.00404 and K ≥ 10^294. BT's explicit instances are ε = 0.0045 (K ≥ 10^290, 0.6735) and ε = 0.0041
   (K ≥ 10^292, 0.6738); 0.6739 is a new instance of BT Theorem 1. BT Theorem 2 (no carries) is not formalised (orchestrator's decision).
9. **BT section 7, "(1.5) forces κ > 10^136"** fails for κ = 1 (ln 1 = 0) and (1.5) is meaningless for K = 0, which is a multiple of 200. Referee r8b noted κ = 1.
   Harmless, and excluded in Lean by K ≥ 10^294.
10. **BT 1.3 takes N = MK; TRANSFER allows N ≥ MK** and argues with unused positions reading 0 in state (0,0). Lean proves all N ≥ MK directly:
   W_N = 3^(N-MK) W_MK.
11. **Positive lower bound for τ₀.** TRANSFER 2.2 and 2.4 divide by τ₀^{M_Q}, so Theorem A needs τ₀ > 0 and a finite ψ. TRANSFER says "0 ≤ T^(v) ≤ τ₀" in passing, without proof.
   It follows from `IsBlock` (see STATEMENT_REVIEW section 4), but the Theorem A package has to prove it.
