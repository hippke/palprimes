# Review of the target statements (`B3Level/Defs.lean`, sections 1 and 2)

## 0. What remains a hypothesis
`Omega3FromBlock` (infinitely many base-3 palindromes with Ω ≤ 3) has exactly one hypothesis: **a block of some degree H and some length K ≥ 1
with rate ρ > 17/25 = 0.68**, i.e. `BlockHyp H K ρ`. The block of `B3Block.main` (H = 8) has ρ = 0.6739 and does NOT satisfy it, and no degree-8
block can (every degree-8 block has ψ ≤ 0.6776). `LevelTheorem` and `SquaresTheorem` have the same kind of hypothesis with ρ > 2θ, ρ > 2c₁. `Level8` and
`Sieve8Input` have none: they use `B3Block.main`.

## 1. `BlockHyp H K ρ`
∃ μ, `IsBlock digitF H K μ` and ν(M) ≤ 3^(-ρKM) for all N, M with MK ≤ N. This is the conclusion of `B3Block.MainTheorem1` with 8 and 6739/10000 replaced by
parameters (tested: an `example` by `h` itself).
- **Order of quantifiers.** One μ for all N and M. Necessary: the proof uses shorter lengths N' of the same block (Lemma SS).
- **ρ = ψ - Δ.** TRANSFER asks 2θ < ψ - Δ with Δ a limsup. If 2θ < ρ' < ψ - Δ, then ν(M) ≤ C 3^(-ρ'KM). The constant C is not in `BlockHyp`, but it
  can be removed: group R consecutive blocks into one block of length RK; C 3^(-ρ'RKM) ≤ 3^(-ρ''RKM) for M ≥ 1, ρ'' < ρ', R large. So `BlockHyp` for some
  K is equivalent to what TRANSFER asks.
- **K ≥ 1 is a hypothesis of every target.** At K = 0 `BlockHyp` holds for every ρ (tested: `blockHyp_K0`), so without it the targets would claim too much.
- **General H.** Nothing limits H. H enters only through |W(u)| ≤ Hx. The automaton, its relevant states and the bound H ≤ 25 of TRANSFER section 3 are needed to
  *bound* ν, not to use the bound. Same for M, N: "M K ≤ N", N need not be a multiple of K.
- **Not vacuous**: the point mass gives `BlockHyp H K 0` for all H, K (tested), and `B3Block.main` gives 0.6739.

## 2. The weighted palindromes
- `palSet N`: n in [3^(2N), 3^(2N+1)) (exactly 2N+1 digits), `Nat.digits 3 n` equal to its reverse, n coprime to 6. Tested by enumeration for N = 0, 1, 2. It is Palprimes'
  `piStar 3 N` (tested), whose coprimality condition is to 24 = 3³ - 3.
- `palWeight N n = ∏_{k ≤ N} g3(digit k)`, digit k = n / 3^k % 3 (tested against `Nat.digits`): each outer digit pair once, the middle digit once. This is TRANSFER's w(e).
- `wA N q` is TRANSFER's A^w_q. X = A_1 = 7/25 for N ≥ 1 (item D02; tested at N = 1). At N = 0 it is 2/5 (tested), which is why D01 and D02 have 1 ≤ N.
  The targets are for N ≥ N₀, so this does not matter there.

## 3. `LevelTheorem`
∀ H K ρ θ, K ≥ 1, BlockHyp, 0 < θ < 1/2, 2θ < ρ ⟹ ∃ c > 0, N₀, ∀ N ≥ N₀: ∑_{q ≤ x^θ, (q,6)=1} 3^ω(q) |A_q - (7/25)/q| ≤ exp(-c √log x).
- This is (W1_w) of TRANSFER and (A2)(W1) of r9a: all q coprime to 6, squarefree or not, class 0 only, saving exp(-c√log x). The factor X_w on the right of (W1_w) is 7/25 and
  is absorbed in c. (W2) is the special case of squarefree d (R_d = 0 if (d,6) > 1, proved in `sieve8Input`); (W3) follows from (W2) by the triangle inequality.
- **Quantifiers.** c, N₀ after (H, K, ρ, θ) and after μ. r9a's repair ("for every θ₀ there is κ") concerns the intermediate TL1 statement; here θ₀ = θ/2 and κ is
  chosen after it (`levelTheorem` in `Skeleton.lean`).
- **θ < 1/2** is TRANSFER's hypothesis. It would follow from 2θ < ρ if we proved ρ ≤ 1; not worth an item.
- **q = 1** contributes |7/25 - 7/25| = 0. `⌊x^θ⌋₊` is the natural floor, so "q ≤ x^θ" exactly. Real powers have base x > 0.
- **Why it is what the sieve consumes**: `LevelSieveTheorem` restates it with `L0232.levelSumB 3 (palSet N) (palWeight N) (7/25) ⌊x^θ⌋₊`, the expression in `Item_AbsCountB`
  (squarefree, coprime to 24, density `rhoB 3 d / d`), and the skeleton really plugs it in.

## 4. `SquaresTheorem`
∀ …, 0 < c₀ < c₁ < 1/2, 2c₁ < ρ ⟹ ∃ η > 0, N₀: ∑_{x^c₀ < p ≤ x^c₁} A_{p²} ≤ x^(-η). This is r9b 1.3, both ranges at once. The bound is strict < at the lower and ≤ at the upper end, as in
`L0194.Pset`. With y = x^(17/50) the sieve's range (y^(1/85), y^(83/85)] is (x^(1/250), x^(83/250)] (tested); 2·83/250 = 0.664 < 0.68.

## 5. `Omega3CountFromBlock`, `Omega3FromBlock`
- The set is {n : reverse of `Nat.digits 3 n` = `Nat.digits 3 n`, `Nat.IsAtMostAlmostPrime 3 n`}, Mathlib notions only. The first condition is `List.Palindrome` and Palprimes' `IsPalindrome 3`
  (both tested). `IsAtMostAlmostPrime 3 n` is n ≠ 0 ∧ Ω(n) ≤ 3 (multiplicity counted).
- Counting form: ≥ c (5/2)^N / N palindromes of 2N+1 digits with Ω ≤ 3 and all prime factors > x^(1/250), for all N ≥ N₀. Weight ≤ (2/5)^(N+1) each, total ≫ 1/log x. N₀ ≥ 1 in the proof, so N = 0 never occurs.
- The sieve: `Item_AbsCountB` at b = 3 (θ = 17/50), with S = palSet, a = palWeight, X = 7/25. Its source is copied verbatim into `B3Level/Sieve/` (only import lines changed).

## 6. `Level8`, `Sieve8Input` (unconditional)
- `Level8`: level at every θ < 0.33695 = 0.6739/2, squares up to every c₁ < 0.33695.
- `Sieve8Input`: the list r9b 2.1 for C-2462 at θ = 0.3369: elements in [1, x), coprime to 6; 10^(N+1)·weight a natural number (integer multiset); size exactly 7/25; remainder sum over **all** squarefree
  d ≤ x^0.3369 with density γ(d) = 1 if (d,6) = 1 and 0 otherwise; squares in (x^(θT_c), x^((2-θ)/5)], T_c = 7/1000. (Ω₁), (Ω₂) are facts about γ alone and are not restated. 2(2-0.3369)/5 = 0.66524 < 0.6739.
- T_c = 7/1000 is the value printed for θ = 0.3366. If the certificate at 0.3369 (Lemma G alone) uses another T_c, the second half of `Level8` covers it, since c₀ > 0 is arbitrary.

## 7. Tests
`B3Level/TestStatements.lean` (in the default build, no item used): everything marked "tested" above. `scripts/sanity.py`: float checks of G02, G03, B03, B06, B07, C01, D01–D03, Q01, Q03, Q04 for N ≤ 5 (with
an exactly valid block of degree 2 and a law with carry relations of degree 7); all pass. They can detect a wrong identity or normalisation, not an asymptotic error.
