# Review of the frozen statements of KappaP (2026-12-07)

## Verdict: OK. No item has to be stopped, no frozen Lean file has to change.
All 64 statements and all definitions were read. I found none that is false, vacuous, unprovable, or as strong as T1/T2.
For each I have a hand argument (or, for imports, the Lean statement); finite parts were tested. This is not a proof.
Changes proposed: two to the scripts (findings 1, 2), none urgent for running workers.

## Findings
**1. (script, medium) `check_item.sh` can be passed by an item that proves nothing, through a macro.** Confirmed on a copy: an item file with
`theorem KappaP.itemC01 : True := trivial` plus a `macro` redefining `#print axioms` and `example` prints PASS, because the check file imports the item and its
syntax. Needs intent, not an accident. `check_final.sh` imports all items in the same way, so it is exposed in principle (not tested). Nothing found so far:
no item file uses these words at the time of this review. Proposed, in `check_item.sh` (and the same words in the grep of `check_final.sh`):
```diff
-|elab_rules|macro_rules|^\s*set_option
+|elab_rules|macro_rules|\bmacro\b|\bsyntax\b|\belab\b|\bnotation\b|\binitialize\b|run_cmd|run_elab|run_tac|addDecl|^\s*set_option
```
**2. (script, low) `frozen.sha256` and `scripts/` are themselves unprotected.** A worker who edits `Defs.lean` and `frozen.sha256` together passes. Keep their
sha256 outside the folder and compare before the final run. `frozen.sha256` now: `7e130cfb63f73979c54b63201ad21d938d5276a5538b8b1e0f1ab4c262ee0da1`.
Also: files `<ID>_scratch*.lean` may be imported by an item but are skipped by the word check and by the pass hash. The axiom report still catches a cheat
(tested); change the import pattern to exclude `_scratch` if wanted.

**3. (documentation, low) Weaknesses a reader must be told.** The designer's two are real; a third is in `STATEMENT_REVIEW.md` but easy to miss: the counting
form of T1 is also below the true order (2^m W against about b^m W), as in the published theorem. Further, both counting forms are for odd digit lengths only.
All acceptable: the infinitude forms are unaffected. Suggested public wording: "The infinitude statement strengthens the kappa = 7/10 theorem. The counting form is
not comparable with the published one: prime factors exceed x^(1/167) in place of x^(1/100), and the lower bounds are not of the expected order."

**4. (briefs, cosmetic)** The generator pastes unrelated definitions (`mK`, `MajK`, `BMajor`, ...) into A04, A05, C02, C04, C05. Harmless.

## T1 and T2 in plain mathematics
- **T1 `MainTheoremK`**: for every b >= 3 the set of n >= 1 with Omega(n) <= 2 (with multiplicity; Mathlib `IsAtMostAlmostPrime` is `n ≠ 0 ∧ Ω n ≤ k`) is infinite
  when restricted to n whose digits d_0..d_(L-1) (no leading zeros) satisfy d_i = d_(L-1-i) for i < floor(37L/100).
  Line by line it is the published text with 7L/20 replaced by 37L/100. It implies the published infinitude, since floor(7L/20) <= floor(37L/100)
  (checked by Lean in `TestStatements.lean`).
- **`MainCountK`**: for some c > 0 and all N >= N0, at least c 2^m W / log x integers in [b^(2N), b^(2N+1)), coprime to b^3-b, kappa-palindromic, Omega <= 2, all primes > x^(1/167);
  x = b^(2N+1), m = floor(37(2N+1)/100), W = b^(2N+1-2m).
- **T2 `MainNear`**: for every b >= 3 infinitely many n >= 1 with Omega(n) <= 2 for which some m with palindromic digit string has |n-m| < n^(13/100), real subtraction and
  real power, exponent on n. m has no leading zeros by definition of `Nat.digits`; its length is not fixed in this form (not needed). m = 0 cannot serve any n.
- **`MainNearCount`**: for N >= N0 at least c 2^(N-f) b^(2f)/log x such n in [b^(2N), b^(2N+1)), primes > x^(1/167), with n and a palindrome m equal in all digits but the lowest
  f = floor(13N/50). Here m has the same length as n automatically (n >= b^(2N), f < 2N). b^f <= n^(13/100) holds without a constant, as f <= 0.13 * 2N.

Not vacuous: for N >= N0 the left sides are positive, which gives an n of every large odd length.

## Decomposition (check 2)
- `check_final.sh --skeleton` on a copy: SKELETON OK; only `sorryAx` and the standard axioms, so the imported libraries bring no other axiom.
- No item restates T1/T2. The hypotheses `ItemX -> ...` are all other items of the list or imported theorems, so none can be empty once all items pass.
- Quantifiers are in the right order: p, A, delta, sigma, C, eta are chosen before N, D, beta; `BlockP` fixes the law before M; the sieve's c, K, y0 depend on b only.
- Hard/numerical items, by hand: A06/A07 (cut x^(-eps); D <= x^(85/167) turns D^2 V into D x^(-delta)); K06 (needs 85/167 < 0.63); N09 (inner windows up to b^n = x^0.37, then the whole law:
  XE = x^0.37 b^(-n tau), D^2 E <= D x^(85/167-0.63)); K11/N13 (exponent 0.37 rho + 0.26 p in both); K07 (b^2-1 divides k and |k| < b^2-1);
  K05/N07 (relations excluded by carries in {-1,0,1}; the window needs ell >= 1 for `lemmaE`, true since 2N+1 is odd); N10 (|core| < b^(2n+1)).
- Constants agree everywhere: theta 85/167, y^(1/85) = x^(1/167), square range up to x^(83/167). Exact slack of the level: b = 3 (rho 17/25, p 999/1000) 0.00236;
  b = 4 (687/1000, 999/1000) 0.00495; b = 5 (27/40, 1-5^(-6)) 0.00075, increasing with b.

## Interfaces (check 3): all match
- `B3High.MainTheorem` (K divisible by 400, K >= 10^556, degree 14, rate 0.6801 for all MK <= N): `carryNu` at N = MK is `nuP 3`; angles x = 2 pi y; flattening by B3Level B01, B02, B03, B08, which are for
  general H. 14 <= (b-1)^2(b+1) = 16.
- `B4Block.main.2.2.1` / `.2.2.2.2` are `MainB4p` / `NoCarryB4`; same weights, same transform normalisation e(dy), `NoCarryB4` (bound 12, w = 0) gives nu = tau_0^M.
- Fejer (C05-C07): `recTauK b 0` is the zero coefficient of the majorant; degree <= b/2, so `sum_cK_eq_zero` (bound 2b-2) gives nu <= tau_0^M; `psi4_odd/even` are strict for M >= 2.
- `KmidStmt`: W >= 16 (from 2b^2 <= W, resp. 16 <= V), 1/2 <= p < 1, 2S < W, mass <= 100: gives exactly the 100 (K10) and 10000 (N12).
- `Item_AbsCountR2`: n < y^(167/85) = x, 2 <= n, coprime, a >= 0, X >= 0, `levelSumB` at floor(y), `sqSum`, `IsGood2`: exactly `LevelSmall`, `SquaresSmall`, `FamGood`. d = 1 contributes 0.

## Tests run
`scripts/sanity.py`: ALL OK (10 s). Own `review/ext.py` (items it does not cover), all passed: A01, A02, D05, A09 (b = 2, 3; numerically), D06, D07 (exact), K05 and N06 relations (exhaustive, small j), K09, N11 (sizes),
N10 (small blocks), N17 (2000 random), level slacks (exact). Scripts on a copy: check_item rejects `sorry`, `axiom`, `sorryAx` without the word, an axiom in an own scratch file, import of another item, a wrong statement,
and an edit of each of Defs, Statements, Skeleton, Final, R2Sieve, TestStatements; only the macro trick passed (finding 1). `frozen.sha256` covers these six and `KappaP.lean`.

## What was read
In full: all 64 statements, Defs, Statements, Skeleton, Final (imports list partly), TestStatements, the scripts except gen_docs.py, WORKER_BRIEF; proof sketches of all briefs except A11 (statement only).
Of R2Sieve.lean only the definitions, the final statement and parts of the proof (Lean checks the rest). Of 29 library lemmas named in briefs all exist under their names; I read the full statements of only a few
(`ls_w`, `Gsq`, `lemmaE`, `LK10_large_choice`, `cut_pointwise`, `sum_cK_eq_zero`). Of the R1B and S2 reports only the lines on kappa_2, 85/167 and slack: the comparison with the paper rests on the designer.
Not reproduced: the estimates of effort and difficulty.
