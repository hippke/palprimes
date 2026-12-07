# Ω ≤ 2 for partly mirrored digits and near palindromes: guide

For every base b ≥ 3 there are infinitely many integers with at most two prime factors (with multiplicity) whose outer share 37/50 of the
digits is mirrored (T1), and infinitely many within n^{13/100} of a palindrome (T2). Both are proved in Lean, with counting forms. Ω ≤ 2 for
true palindromes is open. Audit: `../LEAN_AUDIT_KAPPAP.md`. How the library came into this repository: `INTEGRATION.md`.

| Where | Content |
|---|---|
| `lean/KappaP/Defs.lean`, `Statements.lean`, `Skeleton.lean`, `Final.lean` | definitions, the 64 item statements, the assembly, the theorems |
| `lean/KappaP/R2Sieve.lean` | the weighted sieve with two prime factors at level 85/167, no hypotheses |
| `lean/KappaP/Items/` | one proof per item |
| `lean/KappaP/Audit/` | comparator challenge and solution |
| `lean/SmallBases/OmegaTwo.lean` | the public theorems, with Mathlib definitions only |
| `STATEMENT_REVIEW.md` | what T1 and T2 say, against the κ = 7/10 theorem and the base-2 theorems |
| `REVIEW.md` | independent review of the statements before they were proved |
| `ITEMS.md`, `briefs/` | table of the items, and one brief per item with a proof sketch |
| `paper/` | excerpts of the two reports with the paper proofs: Theorem K2 and Lemma R′ (T1), Theorem N (T2) |

The design documents are those of the separate package in which the proof was written. Their paths, their scripts (`scripts/check_item.sh` and the
like, not published) and remarks such as "proved by the designer" or "estimated" refer to that state. All 64 items are proved.
R1B, S2, K2, KO2 in these documents: R1B and S2 are the two reports excerpted in `paper/`, K2 is the project's paper proof of the κ theorem (not published), KO2 is
`lean/KappaOmega2`.

## Design
1. **One uniform treatment of all b ≥ 3.** The only input from the base is `BaseData b`: a digit weight g with ∫|G|⁴ < 1/b, and a "block" `BlockP b g H K p ρ` (a symmetric law on [−H,H]^K whose transform majorises ∏|G|^p, with carry quantity ν(M) ≤ b^(−ρKM)), H ≤ (b−1)²(b+1), 85/167 < (37/100)ρ + (26/100)p. The three cases appear only in the C items: b = 3 from `B3High.main` (H = 14, rate 0.6801, used as 0.68), b = 4 from `B4Block.main` (H = 6, p = 0.999, rate 0.687), b ≥ 5 from the Fejér majorant of `KappaOmega2` seen as a block of length 1 (rate 27/40). r1b's Lemma R′ holds for general b and covers all three, so separate diagonals for b = 3, 4, ≥ 5 (r1b 4.4) are not needed.
2. **T1 and T2 share everything but the digits.** The A items prove, for any family of probability laws below x = b^(2N+1): majorant (`FamMaj`, the interface MajK of r1b 4.3 as a cosine sum), windows with small additive energy (`FamWin`), a free block (`FamSmall`) and mass on integers coprime to b³−b (`FamMass`) give Ω ≤ 2 (`FamGood`). T1 (K items) and T2 (N items) verify the four conditions for their law.
3. **Level and squares of primes from the same condition.** With a cut at height t, both need (D² + X)E ≤ C·D·x^(−σ) for a window of length X and energy E, D the size of the modulus (resp. of the prime). This replaces `KappaOmega2`'s QK01, QK03, QK04, and the three ranges of S2 for T2 become two windows (inner core; everything).
4. **No carries in T2.** The law of T2 leaves one digit free of mass at each seam (see `STATEMENT_REVIEW.md`), so its additive energy is an exact product.
5. **Digit laws** (`dlaw`: independent digits with arbitrary ranges, coefficients and weights; the free blocks are single "digits" of range W) give the transform (D01), the energy (D03) and the law for both theorems at once.

## History

Found, written and formalised by AI agents on 2026-12-07. The paper proofs are unrefereed and have not been read by a human. The Lean proof is
what is claimed.
