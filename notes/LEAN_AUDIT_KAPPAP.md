# Audit of `KappaP` (κ-palindromes with κ = 37/50 and near-palindromes, Ω ≤ 2, every base b ≥ 3)

**PASS WITH REMARKS.** All checks passed. The seven theorems (four statements: T1, T2 and their counting forms) are proved for every b ≥ 3 with no other hypothesis,
no `sorry`, only `propext`, `Classical.choice`, `Quot.sound`. The closure outside Mathlib was rebuilt from source, and all six kernels accept the Mathlib-only challenge.
The remarks concern the strength of the counting forms and stale documents, not the proofs. Nothing found makes "proved in Lean, no caveats" false for T1 and T2 as worded in the main `README.md`.

2026-12-07, local machine, Lean and Mathlib v4.37.0-rc1.

**What was run where.** Everything from here to the section "On the integrated branch" was run by the auditor on the separate package in which
`KappaP` was written, before it was moved into this repository. The last section lists what was run on this branch, by the agent who moved it.
The two source trees of `KappaP` differ in comments and two `#print` lines only (`kappap/INTEGRATION.md`).

The auditor's scripts and logs are in `kappap/audit_logs/` (the larger logs and the source copies are left out); paths below are relative to the auditor's
folder. The challenge and solution `pkg/KAudit/` are now `lean/KappaP/Audit/`. The Lean runs in the table went through `run.sh`: systemd scope, 32 GB, no swap, nice 10,
timeout, at most 8 cores (the one-file recompilation of K15 in check 2 in a scope without timeout; `lake comparator --help` and `lake env printenv` outside a scope). One line per run: `logs/summary.txt`. Peak = `memory.peak` of the scope.

| Check | Result | Wall | Peak |
|---|---|---|---|
| 1. Checksums | **pass**: the six recorded checksums agree; `sha256sum -c frozen.sha256` OK | – | – |
| 2a. Rebuild of the whole closure outside Mathlib (`lake build KappaP.Final KappaP.TestStatements`, `logs/build.log`) | **success**: 470 of 470 modules from source (`KappaP` 70, `Palprimes` 80, `Omega3` 128, `KappaOmega2` 24, `B3Block` 84, `B3High` 49, `B3Level` 12, `B4Block` 23), 0 replayed, no Mathlib module rebuilt. Slowest: `Palprimes.Level.Level` 128 s, `Omega3.SkelSieve` 114 s | 773 s | not recorded (error in my script; below the 32 GB cap) |
| 2b. Second clean rebuild, the 70 `KappaP` modules, challenge and solution | **success** | 115 s | 2.9 GB |
| 3. Source scan, 470 files (`scan.py`, `logs/scan.log`) | **pass**, see below | – | – |
| 4. `#print axioms` (`Ax.lean`, `logs/axioms.log`) | **pass**: `propext, Classical.choice, Quot.sound` for the seven theorems, for `KappaP.allItems` (all 64 items) and `Omega3.R2.item_AbsCountR2` | 2 s | – |
| 5. Mathlib-only challenge, small cases | **pass**, see below | 2 s | – |
| 6. `R2Sieve.lean` | **pass**, see below | – | – |
| 7a. `leanchecker`, 71 modules by explicit name (70 `KappaP`, `KAudit.Solution`) | **accepted**: 71 of 71, no output | 104 s | 0.7 GB |
| 7b. `leanchecker-paranoid`, the same | **accepted**: 71 of 71, no output | 108 s | 0.7 GB |
| 7c. `leanchecker --fresh KappaP.Final` | **accepted**: exit 0, no output; the closure with Mathlib from an empty environment | 1718 s | 9.7 GB |
| 7d. `lake comparator --paranoid --json`, own copy without `.lake` (`comp/`) | **accepted**, sandboxed: 5 statements match, axioms whitelisted, all six kernels accept (`logs/comparator_summary.json`) | 2450 s | 32.6 GB (cap 34.4 GB = 32 GiB) |
| 8. Numerics | **confirmed**, see below | – | – |

## The theorems in plain mathematics
No hypothesis other than b ≥ 3. Ω counts prime factors with multiplicity (so primes, and n = 1, are included); x = b^{2N+1}. The constants c > 0 and
N₀ depend on b only and are not computed. Digits have no leading zeros.

- **T1** (`KappaP.infinite_kappaPal_Omega_le_two` = `kappa_palindromes_37_50_omega_le_two`). For every b ≥ 3 there are infinitely many n ≥ 1 with
  Ω(n) ≤ 2 such that, L being the number of base-b digits of n, the i-th digit from the right equals the i-th from the left for the first ⌊37L/100⌋.
- **T1, counting** (`KappaP.many_kappaPal_Omega_le_two` = `kappa_palindromes_37_50_omega_le_two_count`). For every b ≥ 3 there are c > 0, N₀ such that for
  all N ≥ N₀ at least c·2^m·b^{2N+1−2m}/log x integers n with 2N+1 digits have their first m = ⌊37(2N+1)/100⌋ digits mirroring the last m,
  gcd(n, b³−b) = 1, Ω(n) ≤ 2, every prime factor > x^{1/167}.
- **T2** (`KappaP.infinite_nearPal_Omega_le_two` = `near_palindromes_omega_le_two`). For every b ≥ 3 there are infinitely many n ≥ 1 with Ω(n) ≤ 2 and
  a base-b palindrome m with |n − m| < n^{13/100} (real difference, real power).
- **T2, counting** (`KappaP.many_nearPal_Omega_le_two`). For every b ≥ 3 there are c > 0, N₀ such that for all N ≥ N₀, with f = ⌊13N/50⌋, at least
  c·2^{N−f}·b^{2f}/log x integers n with 2N+1 digits have Ω(n) ≤ 2, every prime factor > x^{1/167}, and ⌊n/b^f⌋ = ⌊m/b^f⌋ for a palindrome m
  (n is a palindrome except possibly in its lowest f digits).

So seven names, four statements; three are restatements with Mathlib definitions only. The unfolding: `IsAtMostAlmostPrime 2 n` is
`n ≠ 0 ∧ Ω n ≤ 2`; `bigB b` = b³−b; `xx b N` = b^{2N+1}; `mK`, `WK`, `fN`, `nN`, `kpiStar`, `PalExcept` as written out above.

## Details
**1. Frozen files.** `frozen.sha256` covers seven files: `KappaP.lean`, `Defs`, `Statements`, `Skeleton`, `Final`, `R2Sieve`, `TestStatements`. The 64 items are not
frozen; their hashes are in `logs/*.pass`, and all 64 match the present files.

**2. Dependencies.** `closure.py` gives the import closure; all its files were copied (`src/`, checksums `sha_sources.txt`) and compiled.

| Library | Location used by the package | Status |
|---|---|---|
| Mathlib etc. | `palprimes/lean/.lake/packages` | prebuilt, the only build products I used |
| `Palprimes` (80 modules) | `palprimes/lean` | identical to `palprimes_pub` and `palprimes_b2`; notes `LEAN_AUDIT.md`, `LEAN_AUDIT_SMALLBASES.md` |
| `Omega3` (128) | `palprimes/lean` | identical to the published copies; `LEAN_AUDIT_OMEGA3.md`, `LEAN_AUDIT_SMALLBASES.md` |
| `KappaOmega2` (24) | `palprimes/lean` | identical to the published copies; `LEAN_AUDIT_KAPPA2.md` |
| `B3Block` (84) | `../main` | identical to the audited `audit_full3/main`, `audit_full4/main`; published copy differs in 3 files |
| `B3High` (49) | `../high` | identical to `audit_full3/high`; published copy differs in 2 files |
| `B3Level` (12) | `../level` | identical to `audit_full3/level` and to the published copy |
| `B4Block` (23) | `../base4` | identical to `audit_full4/base4`; published copy differs in 3 files |

The 8 differences from the published copies (`src_diffs.txt`) are harmless: `if_pos`/`if_neg` renamed to `ite_eq_left`/`ite_eq_right`, a docstring, removed
`#print axioms` lines. The dev build products the author used correspond to these sources: the source hashes in Lake's trace files agree with my
rebuild for 398 of 400 modules (`trace_cmp.py`; two `Omega3` traces above 300 MB were not read). My rebuild does not depend on them. Byte comparison
of oleans is not informative here (all differ, presumably because the Lake package name differs); one item recompiled with the author's command and paths
(`K15`) is byte-identical to the author's.

**3. Source scan** (comments and strings stripped).
- `KappaP`: none of `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `csimp`, `opaque`, `partial`, macro, syntax, elab, notation, `initialize`,
  `run_cmd`, `#eval`, `debug.*`. `set_option`: `linter.*`, and `maxHeartbeats` twice. No attribute. One instance (`Decidable (IsKappaPal b n)` in `Defs`). `_root_` only in `Final.lean`, for the three
  public names. `#print` only at the end of `R2Sieve`.
- Every item imports `KappaP.Statements` and libraries only; no item imports another item. There are no helper or scratch files: `Items/` has exactly the 64 items.
- The other seven libraries: no `sorry`, axiom or similar. `local notation3` (9) in the vendored Selberg file and one tactic macro `cert_tac` in `Palprimes`, as in the earlier audits.
- Shadowing: the challenge is elaborated with `import Mathlib` alone, so the comparator would reject any redefinition of a name in the statements.

**5. Challenge** (`pkg/KAudit/Challenge.lean`, `Solution.lean`). Mathlib only, five theorems proved from `KappaP.Final`: `audit_T1`, `audit_T2` (verbatim), `audit_T1_count` and `audit_T2_count` (the two
counting forms with `Set.ncard`, length 2N+1 put in explicitly, "every prime p ∣ n"), `audit_T1_implies_published` (the κ = 7/10 theorem of
`KappaOmega2`, so **T1 implies the published infinitude theorem: confirmed**).
All four statements can be written with Mathlib alone. Axioms: the three standard ones (`logs/axioms2.log`).

Small cases (`pkg/KAudit/Nontriv.lean`, `logs/nontriv.log`): the number of κ-palindromes is 2, 6, 6, 18, 54, 54, 162, 486, 486 for L = 1..9 in base 3 and 9, 90, 90, 900, 9000 for
L = 1..5 in base 10. It equals (b−1)b^{m−1}·b^{L−2m} (m ≥ 1), also in Python (`small.py`). Condition Ω ≤ 2 leaves e.g. 44 of the 90 three-digit ones in
base 10 (101, 111, 121, …). Near-palindromes in base 10: 1–12, 21–23, 32–34, …; 13–20 are out. n = 0 is out of both. 5-digit `PalExcept` with f = 1 in base 3: 81–83, 90–92, ….
The counting forms give a solution of every odd length 2N+1, N ≥ N₀, as their left sides are positive.

**6. `R2Sieve.lean`** (byte-identical to r1b's `lean_probe/R2Sieve.lean`). `Omega3.R2.item_AbsCountR2`, no hypotheses, standard axioms: for every b ≥ 2 there are c > 0, K ≥ 0,
y₀ such that for y ≥ y₀, every finite set S of integers 2 ≤ n < y^{167/85} coprime to b³−b, weights a ≥ 0 and X ≥ 0,

    Σ_{n∈S, Ω(n)≤2, all p|n: p > y^{1/85}} a(n) ≥ cX/log y − K Σ_{d≤y, squarefree, (d,b³−b)=1} 3^{ω(d)}|A_d − X/d| − Σ_{y^{1/85}<p≤y^{83/85}} A_{p²},

A_d = Σ_{n∈S, d|n} a(n). With y = x^{85/167}: level 85/167 = 0.50898…, prime factors above x^{1/167}.
It is the proof of `Omega3` with other constants: the weights (U = 83/85, V = 1/85), the certificate S10 and the items S02–S15, M01–M13 are imported unchanged. New is R = 2 for
R = 3, hence 1/θ = V + 2U = 167/85 for V + 3U = 50/17. `diffr2.py`: 68 of 833 nonempty lines are not verbatim in `Omega3/Items/S01`,
`Omega3/SkelSieve`, `B3Level/Sieve/{AbsCount,S0194,S0232}`; all are these constants, the definitions, or renamings. It does not use the R = 2
sieve of the published `KappaOmega2` (x^{1/100}).

**7. Kernel replay.** Commands: `lake env leanchecker MODULE`, `lake env leanchecker-paranoid MODULE` (`lc.sh`, in `pkg/`), `lake env leanchecker --fresh KappaP.Final`, and in `comp/`
`lake comparator --paranoid --json --config KAudit/comparator.json`. The comparator builds challenge and solution from source in its sandbox.

| Kernel | Verdict |
|---|---|
| Lean default | accepts |
| Lean paranoid | accepts |
| nanoda | accepts |
| lean4lean | accepts (74094 declarations) |
| con-leche | accepts (74097 declarations, `--verified`; peak 21.3 GiB) |
| con-ron | accepts (74097 declarations, `--verified`) |

Residual trust: the Lean toolchain, Mathlib's prebuilt files for the build (replayed by `--fresh`), the lake file, and the kernels' big-number arithmetic for the imported certificates.
Not run: `leanchecker` module by module on the imported libraries (done in their audits; here they are covered by `--fresh`), `lake exe cache`, `lake update`.
At the end: frozen files and sources unchanged, no file under `palprimes/` or the dev packages newer than the start of the audit, no process left.

**8. Numerics.** `KappaP` has no generated certificate and no `decide +kernel`; plain `decide` occurs only in `TestStatements`. Its finite computations are small `norm_num` evaluations: the digit weights
of bases 3 and 4 (C01, C03: e.g. ∫|G|⁴ = 939/5000 < 1/4 in base 4), the Fejér rate τ₀⁴⁰b²⁷ ≤ 1 for b ≥ 5 (C06) and the exponents.
The **imported** libraries do contain kernel certificates: `decide +kernel` in the closure occurs on `B3High` 36, `Omega3` 26, `Palprimes` 6, `B3Block` 1,
`B4Block` 1 lines. So "no certificates" is true of the new package only. Constants from imports: base 3 degree 14, rate 0.6801
(`B3High.main`); base 4 degree 6, exponent 0.999, rate 0.687 (`B4Block.main`); b ≥ 5 exponent 1 − b^{−6} (`KappaOmega2`), rate 27/40.
Slack of the level condition 85/167 < 0.37ρ + 0.26p, recomputed exactly from the Lean constants: 0.002358 (b = 3, ρ = 0.68, p ≥ 0.999), 0.004948 (b = 4), 0.000751 (b = 5, increasing to 0.000768).
The reviewer's numbers are **confirmed**. The slack is an input of Lean proofs (`Skeleton.baseData`, C06), not a side claim.

## Remarks
- **R1. Known weaknesses confirmed.** (a) T1's counting form has prime factors > x^{1/167}, the published κ = 7/10 one x^{1/100}; also 2^m W is smaller, so neither counting
  form implies the other in an obvious way. (b) Both counting forms are below the expected order (b^m W/log x and b^{N+f}/log x) by a factor (b/2)^m or (b/2)^{N−f}, a power of x, for
  every b ≥ 3. (c) Odd lengths only. The infinitude forms say nothing about the length.
- **R2. Further limits a reader should know.** c and N₀ are not computed. Base 2 is not covered. The bound on the prime factors is in the counting forms only. T2 is
  about integers near palindromes: it does not say that a positive proportion of palindromes have such a neighbour (the base-2 Ω ≤ 3 statement does).
  It gives no Ω ≤ 2 result for true palindromes. I did not check novelty.
- **R3. Stale documents in the package.** `README.md` still said "design only … 63 items are placeholders" and that nobody else has read the statements; `STATEMENT_REVIEW.md` said "proved only when".
  (Corrected in `notes/kappap/` when the library was moved here.)
- **R4. Scripts.** The macro loophole is closed. Remaining: the forbidden-word scan for macros covers only the items, and `frozen.sha256` and `scripts/` protect themselves only through the checksums kept outside
  (which agree). Irrelevant for this verdict, which does not rest on these scripts.
- **R5. Packaging.** No Lake build of the package existed. With `allowNonModules = true` and all libraries in one package it builds with plain `lake build` (`pkg/lakefile.toml`), import depth 26, no stack overflow.
  `B3Level` and `B4Level` cannot be imported together according to the README (not tested); this matters for integration.
  (In this repository `B4Level` uses the sieve files of `B3Level`, and `SmallBases.Final` imports both together with `KappaP`.)

The wording of the rows in the main `README.md` is the auditor's.

## On the integrated branch
Run on 2026-12-07 in a fresh clone on the branch `omega2-near-results` (tree `18dbef3` of `lean/`), by the agent who moved the library, with the Mathlib packages copied from an
earlier clone and no build products of the project. Each run in a scope with 32 GB, no swap, at most 8 cores.

| Check | Result | Wall |
|---|---|---|
| Rebuild of `KappaP` and its closure outside Mathlib (`lake build KappaP`) | **success**: 472 modules from source, the 70 of `KappaP` with challenge and solution, and the 400 it imports. Two runs: the first stopped at `R2Sieve` because a comment of that file was edited while it ran; the second built the rest | 571 + 107 s |
| The rest of the default build (`lake build Palprimes`, then `lake build`) | **success**: 320 modules from source, among them `SmallBases.OmegaTwo` and `SmallBases.Final`; `KappaP`, `B3Level` and `B4Level` are imported together without a clash | 1340 + 252 s |
| `scripts/smallbases/check.sh` | **pass**: 59 of 59 public theorems (11 of them new) use `propext`, `Classical.choice`, `Quot.sound` only; source scan of 403 files clean | 23 s |
| `leanchecker`, explicit module names | **accepted**: 73 modules (71 of `KappaP`, `SmallBases.OmegaTwo`, `SmallBases.Final`), no output | 332 s |
| `lake comparator --config KappaP/Audit/comparator.json` (Lean's default kernel only) | **accepted**: 5 statements, "Your solution is okay!" | 524 s |

Not run on the branch: `leanchecker-paranoid`, `leanchecker --fresh`, the comparator in paranoid mode (the five other kernels), the other comparators of the repository, whose theorems
this branch does not change.
