# Audit of the Ω ≤ 3 theorems in bases 3, 4 and every b ≥ 3 (2026-12-07)

**Every check of the new theorems passed.** All six kernels accept the nine theorems of the comparator
challenge. Not run: `lake exe cache get` of the README (no network; the Mathlib packages were copied).
The re-run of the Ω ≤ 4 comparator, an older theorem, did not finish: see the section "The other commands of the README".

Audited commit: `975e08a63cddae83e5138aebcc14c4e5eca0dc8a` (branch `omega3-bases-3-4`), Lean and Mathlib v4.37.0-rc1 (Mathlib
`31ce06ea`, the revision of `lake-manifest.json`). Audit copy: a fresh clone with the branch's `lean/.lake/packages`, no build
products of the project. Local machine, every process in a systemd scope with 48 GB and no swap, on cores 0 to 7.
Peak memory: `cg` = `memory.peak` of the scope, `RSS` = summed RSS of the process tree (counts shared olean pages several times).
The check lanes ran at the same time as the comparators, so their wall times are upper bounds.

| Check | Result | Wall | Peak memory |
|---|---|---|---|
| 1a. Rebuild `Palprimes` (`LEAN_NUM_THREADS=3`) | **success**: 244 modules from source, no Mathlib module rebuilt. Slowest: `TL1.LevelTheta` 310 s, `Major2D.B3Tab` 115 s, `Major2D.B2Light` 112 s, `Level.Level` 96 s | 2013 s | RSS 31.2 GB (cg not recorded) |
| 1b. Plain `lake build` (8 threads) | **success**: 351 modules from source (`Omega3` 128, `B3Block` 84, `B3High` 49, `B3Level` 36, `B4Block` 23, `B4Level` 27, `SmallBases` 4). Slowest: `B3Level.Items.L01` 119 s, `Omega3.SkelSieve` 118 s, `B4Level.Items.L01` 113 s | 447 s | cg 18.9 GB (last sample before the end; RSS 51.3 GB) |
| 1c. `lake build` of the six libraries (test and audit files), `Audit`, `Omega3` with its audit files, `KappaOmega2` | **success** | 11 + 7 + 8 + 323 s | cg 3.2, 1.2, 1.7, 18.9 GB |
| 2. Source scan | **pass**, see below | – | – |
| 3. `#print axioms` | **pass**: `propext`, `Classical.choice`, `Quot.sound` for all 33 theorems of `scripts/axioms.lean`, and for 238 theorems: all public theorems of `SmallBases`, the nine of `Audit/Solution.lean`, the final theorems and all 179 items of the five libraries. `scripts/smallbases/check.sh` passes | 2 + 3 + 7 s | cg 0.5 GB |
| 4. Challenge and non-triviality tests | **pass**, see below | 3 s | cg 0.5 GB |
| 5a. `leanchecker`, explicit module names, 2 at a time | **accepted**: all 230 modules of the six libraries, exit 0, no output. Slowest: `B3High.Items.AP6`, `AP7` 8.5 s | 437 s | cg 1.3 GB (RSS 8.6 GB) |
| 5b. `leanchecker-paranoid`, the same | **accepted**: all 230 modules, exit 0, no output. Slowest: `B3High.Items.AP6` 14 s | 528 s | cg 1.6 GB (RSS 8.8 GB) |
| 5c. `leanchecker --fresh SmallBases.Final` | **accepted**, exit 0, no output: the closure (Mathlib, 75 `Palprimes`, 128 `Omega3` and 223 new modules) from an empty environment | 1772 s | cg 11.1 GB |
| 6. `lake comparator --config SmallBases/Audit/comparator.json --paranoid` (sandboxed) | **accepted**: nine statements match, axioms whitelisted, all six kernels accept, "Your solution is okay!", exit 0 | 1967 s | cg 27.2 GB |

| Kernel | Verdict |
|---|---|
| Lean default | accepts |
| Lean paranoid | accepts |
| nanoda | accepts |
| lean4lean | accepts (73910 declarations) |
| con-leche | accepts (73913 declarations, `--verified`; peak 20.8 GiB with 20 workers) |
| con-ron | accepts (73913 declarations, `--verified`) |

## Source scan
All 230 files of the six libraries and the 203 modules of `Omega3` (128) and `Palprimes` (75) in their closure, whose sources are
unchanged since the earlier audits (`git diff origin/main`). The closure imports nothing else but Mathlib.
- No active `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`, `debug.*`,
  `reduceBool`, `trustCompiler`, `initialize`, `import all`, `elab`, `run_cmd`, `#eval`, `csimp`, `simproc`. The only `sorry`s are the
  nine of the challenge; the other hits are words in comments of the old libraries.
- New libraries: no macro, notation or instance. Attributes: `@[irreducible]` (10) and `attribute [irreducible] tileMu4`.
- Old libraries: one tactic macro (`cert_tac`, a `norm_num` call), `local notation3` in the vendored Selberg file (with
  `quotPrecheck false`), four `Decidable` instances, `@[simp]` (5), `attribute [fun_prop]`. None can affect soundness.
- `set_option`: `linter.*`, `maxHeartbeats`, `maxRecDepth`, `exponentiation.threshold`, `quotPrecheck` only (each line is in the log).
- `decide +kernel`: `B3Block` 4, `B3High` 50, `B3Level` 7, `B4Block` 1, `B4Level` 9 (31 of these 71 are in the `TestStatements` files,
  outside the closure of the theorems), old libraries 28.
- `allowNonModules = true` cannot affect soundness. In the Lake sources of the toolchain the value is read only in
  `fetchImportInfo` (`Lake/Build/Module.lean`), where it switches off one `logWarning`. It is not passed to `lean`.

## Challenge
`SmallBases/Audit/Challenge.lean` imports Mathlib only and states nine theorems: infinitely many, large factors and counting form,
in base 3, in base 4 and in every base b ≥ 3. They mean what the README says:
- Palindrome: `(Nat.digits b n).reverse = Nat.digits b n`, with no padding zeros. `Nat.IsAtMostAlmostPrime 3 n` unfolds to
  `n ≠ 0 ∧ Ω n ≤ 3`, with Ω the length of the list of prime factors, so with multiplicity.
- Counting forms: `∃ c > 0, ∃ N₀, ∀ N ≥ N₀`; c and N₀ do not depend on N. The set is written out (2N + 1 digits, coprime to 6, 60 or
  b³ − b), prime factors are `> x^{1/250}`, x = b^{2N+1}, the bounds are c(5/2)^N/N and c(10/3)^N/N.
- The counting form for every b ≥ 3 has (5/2)^N/log x. This is weaker than the base-4 form and than the b ≥ 5 form of `Omega3`
  (3^N/log x). The README quotes the separate, stronger forms, so there is no mismatch.
- The side results (blocks, levels, squares of primes) are not in the challenge. They are covered by checks 1, 3 and 5 (the replays),
  and their statements use definitions of the libraries, which were read and match the README.

Tests in the audit copy (`audit_logs/nontrivial.lean`): the unfoldings by `Iff.rfl`/`rfl`; palindromes outside the set (16 = 2⁴ in
base 3, 150 in base 4) and primes outside it; 0 is outside; members with Ω = 1, 2, 3; the counting sets at N = 1 are {13, 23} and
{17, 29, 59}; b³ − b is not truncated; c·r^N/N → ∞ for r > 1, so the bounds are not vacuous.

## Commands
Run in `lean/` of the audit copy. `run_capped.sh` is the scope wrapper
(`systemd-run --user --scope -p MemoryMax=48G -p MemorySwapMax=0 nice -n 10 timeout 14400 taskset -c 0-7`).
```bash
LEAN_NUM_THREADS=3 lake build Palprimes && lake build
lake build B3Block B3High B3Level B4Block B4Level SmallBases
lake env lean scripts/axioms.lean; bash scripts/smallbases/check.sh
python3 source_scan.py                                        # also writes modules_new.txt, the 230 explicit module names
lake env leanchecker MODULE; lake env leanchecker-paranoid MODULE   # for each of them (lc_lane.sh)
lake env leanchecker --fresh SmallBases.Final
lake comparator --config SmallBases/Audit/comparator.json --paranoid
```
Scripts and small logs: `notes/smallbases/audit_logs/`. `summary.txt` has one line per step; `lc.txt` and `lcp.txt` one per module;
`comp_smallbases.log` is reduced to the progress lines; `fresh.log` is not kept because it is empty.

## The other commands of the README
The older libraries are unchanged on this branch. Their commands were run again because the README lists them.

| Command | Result | Wall | Peak memory |
|---|---|---|---|
| `lake build Omega3 Omega3.Audit.Challenge Omega3.Audit.Solution && lake comparator --config Omega3/Audit/comparator.json --paranoid` | **accepted** by all six kernels, exit 0 | 1463 s | cg 26.9 GB |
| `lake build KappaOmega2 && lake comparator --config KappaOmega2/Audit/comparator.json --paranoid` | **accepted** by all six kernels, exit 0 | 879 s | cg 15.6 GB |
| `lake build Audit && lake comparator --config Audit/comparator.json --paranoid` (Ω ≤ 5 and Ω ≤ 4) | **stopped unfinished**, no failure: built and exported, statements and axioms match, Lean paranoid **accepts**; the run was stopped after two hours by a time limit of the session, during lean4lean. The other kernels were not reached. The verdicts of `LEAN_AUDIT.md` stand (there con-ron runs out of memory on these theorems). Nothing about the theorems of this audit depends on it | 2 h, stopped | – |

## Findings
1. **The stack overflow of lake at import depth 22 is gone.** `SmallBases.Final` is at depth 24 and `SmallBases.Audit.Solution` at 25, and
   both build with lake. The largest trace file of the build is 177 kB. The README sentence about it is removed.
2. **README against code:** names, paths, constants and exponents agree. The "350 AM–GM bounds" are the functionals of the degree-14
   certificate that are not settled by the trivial bound (of 448 entries; `audit_logs/rungs.lean`).
3. **Line counts:** `B3Block` 7951 lines in 85 modules, `B3High` 6048 in 50, `B3Level` 3891 in 37, `B4Block` 3087 in 24, `B4Level` 3178
   in 28, `SmallBases` 459 in 6; together 24.6k lines in 230 modules.
4. Residual trust: the kernels' big-number arithmetic for `decide +kernel`, now checked by all six kernels.
