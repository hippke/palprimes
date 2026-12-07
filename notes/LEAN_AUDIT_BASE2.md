# Audit of the base-2 theorems (2026-12-07)

**Every check passed.** All six kernels accept the 22 theorems of the comparator challenge, 13 of them new. Not run: `lake exe cache get` of
the README (no network; the Mathlib packages were copied), and the comparators of the older libraries, which this branch does not change.

Audited commit: `48752ceb5152c5ef5f21437d32e0fc3a9a63960c` (branch `base2-level-and-dichotomy`, rebased on `98731a9`), Lean and Mathlib
v4.37.0-rc1 (Mathlib `31ce06ea`, the revision of `lake-manifest.json`). After the checks the branch was rebased once more, on `79658df`, which
changes two lines of `notes/LEAN_AUDIT_SMALLBASES.md` only: the audited commit became `9960535afda1c34359ec6bf3d2a38d67d2f9fa65`, with
the same `lean/` tree. Audit copy: a fresh clone with the branch's `lean/.lake/packages` and no build products of the project; `Palprimes` was
rebuilt here too, because the lake file differs from that of the sister audit. Procedure and machine as in `LEAN_AUDIT_SMALLBASES.md`,
on cores 8 to 19. Peak memory: `cg` = `memory.peak` of the scope, `RSS` = summed RSS of the process tree (counts shared olean
pages several times). The check lanes ran at the same time, so their wall times are upper bounds.

| Check | Result | Wall | Peak memory |
|---|---|---|---|
| 1a. Rebuild `Palprimes` (`LEAN_NUM_THREADS=3`) | **success**: 244 modules from source. Slowest: `TL1.LevelTheta` 286 s, `Major2D.B3Tab` 87 s, `Level.Level` 79 s | 1555 s | cg 30.5 GB (RSS 32.2 GB) |
| 1b. Plain `lake build` (8 threads) | **success**: 451 modules from source (`Omega3` 128, `B3Block` 84, `B3High` 49, `B3Level` 36, `B4Block` 23, `B4Level` 27, `B2Level` 59, `B2Cons` 40, `SmallBases` 5), no Mathlib module rebuilt. Slowest: `B4Level.Items.L01` 119 s; of the new ones `B2Level.Items.AP5` 80 s, `AP4` 77 s, `AP3` 61 s, `B2Cons.Shape` 53 s | 577 s | cg 17.9 GB (RSS 49.3 GB) |
| 1c. `lake build` of the eight libraries (test and audit files), then `lake build` again | **success**; `SmallBases.Audit.Solution` (import depth 33) builds with lake in 3.4 s | 20 + 5 s | cg 4.0, 0.3 GB |
| 2. Source scan | **pass**, see below | – | – |
| 3. `#print axioms` | **pass**: `propext`, `Classical.choice`, `Quot.sound` for all 48 theorems of `scripts/axioms.lean`, and for 353 theorems: all public theorems of `SmallBases`, the 22 of `Audit/Solution.lean`, the final theorems and all items of the seven libraries (70 of them in `B2Level` and `B2Cons`). `scripts/smallbases/check.sh` passes | 2 + 3 + 8 s | cg 0.5 GB |
| 4. Challenge and non-triviality tests | **pass**, see below | 5 s | cg 0.8 GB |
| 5a. `leanchecker`, explicit module names, 2 at a time | **accepted**: all 108 modules of `B2Level`, `B2Cons` and `SmallBases`, exit 0, no output. Slowest: `B2Level.Items.D07` 13.5 s (finding 2 on `B2Level.Cert`) | 323 s | cg 30.5 GB |
| 5b. `leanchecker-paranoid`, the same | **accepted**: all 108 modules, exit 0, no output | 350 s | cg 33.5 GB |
| 5c. `leanchecker --fresh SmallBases.Final` | **accepted**, exit 0, no output: the closure (Mathlib, 241 `Palprimes`, 128 `Omega3` and 323 modules of the eight libraries) from an empty environment | 6202 s | cg 18.0 GB |
| 6. `lake comparator --config SmallBases/Audit/comparator.json --paranoid` (sandboxed) | **accepted**: 22 statements match, axioms whitelisted, all six kernels accept, "Your solution is okay!", exit 0 | 3213 s | cg 27.3 GB |

| Kernel | Verdict |
|---|---|
| Lean default | accepts |
| Lean paranoid | accepts |
| nanoda | accepts |
| lean4lean | accepts (76453 declarations) |
| con-leche | accepts (76456 declarations, `--verified`; peak 22.4 GiB with 20 workers) |
| con-ron | accepts (76456 declarations, `--verified`) |

## Source scan
All 332 files of the eight libraries, and the 369 modules of `Omega3` (128) and `Palprimes` (241) that they import, most of them through
`Palprimes.Omega4.Corollaries` (`B2Cons/SkelDich.lean`). The closure imports nothing else but Mathlib.
- No active `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`, `debug.*`,
  `reduceBool`, `trustCompiler`, `initialize`, `import all`, `elab`, `run_cmd`, `#eval`, `csimp`, `simproc`. The only `sorry`s are the
  22 of the challenge; the other hits are words in comments of the old libraries.
- `B2Level`, `B2Cons`: no macro or notation; one instance (`DecidablePred BinPal`), one `@[irreducible]`.
- `set_option` in the new libraries: `linter.*` (48) and `maxHeartbeats` (20) only.
- `decide +kernel`: `B2Level` 41 (17 of them in `TestStatements`), `B2Cons` 15 (14 in `TestStatements`), `SmallBases` 0. In the
  imported old libraries 394, most of them in the certificates of the Ω ≤ 4 theorem.
- Each hit is listed in the log. `allowNonModules` is as judged in `LEAN_AUDIT_SMALLBASES.md`.

## Challenge
`SmallBases/Audit/Challenge.lean` imports Mathlib only. The nine old entries are unchanged. The 13 new ones mean what the README says:
- Palindrome: `(Nat.digits 2 n).reverse = Nat.digits 2 n`. `IsAtMostAlmostPrime k n` is `n ≠ 0 ∧ Ω n ≤ k`, `IsAlmostPrime k n` is
  `n ≠ 0 ∧ Ω n = k`, with Ω the length of the list of prime factors, so with multiplicity.
- First dichotomy: the bounds n^{48/125} on each prime factor and n^{31/100} on each divisor with Ω = 2 (so also on squares p²)
  belong to the alternative Ω = 4 only, and the disjunction is inside the set: the theorem does not say which case occurs infinitely often.
- Second dichotomy: every prime factor > n^{157/2000} in both alternatives; "among any three" is written as: each divisor with Ω = 3 has a
  prime factor > n^{7/25}. Ω ≤ 4: every prime factor > n^{1/8}. The counting forms have ≥ x^{157/2000} and ≥ x^{1/8}, x = 2^{2N+1}.
- Almost-palindromes: `n / 2^f = m / 2^f` with f = ⌊L/50⌋, L the number of binary digits of n, m a palindrome. The second form says the same
  digit by digit, with m of the same length. Position 0 of `Nat.digits` is the lowest bit, so the free bits are the lowest ones.
- Near-palindromes: it is the palindromes m that are counted (2^N of them have 2N + 1 digits); n is any integer with Ω ≤ 3.
- Quantifiers: `∃ c > 0, ∃ N₀, ∀ N ≥ N₀` (δ and η likewise; η depends on c₀), so no constant depends on N.
- The level is stated for every θ ≤ 157/500 (for θ < 0 the sum is empty, harmless). `level_base2` is not in the challenge because it uses
  `Palprimes.piStar`; its elementary form is.

Tests in the audit copy (`audit_logs_base2/nontrivial.lean`): the sets in integers. First dichotomy: 189 = 3³·7 is in by the second
alternative only; the palindromes 297 = 3³·11 (a factor too large), 16095 = 3·5·29·37 (3·5 too small) and 891 (Ω = 5) are out. Second: 693 is in
with Ω = 4, 189 is out. Ω ≤ 4: 693 in, 16095 out. Almost-palindromes with one free bit: 2⁵⁰ agrees with a palindrome, 2⁵⁰ + 2 and
2⁵⁰ + 4 with none. No n with Ω ≤ 3 is within 2m^{1/50} of the palindrome m = 73073. There are 2^N palindromes with 2N + 1 digits
(N ≤ 5), and c·2^N/N → ∞.

## Commands
Run in `lean/` of the audit copy, each in the scope of `run_capped.sh` (48 GB, no swap, cores 8 to 19).
```bash
LEAN_NUM_THREADS=3 lake build Palprimes && lake build
lake build B3Block B3High B3Level B4Block B4Level B2Level B2Cons SmallBases
lake env lean scripts/axioms.lean; bash scripts/smallbases/check.sh
python3 source_scan.py
lake env leanchecker MODULE; lake env leanchecker-paranoid MODULE   # for each of the 108 in modules_check.txt (lc_lane.sh)
lake env leanchecker --fresh SmallBases.Final
lake comparator --config SmallBases/Audit/comparator.json --paranoid
```
Scripts and small logs: `notes/smallbases/audit_logs_base2/`. `summary.txt` has one line per step; `lc.txt` and `lcp.txt` one per module;
`comp_smallbases.log` is reduced to the progress lines.

## Findings
1. **The base-2 theorems do not inherit the con-ron problem of the Ω ≤ 4 theorem.** Their modules import the Ω ≤ 4 library with its large
   certificates, but the export (76453 declarations) has little beyond that of the bases 3 and 4 (73910), and con-ron accepts it.
   `leanchecker --fresh SmallBases.Final` does replay those certificates and takes correspondingly longer than on the branch below.
2. **`leanchecker B2Level.Cert` took 31 GB**, far more than any other module (below 6 GB). The module has only four small definitions;
   probably the name also selects `B2Level.Cert.P1` to `P8`, which are then loaded in parallel. Not investigated further.
3. **`BASE2.md` against code:** names, exponents and counts agree. Its paragraph "Why not Ω ≤ 3" does not: the cap 0.3257 is not proved for
   the actual sums, and 0.3327 is now 0.3323 with a narrower scope. The README has the corrected form.
4. **Line counts:** `B2Level` 7519 lines in 60 modules, `B2Cons` 7381 in 41, `SmallBases` 976 in 7.
5. Residual trust: the kernels' big-number arithmetic for `decide +kernel`, checked by all six kernels.
