# Notes (design agent, 2026-12-07)
1. **Dependency.** `../main` is used directly: lake finds it up to date; no file or time stamp there changed (compared before and after).
2. **Few files.** Lake's trace files double with every import level on top of a path dependency (0.3 MB Defs, 0.9 Statements, 2 Skeleton). So there is one definitions file and one skeleton file. A package on top should also stay flat, or compile its last files with `lean -o` (as `../level` does).
3. **Positivity facts `0 < τ 0` over `Fin 120`** made the elaborator unfold `Real.lt` down to the coefficients ("maximum recursion depth"); `tileMu4` is therefore made irreducible after its first lemma.
4. **Constants.** η₀ and δ are explicit powers of ten instead of being defined from the class size (B3Block), which makes the size items plain numerics.
5. Scripts set `LEAN_NUM_THREADS=2` (`check_final.sh`: 4). Before that was added, compiling A2 and A3 used 4 to 6 cores for a few seconds.
6. Checks: float or exact sanity tests of F01, F02, N02, N05, N10, K03, K06, K08, Q01, R01, W01 (no violation). The hand-written items are unproved.
