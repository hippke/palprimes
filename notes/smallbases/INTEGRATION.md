# How the base-3 and base-4 proofs were put into this repository (2026-12-07)

The five libraries were written as separate lake packages and moved here with unchanged module names and namespaces:
`b3block/main` → `lean/B3Block`, `high` → `B3High`, `level` → `B3Level`, `base4` → `B4Block`, `level4` → `B4Level`.
`lean/SmallBases` is new: the public theorems (`Base3.lean`, `Base4.lean`, `Final.lean`) and the comparator files (`Audit/`).

Changes to the moved files: the `#print axioms` lines are gone, comments about the old build are corrected, 25 deprecated names
are renamed (`if_pos` → `ite_eq_left` and the like), and `B4Level/Sieve` is removed: it was a copy of `B3Level/Sieve` with the
same declaration names, which cannot be imported together with the original. `B4Level` imports `B3Level.Sieve` instead.

The design documents in `B3Block/` to `B4Level/` next to this file are those of the separate packages. Their paths
(`b3block/...`, `scripts/check_final.sh`, `WORKER.md`) and remarks on building refer to that state.

## Lake: trace files and import depth

In the separate packages the last files were compiled with `lean -o`, because lake's `.trace` files grew to gigabytes and lake
overflowed its stack at import depth 22. The cause was neither the path dependencies nor the depth as such. Lake v4.37.0-rc1
warns at each `import Mathlib` in a file without a `module` header, and passes the warnings of a module on to its importers,
twice for each import, so the logs stored in the trace files double at every import level (for `Omega3.Items.M02_C`: 197,739
copies of five warnings, 41 MB; for `Omega3.Final` 1.5 GB). `allowNonModules = true` in `lean/lakefile.toml` switches the
warning off. The largest trace file of the new libraries is 22 kB, and `SmallBases.Audit.Solution`, which imports
`SmallBases.Final`, which imports `Omega3.Final` (depth 21), builds with lake. No file had to be restructured.
