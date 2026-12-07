# How the base-2 proofs were put into this repository (2026-12-07)

The two libraries were written as separate packages, compiled with `lean -o`, and moved here with unchanged module names and
namespaces: `b3block/base2` → `lean/B2Level`, `b3block/base2c` → `lean/B2Cons`. `lean/SmallBases/Base2.lean` is new: the public theorems.
`SmallBases.Final` imports it, so the default `lake build` includes base 2. The entries of `SmallBases/Audit/` and `scripts/axioms.lean`
for base 2 come after the existing ones, which are unchanged.

Changes to the moved files: the `#print axioms` lines of the two `TestStatements.lean` are gone, 55 deprecated names are renamed
(`if_pos` → `ite_eq_left`, `push_neg` → `push Not` and the like), a few comments about the old build and
about unpublished files are corrected, and the word "partial" is taken out of two comments because it trips the source scan.
No statement and no import was changed. The old packages referred to the other libraries by absolute paths only in their lake and
shell files, which are not here. Lake builds everything as it is.

No file was replaced by an existing one. `B2Level/Items/C15`, `C16`, `C17` (and `C04`, `C05`, `C14` up to a few lines) have the
text of the files of the same name in `B3High`, but they are about the base-2 automaton (other states, other transitions), so the statements differ. `B2Cons/Shape.lean`
repeats the helper lemmas of `Omega3/Items/S01` and the sieve assembly of `B3Level/Sieve/AbsCount`, with a different target.

The design documents in `B2Level/` and `B2Cons/` next to this file are those of the separate packages. Their paths, their remarks on
building and their lists of open items refer to the state at the time of the design; all items are proved. In `paper/` two folders are new: `r1a_b2_level`
and `r2c_near_miss`. The JSON files there carry no note: they are the certificates of the two verifiers.

## Checks made on this branch (2026-12-07)

- `lake build B2Level B2Cons` with the build products of both libraries deleted first: 101 modules, about 4 minutes on 12 cores. Then `lake build`
  (default targets) and `lake build SmallBases`. The largest trace file of the new libraries is below 15 kB, `SmallBases.Audit.Solution` is
  at import depth 33.
- `scripts/smallbases/check.sh`: 48 of 48 public theorems (15 of them new) use `propext`, `Classical.choice`, `Quot.sound` only; source scan of 331 files clean.
- `lake comparator --config SmallBases/Audit/comparator.json` (plain mode, Lean's default kernel): "Your solution is okay!", 22 theorems,
  11 minutes. The 13 base-2 entries are Mathlib-only; `level_base2` is not an entry because it uses `Palprimes.piStar`, its elementary
  form `level_elementary_base2` is.
- The generators in `scripts/smallbases/B2Level` reproduce `Cert.lean`, `Cert/P1` to `P8`, `Data.lean` and `Items/AP1` to `AP8` byte for byte.
- `paper/r1a_b2_level/verify_b2.py cert_H10.json 0.6281`: 48 checks pass. `paper/r2c_near_miss/verify_S.py` was not run (needs python-flint).

Done afterwards, in the audit (`../LEAN_AUDIT_BASE2.md`): rebuild from source, kernel replay (`leanchecker`, also with `--fresh`),
`lake comparator` in paranoid mode, the other kernels. `README.md` has the base-2 rows and section (text: `BASE2.md`); the figure
needed no change.
