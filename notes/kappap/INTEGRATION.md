# How the library `KappaP` was put into this repository (2026-12-07)

The library was written as a separate package (`b3block/kappa2`), compiled with `lean -o`, and moved here with unchanged module names and namespaces:
`lean/KappaP`. New here: `lean/SmallBases/OmegaTwo.lean` (the public theorems; `SmallBases.Final` imports it, so the default `lake build` includes
the library) and `lean/KappaP/Audit/` (challenge and solution of the auditor, from the audit folder, under other module names). The entries of
`scripts/axioms.lean` come after the existing ones. `SmallBases/Audit/` is unchanged: the new theorems have their own comparator configuration, as
the κ = 7/10 theorems of `KappaOmega2` have.

Changes to the moved files: three comments (headers of `Final.lean` and `R2Sieve.lean`, the sources named in
`Defs.lean`), and the two `#print` lines at the end of `R2Sieve.lean` are gone. Nothing else: the deprecated names (`if_pos` and the like, about 200 warnings) are kept, so that the
proofs are those that were audited. The root file `KappaP.lean` of the package is not needed and was left out.

`KappaP` was written against the separate packages of `B3Block`, `B3High` and `B4Block`; the copies here differ from those in eight files, harmlessly
(renamed lemmas, a docstring, removed `#print axioms` lines). The audit lists them.

Checks made on this branch: `../LEAN_AUDIT_KAPPAP.md`, section "On the integrated branch".
