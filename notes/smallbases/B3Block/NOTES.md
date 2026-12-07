# Notes: decisions and open questions (design agent, 2026-12-07)

## Decisions
1. **Laws as pairs.** `IsPair H n μ T`: coefficients μ and a real function T with ∑ μ(v) e^{iv·x} = T(x). Products, mixtures, permutations and sign changes are six short items, and T always has an explicit formula.
2. **No matrices.** The carry operator appears only through `runW g s l` (real-valued recursion along a word, zero when it leaves the seven relevant states) and `rowSum`. Submultiplicativity is C04.
3. **Sub-blocks** are `κ : Fin R → ℕ` with K = ∑ κ_i and `finSigmaFinEquiv`, so two lengths cost nothing in the skeleton. In `main1/main2` the variable K is replaced by `∑ κ_i` with `subst`.
4. **V_κ is replaced by its bound (κ+1)^H** everywhere; T02 is the only place where types are counted.
5. **Multinomials** enter only through T01, so T04 and C07 are pure statements about `Nat.multinomial`.
6. **Hypotheses inside items.** N02 (T05), N04 (N03), N07 (T13), N08 (N06 and `PermPair`, the conclusion of N07), C11 (C10), S01 (S03, S04), C04 (C15, C16, C17) take other items as hypotheses. All 75 can run in parallel.
7. **Irreducible definitions** `types`, `q0`, `eta0`, `dlt`: without this the elaborator tried to evaluate `types 2 200` and hit the recursion limit.
8. **Tile length as a variable** in SkelNear (`tile_log_gen`, `near_gen` with `b = 200` as a hypothesis): an earlier version with literal `Fin 200` used more than 16 GB.

## Revision of 2026-12-07 (orchestrator's decisions)
Rate 0.6739 with ε = 0.00404 and K ≥ 10^294 (was 0.6735, 0.0045, 10^290). MainTheorem2 and AU2-AU5, BU1-BU5, K09 dropped. T08, S01, C04 split, N07 uses T13.
`B3Block/Final.lean`, `scripts/check_final.sh`, `scripts/status.sh`, `scripts/gen_A.py` added; `check_item.sh` writes `logs/X.pass`. Briefs are self-contained.

## Checks made
- `lake build`: no errors. `#print axioms B3Block.skeleton`: propext, Classical.choice, Quot.sound. Every item occurs in the skeleton (grep for `I.X`).
- `scripts/sanity.py` (float and brute force, small cases): no violation. It covers T01-T03, T05, T08, T09, T11, T12, N01, N03-N05, N07, N09, N10, C01, C02, C06-C12, K01, K03, K04, K06-K08, K10. Not covered: the rest.
- `check_item.sh` was tested before the revision: it accepts a generated item and rejects `sorry`, an import of the skeleton, a wrong proof and a changed frozen file.
- Only generated items and K08 have been proved by the designer. A false statement among the others is possible: report it, do not patch it.
