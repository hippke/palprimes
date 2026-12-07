# Notes (design agent, 2026-12-07)
- **No lake dependency on `B4Block`.** Items, skeleton and tests do not import it, so workers are independent of `../base4`, nothing is written there, and the import structure stays flat. No `_dep_base4` copy was made.
  `Bridge.lean` and `Final.lean` read the oleans of `B4DIR` (default `../base4`) through LEAN_PATH. `check_final.sh` refuses if a `B4Block` source is newer than `Final.olean`.
- `../base4` finished while I worked: its `Final.olean` exists (09:17). I did not rerun its check.
- **Ported items.** The twins were ported mechanically from `../level/B3Level/Items` (base 3 → 4, a few constants) to test the statements; those that compiled were kept as proofs. Not hand-proved anew.
- A dry run of `Final.lean` with `ItemR01` as a hypothesis is in `.lake/check/Dry.lean`.
