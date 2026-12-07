# Notes (decisions)

- **Interface `MajStmt`.** It separates the block (B items) from the analytic part (C, Q items). A later block of another shape only has to deliver `BlockHyp`; nothing else changes.
- **`Ext` instead of imports.** The skeleton takes the Omega3 items and the sieve as hypotheses (`structure Ext`), so it stays at import depth 12 or so. `FinalExt.lean` proves `ext : Ext`. Omega3's items M02, M10 are at import depth 20, and
  Lake traces grow with the depth (1.5 GB for `Omega3.Final`, stack overflow at depth 22). So `FinalExt` and `Final` are compiled by `lake env lean -o` (as item 0232 did), never by `lake build`.
- **Copied code.** `B3Level/Sieve/S0194.lean`, `S0232.lean`, `AbsCount.lean` are `L0194/Statements.lean`, `L0232/Statements.lean`, `L0232/AbsCount.lean` of board item 0232 (`board/archive/P3_0232_.../P0232`), verbatim except for one import line each in the
  last two. A path dependency on a board archive folder was avoided because Lake might write there.
- **Elementary targets.** `palSet`, `palWeight`, `wA`, `xN` are defined without Palprimes or Omega3; items D01–D03 connect them.
- `scripts/gen_briefs.py` + `brief_texts.py` generate `briefs/`; the lemma names in the briefs were checked with `#check`.
- The builds of this package wrote nothing into `../main` or `palprimes` (checked by file times).
