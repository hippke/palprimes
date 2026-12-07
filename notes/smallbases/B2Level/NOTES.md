# Notes (design agent, 2026-12-07; started see START)
- Read: PROOF.txt, REPORT.txt, level_theta, TL1/{PropC,Asymp}, B3High, B3Block, B4Level. verify_b2.py: PASS re-run.
- Plan: cut at tau = R0^(-theta2/3) Y^(2k) (so Palprimes.inner_term_le / ls_bound apply verbatim); small points by unnormalised sum over type tuples
  (no farTot, no K02/K03); constant block length kappa; h1 = 0.43536 in Lean (cert made at 0.4354351), eta = 2e-5, theta = 157/500.
- hTL of level_theta: R0 natural, Q in [R0,2R0] coprime to b, x^theta, (2^N)^(47/100) <= R0. Matches TL1 of PROOF.txt.
- DEVIATION: the very first lake build (no manifest yet) made lake run mathlib's post-update hook ('lake exe cache get'); it failed ('failed to fetch cache'), nothing newer found in palprimes/lean/.lake, ../main, ../high. Manifest then written by hand.
- **No `lake build` here.** lake hands the module-system warnings of the dependencies on, doubled at every import level: `SkelLad.trace` reached 1.5 GB and lake
  aborted with a stack overflow. `allowNonModules` in our lakefile does not silence the dependencies. Everything is built by `scripts/mk.py` (`lean -o`, sha256 chain);
  `lake env` only supplies LEAN_PATH. In the integrated public repository (allowNonModules everywhere) lake works.
- Cert: p0 = 1.0520 (P1), tau1 = 1/10 <-> p = 20/19; Lean margins: norm 2.5e-5, final 4.3e-5, [V4] 5e-4. Kernel: 41 s for everything.
- relStates = {|c|,|r| <= 9, 3 | c+r} minus +-(9,-9): 119 states (checked against the verifier's set).
- State 2026-12-07 (mid): Defs, Cert, Data, Statements, SkelPoly, SkelLad, SkelFar, SkelCarry, SkelTL, Skeleton compile (`B2Level.skeleton : AllItems -> LevelB2`,
  `skeleton_elem : AllItems -> LevelElem`). Installed: AP1-8, D01-D10, L03, L04, C01, C02, C04, C05, C10, C14-C17, F01. Open: C09, X01, X02, F02, F03, K01-K05.
- To do: sanity.py, TestStatements, Final, STATEMENT_REVIEW, BLUEPRINT, README, WORKER, briefs, scripts (check_item, check_final, status), frozen.sha256.
- **Design finished.** 40 items, 30 installed and checked (`logs/*.pass`), 10 open. `.lake/check/Dry.lean` (removed): Final.lean with `sorry` for the open items compiled, so the wiring of Final is right.
- In Final, `LevelB2`, `LevelElem`, `TL1B2` have no hypotheses.
- Every item occurs in the skeleton as `J.X` (grep).
- `Final.lean` is not frozen. Generators for the designer only: `scripts/gen_cert.py`, `gen_A.py`, `gen_briefs.py`, `sanity.py`.
