# Notes: decisions (design agent, 2026-12-07)

1. **`../main` is used directly** as a path dependency. `lake build` here replays its build and writes nothing there (checked with `find -newer` after the first builds). No `_dep_main` copy.
2. **h₁ = 0.7472 in Lean, certificate made at 0.7473.** This turns R's margin of 7·10⁻⁸ into 6.4·10⁻⁵. The rate 0.6801 needs 0.747166.
3. **Common end points** of the p-intervals (1.1, 1.333, 1.421, 1.5415, 1.8155, 1.9295), inside R's overlaps. p = 1 is the separate item D09 (∑|z_k| = 1 for P1, exact equality).
4. **Charges are penalties `pen m = n·charge(m/n)`.** `chargeL` is the minimum of g over the levels that fit, and the universal g if none does.
5. **η₀ = 10⁻¹³⁰** instead of 1/N₀: a plain number makes δ and the size of K explicit. K ≥ 10^556 instead of R's 10^566.
6. **1 - T_far ≤ 5H² S** (the `B3Block` lemma) instead of R's 2.5 H² S; hence α = 1/200000 instead of 1/100000.
7. **K02 is general** (largest class over all types, charge ≤ 0.9) instead of BT's special digits.
8. **expLo uses (2-t)/(2+t)** because `Real.exp_le_two_add_div_two_sub` is in Mathlib. Power 1024, since 256 costs a margin of 6·10⁻⁵.

## Checks made
- `lake build`: no errors. `#print axioms B3High.skeleton`: propext, Classical.choice, Quot.sound.
- 24 installed items pass `scripts/check_item.sh` (`logs/*.pass`). Every item occurs in the skeleton (`J.X`).
- `scripts/sanity.py`: no violation. Not covered: L03, N02, C10 (its integer part is D08), and the copied items.
- The 13 open statements are unproved; a false one is possible: report it, do not patch it.

## Deviations from the brief
- More than 6 threads once (about 14 s: one Bernstein item before `LEAN_NUM_THREADS` was set). `check_item.sh` sets no thread limit.
- The designer's Python generators ran without `-I` (they import each other).
