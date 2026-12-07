# Item AW3  (tag E, about 150 lines)

Package: `b3block/main/`. Prove one statement. Write only `B3Block/Items/AW3.lean` (helper files `B3Block/Items/AW3_<name>.lean` are allowed):
```lean
import B3Block.Statements
namespace B3Block.AW3   -- helper lemmas go here, so that names of different items do not clash
open B3Block Finset
end B3Block.AW3

theorem B3Block.itemAW3 : B3Block.ItemAW3 := by
  ...            -- `unfold B3Block.ItemAW3` or `intro ...` first
```
Iterate: `scripts/L.sh B3Block/Items/AW3.lean`. Done when `scripts/check_item.sh AW3` prints PASS.

## Statement (frozen, in `B3Block/Statements.lean`)
```lean
def ItemAW3 : Prop := Majorises QW3
```

## Definitions used (from `B3Block/Defs.lean`, `Data.lean`, `Statements.lean`; namespace B3Block)
```lean
noncomputable def QW3 (c : ℝ) : ℝ :=
  (162337850862433525737 / 400000000000000000000 : ℝ) +
  (54291161313374771511 / 100000000000000000000 : ℝ) * c +
  (17915433671810385657 / 100000000000000000000 : ℝ) * c ^ 2 +
  (-2181646797518491623 / 12500000000000000000 : ℝ) * c ^ 3 +
  (-27673715564017371 / 12500000000000000000 : ℝ) * c ^ 4 +
  (525312694929910419 / 12500000000000000000 : ℝ) * c ^ 5 +
  (44066437113235077 / 3125000000000000000 : ℝ) * c ^ 6 +
  (-7653022444850643 / 781250000000000000 : ℝ) * c ^ 7 +
  (73263725823141 / 19531250000000000 : ℝ) * c ^ 8

/-- `Q ≥ f` on `[-1, 1]`. -/
def Majorises (Q : ℝ → ℝ) : Prop := ∀ c : ℝ, -1 ≤ c → c ≤ 1 → |(2 / 5 : ℝ) + (3 / 5 : ℝ) * c| ≤ Q c
```

## Proof sketch
The proof is generated: `python3 -I scripts/gen_A.py AW3 > B3Block/Items/AW3.lean`, then `scripts/check_item.sh AW3`. The designer compiled the output for all four polynomials. Method: on [-1,-2/3] show Q + (2/5 + 3c/5) ≥ 0, on [-2/3,1] show Q - (2/5 + 3c/5) ≥ 0; subdivide; on each cell the polynomial is written in the Bernstein basis with nonnegative coefficients (identity by `ring`, sign by `positivity`).

## Mathlib names (all exist in this Mathlib)
`abs_of_nonneg`, `abs_of_nonpos`

## Rules and traps
- Import only Mathlib, `B3Block.Statements` and your own helpers; never another item or a Skel file (you may copy a lemma from one). Do not edit frozen files. No `sorry`, `axiom`, `native_decide`; `decide +kernel` is allowed. If the statement looks false, stop and report a counterexample.
- Run Lean only through `scripts/L.sh` and `scripts/check_item.sh` (they set the 16 GB memory limit). rc 143 or 137 means out of memory.
- `types`, `q0`, `eta0`, `dlt` are irreducible: `unfold types`, `unfold q0`. `simp [types]` works. Never evaluate over `Fin 200`; prove it for a variable n first.
- Powers with exponent > 256: `set_option exponentiation.threshold 5000`. `Fin 9` is `Fin (8 + 1)` by rfl.
- This Mathlib is recent: `Finset.prod_le_prod₀`, `Finset.prod_le_one₀` for reals; `ite_eq_left`/`ite_eq_right` for `if_pos`/`if_neg`; `Finset.notMem_*`; `push Not`. Sources: `lean/.lake/packages/mathlib/Mathlib/` (read-only; grep before you trust a name).
- Paper source, only if needed: `b3_block_2026-12-06/r8a_block_theorem_writeup/BLOCK_THEOREM.md` section 4.2, polynomial W3 [V1A] (generated proof).
