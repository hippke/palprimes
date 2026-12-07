# Item AW5  (tag E, about 150 lines)

Package: `b3block/main/`. Prove one statement. Write only `B3Block/Items/AW5.lean` (helper files `B3Block/Items/AW5_<name>.lean` are allowed):
```lean
import B3Block.Statements
namespace B3Block.AW5   -- helper lemmas go here, so that names of different items do not clash
open B3Block Finset
end B3Block.AW5

theorem B3Block.itemAW5 : B3Block.ItemAW5 := by
  ...            -- `unfold B3Block.ItemAW5` or `intro ...` first
```
Iterate: `scripts/L.sh B3Block/Items/AW5.lean`. Done when `scripts/check_item.sh AW5` prints PASS.

## Statement (frozen, in `B3Block/Statements.lean`)
```lean
def ItemAW5 : Prop := Majorises QW5
```

## Definitions used (from `B3Block/Defs.lean`, `Data.lean`, `Statements.lean`; namespace B3Block)
```lean
noncomputable def QW5 (c : ℝ) : ℝ :=
  (160973853968973474477 / 400000000000000000000 : ℝ) +
  (5902836530984775729 / 10000000000000000000 : ℝ) * c +
  (-711763957857911967 / 20000000000000000000 : ℝ) * c ^ 2 +
  (4133894899687823853 / 25000000000000000000 : ℝ) * c ^ 3 +
  (424751985213093783 / 5000000000000000000 : ℝ) * c ^ 4 +
  (-9087769472393511909 / 12500000000000000000 : ℝ) * c ^ 5 +
  (2931074869105314459 / 6250000000000000000 : ℝ) * c ^ 6 +
  (290191498173526203 / 781250000000000000 : ℝ) * c ^ 7 +
  (-125263208181406707 / 390625000000000000 : ℝ) * c ^ 8

/-- `Q ≥ f` on `[-1, 1]`. -/
def Majorises (Q : ℝ → ℝ) : Prop := ∀ c : ℝ, -1 ≤ c → c ≤ 1 → |(2 / 5 : ℝ) + (3 / 5 : ℝ) * c| ≤ Q c
```

## Proof sketch
The proof is generated: `python3 -I scripts/gen_A.py AW5 > B3Block/Items/AW5.lean`, then `scripts/check_item.sh AW5`. The designer compiled the output for all four polynomials. Method: on [-1,-2/3] show Q + (2/5 + 3c/5) ≥ 0, on [-2/3,1] show Q - (2/5 + 3c/5) ≥ 0; subdivide; on each cell the polynomial is written in the Bernstein basis with nonnegative coefficients (identity by `ring`, sign by `positivity`).

## Mathlib names (all exist in this Mathlib)
`abs_of_nonneg`, `abs_of_nonpos`

## Rules and traps
- Import only Mathlib, `B3Block.Statements` and your own helpers; never another item or a Skel file (you may copy a lemma from one). Do not edit frozen files. No `sorry`, `axiom`, `native_decide`; `decide +kernel` is allowed. If the statement looks false, stop and report a counterexample.
- Run Lean only through `scripts/L.sh` and `scripts/check_item.sh` (they set the 16 GB memory limit). rc 143 or 137 means out of memory.
- `types`, `q0`, `eta0`, `dlt` are irreducible: `unfold types`, `unfold q0`. `simp [types]` works. Never evaluate over `Fin 200`; prove it for a variable n first.
- Powers with exponent > 256: `set_option exponentiation.threshold 5000`. `Fin 9` is `Fin (8 + 1)` by rfl.
- This Mathlib is recent: `Finset.prod_le_prod₀`, `Finset.prod_le_one₀` for reals; `ite_eq_left`/`ite_eq_right` for `if_pos`/`if_neg`; `Finset.notMem_*`; `push Not`. Sources: `lean/.lake/packages/mathlib/Mathlib/` (read-only; grep before you trust a name).
- Paper source, only if needed: `b3_block_2026-12-06/r8a_block_theorem_writeup/BLOCK_THEOREM.md` section 4.2, polynomial W5 [V1A] (generated proof).
