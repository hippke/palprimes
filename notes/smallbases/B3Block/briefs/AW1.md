# Item AW1  (tag E, about 20 lines)

Package: `b3block/main/`. Prove one statement. Write only `B3Block/Items/AW1.lean` (helper files `B3Block/Items/AW1_<name>.lean` are allowed):
```lean
import B3Block.Statements
namespace B3Block.AW1   -- helper lemmas go here, so that names of different items do not clash
open B3Block Finset
end B3Block.AW1

theorem B3Block.itemAW1 : B3Block.ItemAW1 := by
  ...            -- `unfold B3Block.ItemAW1` or `intro ...` first
```
Iterate: `scripts/L.sh B3Block/Items/AW1.lean`. Done when `scripts/check_item.sh AW1` prints PASS.

## Statement (frozen, in `B3Block/Statements.lean`)
```lean
def ItemAW1 : Prop := Majorises QW1
```

## Definitions used (from `B3Block/Defs.lean`, `Data.lean`, `Statements.lean`; namespace B3Block)
```lean
noncomputable def QW1 (c : ℝ) : ℝ :=
  (5329 / 10000 : ℝ) +
  (1971 / 5000 : ℝ) * c +
  (729 / 10000 : ℝ) * c ^ 2

/-- `Q ≥ f` on `[-1, 1]`. -/
def Majorises (Q : ℝ → ℝ) : Prop := ∀ c : ℝ, -1 ≤ c → c ≤ 1 → |(2 / 5 : ℝ) + (3 / 5 : ℝ) * c| ≤ Q c
```

## Proof sketch
QW1 c = (0.73 + 0.27 c)². Q - f = (1-c)(0.1329 - 0.0729c) ≥ 0 and Q + f ≥ 0.0116: `rw [abs_le]; unfold QW1; constructor <;> nlinarith`.

## Mathlib names (all exist in this Mathlib)
`abs_le`

## Rules and traps
- Import only Mathlib, `B3Block.Statements` and your own helpers; never another item or a Skel file (you may copy a lemma from one). Do not edit frozen files. No `sorry`, `axiom`, `native_decide`; `decide +kernel` is allowed. If the statement looks false, stop and report a counterexample.
- Run Lean only through `scripts/L.sh` and `scripts/check_item.sh` (they set the 16 GB memory limit). rc 143 or 137 means out of memory.
- `types`, `q0`, `eta0`, `dlt` are irreducible: `unfold types`, `unfold q0`. `simp [types]` works. Never evaluate over `Fin 200`; prove it for a variable n first.
- Powers with exponent > 256: `set_option exponentiation.threshold 5000`. `Fin 9` is `Fin (8 + 1)` by rfl.
- This Mathlib is recent: `Finset.prod_le_prod₀`, `Finset.prod_le_one₀` for reals; `ite_eq_left`/`ite_eq_right` for `if_pos`/`if_neg`; `Finset.notMem_*`; `push Not`. Sources: `lean/.lake/packages/mathlib/Mathlib/` (read-only; grep before you trust a name).
- Paper source, only if needed: `b3_block_2026-12-06/r8a_block_theorem_writeup/BLOCK_THEOREM.md` section 4.2, W1; line 150.
