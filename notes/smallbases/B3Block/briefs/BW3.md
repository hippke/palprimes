# Item BW3  (tag E, about 100 lines)

Package: `b3block/main/`. Prove one statement. Write only `B3Block/Items/BW3.lean` (helper files `B3Block/Items/BW3_<name>.lean` are allowed):
```lean
import B3Block.Statements
namespace B3Block.BW3   -- helper lemmas go here, so that names of different items do not clash
open B3Block Finset
end B3Block.BW3

theorem B3Block.itemBW3 : B3Block.ItemBW3 := by
  ...            -- `unfold B3Block.ItemBW3` or `intro ...` first
```
Iterate: `scripts/L.sh B3Block/Items/BW3.lean`. Done when `scripts/check_item.sh BW3` prints PASS.

## Statement (frozen, in `B3Block/Statements.lean`)
```lean
def ItemBW3 : Prop := NormCond (H := 8) zW3 phiW thW (61 / 45) ∧ NormCond (H := 8) zW3 phiW thW (13 / 8)
```

## Definitions used (from `B3Block/Defs.lean`, `Data.lean`, `Statements.lean`; namespace B3Block)
```lean
/-- Condition (B) of BT 4.1 at the exponent `p`, with `θ₁ = q₀ e^{ε₁}` (real powers). -/
def NormCond {H : ℕ} (z φ : Fin (H + 1) → ℝ) (θ₁ p : ℝ) : Prop :=
  ∑ k, |z k| ^ p * Real.exp ((p - 1) * φ k) ≤ θ₁ ^ (p - 1)

/-- `q₀` (BT 1.1). -/
@[irreducible] noncomputable def q0 : ℝ := 475009631643254 / 1000000000000000

/-- Carry weights `φ_k`: 12/5 at `k = 7, 8`, 0 elsewhere. -/
noncomputable def phiW : Fin 9 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 12 / 5, 12 / 5]

/-- `θ₁ = q₀ e^{ε₁}`, `ε₁ = 0.004`. -/
noncomputable def thW : ℝ := q0 * Real.exp (4 / 1000)

noncomputable def zW3 : Fin 9 → ℝ :=
  ![9180459 / 1000000000, -715775787 / 20000000000, 45942297 / 2500000000, 1536136803 / 10000000000, 2677793883 / 4000000000, 321956097 / 2000000000, 506645331 / 20000000000, -21141057 / 10000000000, 7980399 / 5000000000]
```

## Proof sketch
The proof is generated: `scripts/gen_B.sh BW3 > B3Block/Items/BW3.lean`, then `scripts/check_item.sh BW3`. Already installed by the designer (see logs/). Method: |z_k|^(a/b) ≤ r follows from the rational inequality |z_k|^a ≤ r^b; e^{ε₁} ≥ 1 + ε₁ + ε₁²/2; e ≤ 2.7182818286.

## Mathlib names (all exist in this Mathlib)
`Real.pow_rpow_inv_natCast`, `Real.quadratic_le_exp_of_nonneg`, `Real.exp_one_lt_d9`, `Real.exp_one_rpow`

## Rules and traps
- Import only Mathlib, `B3Block.Statements` and your own helpers; never another item or a Skel file (you may copy a lemma from one). Do not edit frozen files. No `sorry`, `axiom`, `native_decide`; `decide +kernel` is allowed. If the statement looks false, stop and report a counterexample.
- Run Lean only through `scripts/L.sh` and `scripts/check_item.sh` (they set the 16 GB memory limit). rc 143 or 137 means out of memory.
- `types`, `q0`, `eta0`, `dlt` are irreducible: `unfold types`, `unfold q0`. `simp [types]` works. Never evaluate over `Fin 200`; prove it for a variable n first.
- Powers with exponent > 256: `set_option exponentiation.threshold 5000`. `Fin 9` is `Fin (8 + 1)` by rfl.
- This Mathlib is recent: `Finset.prod_le_prod₀`, `Finset.prod_le_one₀` for reals; `ite_eq_left`/`ite_eq_right` for `if_pos`/`if_neg`; `Finset.notMem_*`; `push Not`. Sources: `lean/.lake/packages/mathlib/Mathlib/` (read-only; grep before you trust a name).
- Paper source, only if needed: `b3_block_2026-12-06/r8a_block_theorem_writeup/BLOCK_THEOREM.md` section 4.2, [V1B] (generated proof).
