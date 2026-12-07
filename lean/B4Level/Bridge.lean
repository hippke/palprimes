import B4Level.Defs
import B4Block.Statements

/-!
# From `B4Block` to `BlockStmt`

The only file, besides `Final.lean`, that imports `B4Block`. No item is used.
-/

set_option linter.style.longLine false

namespace B4Level

/-- The digit transforms of the two packages agree. -/
theorem gg_eq (y : ℝ) : Omega3.Gg 4 g4 y = B4Block.Gg y := by
  unfold Omega3.Gg B4Block.Gg
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hg : g4 (d : ℕ) = B4Block.gW d := by
    fin_cases d <;> norm_num [g4, B4Block.gW]
  rw [hg]
  unfold Palprimes.ee
  push_cast
  rfl

theorem blockHyp_of_isBlock4 (p ρ : ℝ) (H K : ℕ) (τ : (Fin K → ℤ) → ℝ) (h : B4Block.IsBlock4 p H K τ)
    (h0 : τ 0 ≤ (4 : ℝ) ^ (-ρ * (K : ℝ))) : BlockHyp p H K ρ := by
  refine ⟨τ, ⟨h.nonneg, h.supp, h.mass, h.symm⟩, fun y => ?_, h0⟩
  simp only [gg_eq]
  exact h.major y

theorem noCarry_iff : NoCarry ↔ B4Block.NoCarryB4 := Iff.rfl

/-- **The block of `B4Block`.** -/
theorem blockStmt_of (hB : B4Block.MainB4p) (hR : B4Block.NoCarryB4) : BlockStmt := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 235 := ⟨_, rfl⟩
  have h1 : 1 ≤ 10 ^ e := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨τ, hτ, -, h0, -⟩ := hB (120000 * 10 ^ e) (Dvd.intro _ rfl) (by rw [← he]; omega)
  exact ⟨hR, 120000 * 10 ^ e, by omega, blockHyp_of_isBlock4 _ _ _ _ τ hτ h0⟩

end B4Level
