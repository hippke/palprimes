import B3Block.Statements

namespace B3Block.N06
open B3Block Finset

end B3Block.N06

theorem B3Block.itemN06 : B3Block.ItemN06 := by
  intro ι _ _ y hy
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hw0 : ∀ i ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ ((Fintype.card ι : ℝ))⁻¹ := fun _ _ => by
    positivity
  have hw1 : ∑ i ∈ (Finset.univ : Finset ι), ((Fintype.card ι : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  have hmem : ∀ i ∈ (Finset.univ : Finset ι), y i ∈ Set.Ioi (0 : ℝ) := fun i _ => hy i
  simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw0 hw1 hmem
