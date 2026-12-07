import B3Block.Statements

namespace B3Block.C13
open B3Block Finset

end B3Block.C13

theorem B3Block.itemC13 : B3Block.ItemC13 := by
  intro H β d
  constructor
  · simp only [rho]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    have hiff : ((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) = -d ↔ ((l : ℕ) : ℤ) - ((k : ℕ) : ℤ) = d := by
      omega
    simp only [hiff, mul_comm (β k) (β l)]
  · unfold rho
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    split_ifs <;> simp [Real.sqrt_nonneg]
