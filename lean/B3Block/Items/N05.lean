import B3Block.Statements

namespace B3Block.N05
open B3Block Finset

end B3Block.N05

theorem B3Block.itemN05 : B3Block.ItemN05 := by
  intro k x hk
  have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
  have hneg_le_cos : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  have hk_range : -2 ≤ k ∧ k ≤ 2 := abs_le.mp hk
  rcases hk_range with ⟨hk1, hk2⟩
  interval_cases k
  · -- k = -2
    have hcos : Real.cos (((-2 : ℤ) : ℝ) * x) = 2 * Real.cos x ^ 2 - 1 := by
      push_cast
      rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.cos_neg, Real.cos_two_mul]
    rw [hcos, abs_of_nonneg (by nlinarith)]
    nlinarith
  · -- k = -1
    have hcos : Real.cos (((-1 : ℤ) : ℝ) * x) = Real.cos x := by
      push_cast
      rw [neg_one_mul, Real.cos_neg]
    rw [hcos, abs_of_nonneg (by linarith)]
    linarith
  · -- k = 0
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, sub_self, abs_zero]
    linarith
  · -- k = 1
    simp only [Int.cast_one, one_mul]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · -- k = 2
    have hcos : Real.cos (((2 : ℤ) : ℝ) * x) = 2 * Real.cos x ^ 2 - 1 := by
      push_cast
      rw [Real.cos_two_mul]
    rw [hcos, abs_of_nonneg (by nlinarith)]
    nlinarith
