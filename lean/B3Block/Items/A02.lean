import B3Block.Statements

namespace B3Block.A02
open B3Block Finset

lemma cos_succ_add (a b : ℝ) : Real.cos (a + b) = 2 * Real.cos a * Real.cos b - Real.cos (a - b) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

end B3Block.A02

theorem B3Block.itemA02 : B3Block.ItemA02 := by
  intro θ
  have c2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have c3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have c4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [show (4 * θ : ℝ) = 2 * (2 * θ) by ring, Real.cos_two_mul, c2]
    ring
  have c5 : Real.cos (5 * θ) = 16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ := by
    rw [show (5 * θ : ℝ) = 4 * θ + θ by ring, B3Block.A02.cos_succ_add,
      show (4 * θ - θ : ℝ) = 3 * θ by ring, c4, c3]
    ring
  have c6 : Real.cos (6 * θ) = 32 * Real.cos θ ^ 6 - 48 * Real.cos θ ^ 4 + 18 * Real.cos θ ^ 2 - 1 := by
    rw [show (6 * θ : ℝ) = 2 * (3 * θ) by ring, Real.cos_two_mul, c3]
    ring
  have c7 : Real.cos (7 * θ) = 64 * Real.cos θ ^ 7 - 112 * Real.cos θ ^ 5 + 56 * Real.cos θ ^ 3 - 7 * Real.cos θ := by
    rw [show (7 * θ : ℝ) = 6 * θ + θ by ring, B3Block.A02.cos_succ_add,
      show (6 * θ - θ : ℝ) = 5 * θ by ring, c6, c5]
    ring
  have c8 : Real.cos (8 * θ) = 128 * Real.cos θ ^ 8 - 256 * Real.cos θ ^ 6 + 160 * Real.cos θ ^ 4 - 32 * Real.cos θ ^ 2 + 1 := by
    rw [show (8 * θ : ℝ) = 2 * (4 * θ) by ring, Real.cos_two_mul, c4]
    ring
  exact ⟨c2, c3, c4, c5, c6, c7, c8⟩
