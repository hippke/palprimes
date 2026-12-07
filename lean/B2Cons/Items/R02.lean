import B2Cons.Statements

open Finset

namespace B2Cons.R02

/-- The summand of the double cosine sum. -/
noncomputable def ff (y : ℝ) (a b : ℕ) : ℝ := Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y)

/-- `cos x + cos (x - 2p) + cos (x + 2p) + cos x = 4 cos x cos² p`. -/
lemma quad (x p : ℝ) :
    Real.cos x + Real.cos (x - 2 * p) + Real.cos (x + 2 * p) + Real.cos x = 4 * Real.cos x * Real.cos p ^ 2 := by
  rw [Real.cos_add, Real.cos_sub]
  have h := Real.cos_two_mul p
  linear_combination (2 * Real.cos x) * h

/-- One doubling step of the double sum. -/
lemma step (m : ℕ) (y : ℝ) :
    ∑ a ∈ range (2 ^ (m + 1)), ∑ b ∈ range (2 ^ (m + 1)), ff y a b =
      4 * Real.cos (Real.pi * (2 ^ m * y)) ^ 2 * ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), ff y a b := by
  have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hpt : ∀ a b : ℕ, ff y a b + ff y a (2 ^ m + b) + ff y (2 ^ m + a) b + ff y (2 ^ m + a) (2 ^ m + b) =
      4 * Real.cos (Real.pi * (2 ^ m * y)) ^ 2 * ff y a b := by
    intro a b
    have h1 : ff y a (2 ^ m + b) = Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y - 2 * (Real.pi * (2 ^ m * y))) := by
      unfold ff; congr 1; push_cast; ring
    have h2 : ff y (2 ^ m + a) b = Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y + 2 * (Real.pi * (2 ^ m * y))) := by
      unfold ff; congr 1; push_cast; ring
    have h3 : ff y (2 ^ m + a) (2 ^ m + b) = Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y) := by
      unfold ff; congr 1; push_cast; ring
    have h0 : ff y a b = Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y) := rfl
    rw [h1, h2, h3, h0]
    linear_combination quad (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y) (Real.pi * (2 ^ m * y))
  rw [hM]
  simp only [Finset.sum_range_add, Finset.sum_add_distrib]
  have hsum : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m),
      (ff y a b + ff y a (2 ^ m + b) + ff y (2 ^ m + a) b + ff y (2 ^ m + a) (2 ^ m + b)) =
      ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), 4 * Real.cos (Real.pi * (2 ^ m * y)) ^ 2 * ff y a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b
  simp only [Finset.sum_add_distrib, Finset.mul_sum] at hsum ⊢
  linarith

end B2Cons.R02

theorem B2Cons.itemR02 : B2Cons.ItemR02 := by
  intro m y
  induction m with
  | zero => simp [B2Cons.fej]
  | succ m ih =>
    have hf : B2Cons.fej (m + 1) y = B2Cons.fej m y * Real.cos (Real.pi * (2 ^ m * y)) ^ 2 := by
      unfold B2Cons.fej; rw [Finset.prod_range_succ]
    have hS := B2Cons.R02.step m y
    have hS' : ∑ a ∈ range (2 ^ (m + 1)), ∑ b ∈ range (2 ^ (m + 1)),
        Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y) =
        4 * Real.cos (Real.pi * (2 ^ m * y)) ^ 2 * ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m),
          Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y) := hS
    rw [hf, ih, hS']
    rw [pow_succ]
    ring
