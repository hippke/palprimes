import B3Block.Statements
set_option linter.style.longLine false
set_option exponentiation.threshold 5000
namespace B3Block

theorem rpow_up {x r : ℝ} (a b : ℕ) (hb : 0 < b) (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ^ a ≤ r ^ b) :
    x ^ ((a : ℝ) / (b : ℝ)) ≤ r := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  calc (x ^ a) ^ ((b : ℝ)⁻¹) ≤ (r ^ b) ^ ((b : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = r := Real.pow_rpow_inv_natCast hr hb.ne'

theorem rpow_down {x r : ℝ} (a b : ℕ) (hb : 0 < b) (hx : 0 ≤ x) (hr : 0 ≤ r) (h : r ^ b ≤ x ^ a) :
    r ≤ x ^ ((a : ℝ) / (b : ℝ)) := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  calc r = (r ^ b) ^ ((b : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hr hb.ne').symm
    _ ≤ (x ^ a) ^ ((b : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)

theorem sum9 (g : Fin (8 + 1) → ℝ) : ∑ k, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl

