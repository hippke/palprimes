import B3Level.Statements
import Palprimes.ExpSum.Collision

namespace B3Level.G02
open B3Level B3Block Finset

/-- `ee t + ee (-t) = 2 cos (2πt)` (copied from `Omega3.q2_ee_cos`). -/
lemma ee_add_neg_eq (t : ℝ) :
    Palprimes.ee t + Palprimes.ee (-t) = ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by
  unfold Palprimes.ee
  have h1 : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 * (Real.pi : ℂ) * Complex.I * ((-t : ℝ) : ℂ)) = (-((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- The closed form `G(t) = e(t) (2/5 + 3/5 cos 2πt)`. -/
lemma gg_closed (t : ℝ) :
    Omega3.Gg 3 g3 t = Palprimes.ee t * ((2 / 5 + 3 / 5 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by
  have hA : Palprimes.ee (2 * t) = Palprimes.ee t * Palprimes.ee t := by
    rw [← Palprimes.ee_add, two_mul]
  have hB : Palprimes.ee t * Palprimes.ee (-t) = 1 := by
    rw [← Palprimes.ee_add]; simp [Palprimes.ee_zero]
  have hC := ee_add_neg_eq t
  have g0 : g3 0 = 3 / 10 := by norm_num [g3]
  have g1 : g3 1 = 2 / 5 := by norm_num [g3]
  have g2 : g3 2 = 3 / 10 := by norm_num [g3]
  unfold Omega3.Gg
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_mul, one_mul, Palprimes.ee_zero, g0, g1, g2, zero_add]
  generalize Real.cos (2 * Real.pi * t) = c at hC ⊢
  push_cast at hC ⊢
  linear_combination (3 / 10 : ℂ) * hA + (3 / 10 : ℂ) * Palprimes.ee t * hC - (3 / 10 : ℂ) * hB

end B3Level.G02

theorem B3Level.itemG02 : B3Level.ItemG02 := by
  intro t
  rw [B3Level.G02.gg_closed, norm_mul, Palprimes.norm_ee, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rfl
