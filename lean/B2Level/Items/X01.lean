import B2Level.Statements

set_option linter.style.longLine false

open Finset

namespace B2Level.X01

/-- The two-term sum: `e(0) + e(t) = E · 2cos(πt)` with `E = exp(iπt)`. -/
lemma sum_eq (t : ℝ) :
    ∑ d ∈ range 2, Palprimes.ee ((d : ℝ) * t) =
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) * ((2 * Real.cos (Real.pi * t) : ℝ) : ℂ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Palprimes.ee (((0 : ℕ) : ℝ) * t) = 1 := by
    simp [Palprimes.ee]
  have h1 : Palprimes.ee (((1 : ℕ) : ℝ) * t) =
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) * Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    unfold Palprimes.ee
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : ((2 * Real.cos (Real.pi * t) : ℝ) : ℂ) =
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) + Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rw [Complex.two_cos]
  have hinv : Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) * Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show ((Real.pi * t : ℝ) : ℂ) * Complex.I + -((Real.pi * t : ℝ) : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  rw [h0, h1, h2, mul_add, hinv]
  ring

/-- `|φ_2(t)| = 2 |cos(πt)|`. -/
lemma phi_eq (t : ℝ) : Palprimes.phiB 2 t = 2 * |Real.cos (Real.pi * t)| := by
  unfold Palprimes.phiB
  rw [sum_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]

end B2Level.X01

theorem B2Level.itemX01 : B2Level.ItemX01 := by
  intro t
  rw [Palprimes.psiB, B2Level.X01.phi_eq]
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2]
  have hf : B2Level.f2 (2 * Real.pi * t) = |Real.cos (Real.pi * t)| := by
    unfold B2Level.f2
    congr 2
    ring
  rw [hf]
  have : (2 * |Real.cos (Real.pi * t)| / 2) ^ 2 = |Real.cos (Real.pi * t)| ^ 2 := by ring
  rw [this, Real.sqrt_sq (abs_nonneg _)]
