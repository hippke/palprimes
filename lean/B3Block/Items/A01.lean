import B3Block.Statements

namespace B3Block.A01
open B3Block Finset
end B3Block.A01

theorem B3Block.itemA01 : B3Block.ItemA01 := by
  intro H z θ
  unfold B3Block.trigP
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (∑ k : Fin (H + 1), (z k : ℂ) * Complex.exp (((((k : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)).re =
      ∑ k : Fin (H + 1), z k * Real.cos (((k : ℕ) : ℝ) * θ) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have him : (∑ k : Fin (H + 1), (z k : ℂ) * Complex.exp (((((k : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)).im =
      ∑ k : Fin (H + 1), z k * Real.sin (((k : ℕ) : ℝ) * θ) := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [sub_mul, Real.cos_sub]
  ring
