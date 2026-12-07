import B3Block.Statements

namespace B3Block.T09
open B3Block Finset

end B3Block.T09

theorem B3Block.itemT09 : B3Block.ItemT09 := by
  intro H n m x
  unfold typeT typeS
  let a : (Fin n → Fin (H + 1)) → ℝ := fun ζ => ∑ j, ((ζ j : ℕ) : ℝ) * x j
  have hnorm :
      ‖(clsN n m : ℂ)⁻¹ * ∑ ζ ∈ cls n m, Complex.exp (((a ζ : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        (clsN n m ^ 2)⁻¹ * ‖∑ ζ ∈ cls n m, Complex.exp (((a ζ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real]
    have hnonneg : 0 ≤ clsN n m := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hnonneg, inv_pow]
  rw [hnorm]
  congr 1
  let Z : ℂ := ∑ ζ ∈ cls n m, Complex.exp (((a ζ : ℝ) : ℂ) * Complex.I)
  have hre : Z.re = ∑ ζ ∈ cls n m, Real.cos (a ζ) := by
    change (∑ ζ ∈ cls n m, Complex.exp (((a ζ : ℝ) : ℂ) * Complex.I)).re = _
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun ζ _ => Complex.exp_ofReal_mul_I_re (a ζ)
  have him : Z.im = ∑ ζ ∈ cls n m, Real.sin (a ζ) := by
    change (∑ ζ ∈ cls n m, Complex.exp (((a ζ : ℝ) : ℂ) * Complex.I)).im = _
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun ζ _ => Complex.exp_ofReal_mul_I_im (a ζ)
  change ‖Z‖ ^ 2 = _
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Real.cos_sub]
  congr 1
  simp only [a, ← Finset.sum_sub_distrib, ← sub_mul]
