import B3Block.Statements

namespace B3Block.N01
open B3Block Finset

private lemma signAvg_cos {n : ℕ} (c : Fin n → ℝ) :
    ∑ e : Fin n → ℤˣ, ((2 : ℝ) ^ n)⁻¹ * Real.cos (∑ j, (((e j : ℤˣ) : ℤ) : ℝ) * c j) =
      ∏ j, Real.cos (c j) := by
  rw [← Finset.mul_sum]
  have hcos : ∀ e : Fin n → ℤˣ,
      Real.cos (∑ j, (((e j : ℤˣ) : ℤ) : ℝ) * c j) =
        (∏ j, Complex.exp ((((((e j : ℤˣ) : ℤ) : ℝ) * c j : ℝ) : ℂ) * Complex.I)).re := by
    intro e
    rw [← Complex.exp_ofReal_mul_I_re]
    congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hcos]
  rw [← Complex.re_sum]
  have hp :
      (∑ e : Fin n → ℤˣ, ∏ j, Complex.exp ((((((e j : ℤˣ) : ℤ) : ℝ) * c j : ℝ) : ℂ) * Complex.I)) =
        ∏ j, ∑ u : ℤˣ, Complex.exp (((((u : ℤ) : ℝ) * c j : ℝ) : ℂ) * Complex.I) :=
    (Fintype.prod_sum (fun j (u : ℤˣ) =>
      Complex.exp (((((u : ℤ) : ℝ) * c j : ℝ) : ℂ) * Complex.I))).symm
  rw [hp]
  have hpair : ∀ j : Fin n,
      (∑ u : ℤˣ, Complex.exp (((((u : ℤ) : ℝ) * c j : ℝ) : ℂ) * Complex.I)) =
        ((2 * Real.cos (c j) : ℝ) : ℂ) := by
    intro j
    rw [UnitsInt.univ, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_one_mul]
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp_rw [hpair, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hprod : ∏ j : Fin n, 2 * Real.cos (c j) = (2 : ℝ) ^ n * ∏ j : Fin n, Real.cos (c j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  exact inv_mul_cancel_left₀ (by positivity) _

private lemma typeT_eq {H n : ℕ} (m : Fin (H + 1) → ℕ) (y : Fin n → ℝ) :
    typeT n m y = (clsN n m ^ 2)⁻¹ *
      ∑ q ∈ cls n m ×ˢ cls n m, Real.cos (∑ j, (((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * y j) := by
  unfold typeT typeS
  rw [norm_mul, mul_pow]
  have hnorm_inv : ‖(clsN n m : ℂ)⁻¹‖ ^ 2 = (clsN n m ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  rw [hnorm_inv]
  refine congrArg ((clsN n m ^ 2)⁻¹ * ·) ?_
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hconj : starRingEnd ℂ (Complex.exp (((∑ j, ((q.2 j : ℕ) : ℝ) * y j : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-(∑ j, ((q.2 j : ℕ) : ℝ) * y j) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  rw [hconj, ← Complex.exp_add]
  have hexp :
      (((∑ j, ((q.1 j : ℕ) : ℝ) * y j : ℝ) : ℂ) * Complex.I +
        ((-(∑ j, ((q.2 j : ℕ) : ℝ) * y j) : ℝ) : ℂ) * Complex.I) =
      (((∑ j, (((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * y j : ℝ) : ℂ) * Complex.I) := by
    push_cast
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

end B3Block.N01

theorem B3Block.itemN01 : B3Block.ItemN01 := by
  intro H n m x
  unfold signAvg
  simp_rw [B3Block.N01.typeT_eq]
  have harg : ∀ (e : Fin n → ℤˣ) (q : (Fin n → Fin (H + 1)) × (Fin n → Fin (H + 1))),
      Real.cos (∑ j, (((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * ((((e j : ℤˣ) : ℤ) : ℝ) * x j)) =
        Real.cos (∑ j, (((e j : ℤˣ) : ℤ) : ℝ) * ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j)) := by
    intro e q
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [harg, mul_left_comm ((2 : ℝ) ^ n)⁻¹ (clsN n m ^ 2)⁻¹]
  rw [← Finset.mul_sum]
  refine congrArg ((clsN n m ^ 2)⁻¹ * ·) ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact B3Block.N01.signAvg_cos (fun j => (((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j)
