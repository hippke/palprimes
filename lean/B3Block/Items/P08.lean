import B3Block.Statements

namespace B3Block.P08

open B3Block Finset

lemma T_eq_sum_cos {H n : ℕ} {μ : (Fin n → ℤ) → ℝ} {T : (Fin n → ℝ) → ℝ}
    (hP : IsPair H n μ T) (x : Fin n → ℝ) :
    T x = ∑ v ∈ box H n, μ v * Real.cos (dot v x) := by
  have h := congrArg Complex.re (hP.char x)
  simpa [Complex.re_sum, Complex.exp_ofReal_mul_I_re] using h.symm

lemma sum_mu_eq_one {H n : ℕ} {μ : (Fin n → ℤ) → ℝ} {T : (Fin n → ℝ) → ℝ}
    (hP : IsPair H n μ T) :
    ∑ v ∈ box H n, μ v = 1 := by
  have h := T_eq_sum_cos hP 0
  simp only [hP.one, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Real.cos_zero,
    mul_one] at h
  exact h.symm

end B3Block.P08

theorem B3Block.itemP08 : B3Block.ItemP08 := by
  intro H n μ T hP
  refine ⟨fun x => ?_, fun f hf => ?_⟩
  · rw [P08.T_eq_sum_cos hP x]
    calc
      ∑ v ∈ box H n, μ v * Real.cos (dot v x)
          ≤ ∑ v ∈ box H n, μ v * 1 :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hP.nonneg v)
      _ = ∑ v ∈ box H n, μ v := Finset.sum_congr rfl fun v _ => mul_one (μ v)
      _ = 1 := P08.sum_mu_eq_one hP
  · refine
      { nonneg := hP.nonneg
        supp := hP.supp
        mass := P08.sum_mu_eq_one hP
        symm := hP.symm
        major := fun x => ?_ }
    have hx := (hf x).trans (le_of_eq (P08.T_eq_sum_cos hP x))
    simpa [Fprod, dot] using hx
