import KappaP.Statements
import KappaOmega2.Items.LK14

open Finset

namespace KappaP.A11

/-- The Fourier sum over the shifts `h/q` picks out the multiples of `q`. -/
lemma sum_Gg_eq (X q : ℕ) (hq : 0 < q) (a : ℕ → ℝ) :
    ∑ h ∈ range q, KappaOmega2.Gg X a ((h : ℝ) / q)
      = (q : ℂ) * (((∑ n ∈ range X, if q ∣ n then a n else 0 : ℝ)) : ℂ) := by
  unfold KappaOmega2.Gg
  rw [Finset.sum_comm]
  have hterm : ∀ n ∈ range X,
      ∑ h ∈ range q, (a n : ℂ) * Palprimes.ee ((n : ℝ) * ((h : ℝ) / q))
        = (a n : ℂ) * (if q ∣ n then (q : ℂ) else 0) := by
    intro n _
    rw [← Finset.mul_sum]
    congr 1
    have hk := KappaOmega2.lk14_orth q hq (n : ℤ)
    simp only [Int.cast_natCast, Int.natCast_dvd_natCast] at hk
    exact hk
  rw [Finset.sum_congr rfl hterm, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hd : q ∣ n <;> simp [hd, mul_comm]

end KappaP.A11

open Finset in
theorem KappaP.itemA11 : KappaP.ItemA11 := by
  intro b X q a hq ha
  have hq0 : 0 < q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  -- step 1: the mass on `Sfam` is at most the mass on `range X`
  have h1 : Omega3.R2.Ad (KappaP.Sfam b X) a q
      ≤ ∑ n ∈ range X, if q ∣ n then a n else 0 := by
    unfold Omega3.R2.Ad
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      unfold KappaP.Sfam at hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      exact Finset.mem_range.mpr hn.1.2
    · intro n _ _
      by_cases hd : q ∣ n <;> simp [hd, ha n]
  -- step 2: the norm of the Fourier sum is `q` times the absolute value of the mass
  have h2 : ‖∑ h ∈ range q, KappaOmega2.Gg X a ((h : ℝ) / q)‖
      = (q : ℝ) * |∑ n ∈ range X, if q ∣ n then a n else 0| := by
    rw [KappaP.A11.sum_Gg_eq X q hq0 a, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs]
  have h3 : ‖∑ h ∈ range q, KappaOmega2.Gg X a ((h : ℝ) / q)‖
      ≤ ∑ h ∈ range q, ‖KappaOmega2.Gg X a ((h : ℝ) / q)‖ := norm_sum_le _ _
  have hinv : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hqpos.le
  calc Omega3.R2.Ad (KappaP.Sfam b X) a q
      ≤ ∑ n ∈ range X, if q ∣ n then a n else 0 := h1
    _ ≤ |∑ n ∈ range X, if q ∣ n then a n else 0| := le_abs_self _
    _ = (q : ℝ)⁻¹ * ((q : ℝ) * |∑ n ∈ range X, if q ∣ n then a n else 0|) := by
        rw [← mul_assoc, inv_mul_cancel₀ hqpos.ne', one_mul]
    _ = (q : ℝ)⁻¹ * ‖∑ h ∈ range q, KappaOmega2.Gg X a ((h : ℝ) / q)‖ := by rw [h2]
    _ ≤ (q : ℝ)⁻¹ * ∑ h ∈ range q, ‖KappaOmega2.Gg X a ((h : ℝ) / q)‖ :=
        mul_le_mul_of_nonneg_left h3 hinv
