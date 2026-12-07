import B3Level.Statements
import Omega3.Items.Q01

namespace B3Level.Q01
open B3Level B3Block Finset
end B3Level.Q01

theorem B3Level.itemQ01 : B3Level.ItemQ01 := by
  intro hG N q hq
  have hG1 : Omega3.IsDigitWeight 3 g3 := hG.1
  have hw : ∀ a, 0 ≤ g3 a := by
    unfold Omega3.IsDigitWeight at hG1
    exact hG1.1
  have hq0 : 0 < q := hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hwnn : ∀ d : Palprimes.DigVec 3 N, 0 ≤ Omega3.wDig 3 g3 N d :=
    fun d => Finset.prod_nonneg fun k _ => hw _
  -- the majorant: drop the coprimality condition
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ d : Palprimes.DigVec 3 N,
      if q ∣ Palprimes.palVal 3 N d then Omega3.wDig 3 g3 N d else 0 := ⟨_, rfl⟩
  have hBnn : 0 ≤ B := by
    rw [hB]
    apply Finset.sum_nonneg
    intro d _
    split_ifs
    · exact hwnn d
    · exact le_refl _
  have hAB : Omega3.AW 3 g3 N q ≤ B := by
    rw [hB]
    unfold Omega3.AW
    apply Finset.sum_le_sum
    intro d _
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exact absurd h1.2 h2
    · exact hwnn d
    · exact le_refl _
  -- Fourier identity: `q B = ∑_h f_g(h/q)` in ℂ
  have hqB : (∑ h ∈ Finset.range q, Omega3.fg 3 g3 N ((h : ℝ) / q)) = (q : ℂ) * (B : ℂ) := by
    simp_rw [Omega3.q1_fg]
    rw [Finset.sum_comm, hB]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    have horth := Omega3.q1_orth q hq0 (Palprimes.palVal 3 N d : ℤ)
    push_cast at horth
    simp only [Int.natCast_dvd_natCast] at horth
    rw [← Finset.mul_sum, horth]
    by_cases h : q ∣ Palprimes.palVal 3 N d <;> simp [h, mul_comm]
  have hnorm : ‖(q : ℂ) * (B : ℂ)‖ ≤ ∑ h ∈ Finset.range q, ‖Omega3.fg 3 g3 N ((h : ℝ) / q)‖ := by
    rw [← hqB]
    exact norm_sum_le _ _
  have hn2 : ‖(q : ℂ) * (B : ℂ)‖ = (q : ℝ) * B := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hBnn]
  rw [hn2] at hnorm
  calc Omega3.AW 3 g3 N q ≤ B := hAB
    _ = (q : ℝ)⁻¹ * ((q : ℝ) * B) := by field_simp
    _ ≤ (q : ℝ)⁻¹ * ∑ h ∈ Finset.range q, ‖Omega3.fg 3 g3 N ((h : ℝ) / q)‖ :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
