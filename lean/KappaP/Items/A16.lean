import KappaP.Statements
import Palprimes.Level.DivisorBound

theorem KappaP.itemA16 : KappaP.ItemA16 := by
  intro ε hε
  obtain ⟨C, hC⟩ := Palprimes.card_divisors_le_rpow ε hε
  refine ⟨max C 0, le_max_right _ _, fun Y Qs w hw hY => ?_⟩
  have hsub : Qs.filter (fun q : ℕ => (q : ℤ) ∣ w) ⊆ w.natAbs.divisors := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Nat.mem_divisors]
    exact ⟨Int.natCast_dvd.mp hq.2, Int.natAbs_ne_zero.mpr hw⟩
  have hcard : ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ (w.natAbs.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hn1 : 1 ≤ w.natAbs := Int.natAbs_pos.mpr hw
  have hC' := hC w.natAbs hn1
  have hY' : (w.natAbs : ℝ) ≤ Y := by
    have h : (w.natAbs : ℝ) = |(w : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h]; exact hY
  have hpow : ((w.natAbs : ℝ)) ^ ε ≤ Y ^ ε :=
    Real.rpow_le_rpow (by positivity) hY' hε.le
  have hp0 : (0 : ℝ) ≤ ((w.natAbs : ℝ)) ^ ε := by positivity
  have hCmax : C ≤ max C 0 := le_max_left _ _
  have hmax0 : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  calc ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ)
      ≤ (w.natAbs.divisors.card : ℝ) := hcard
    _ ≤ C * ((w.natAbs : ℝ)) ^ ε := hC'
    _ ≤ max C 0 * ((w.natAbs : ℝ)) ^ ε := mul_le_mul_of_nonneg_right hCmax hp0
    _ ≤ max C 0 * Y ^ ε := mul_le_mul_of_nonneg_left hpow hmax0
