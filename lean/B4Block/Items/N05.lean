import B4Block.Statements

namespace B4Block.N05
open B4Block

lemma bound_nonneg {k : ℤ} (hk0 : 0 ≤ k) (hk4 : k ≤ 4) (x : ℝ) :
    1 - Real.cos ((k : ℝ) * x) ≤ 16 * (1 - Real.cos x) := by
  have hc_le : Real.cos x ≤ 1 := Real.cos_le_one x
  have hc_ge : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  have h1c : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr hc_le
  have ha := B3Block.itemA02 x
  interval_cases k
  · simp; linarith
  · simp; linarith
  · push_cast
    rw [ha.1]
    have hdiff : 16 * (1 - Real.cos x) - (1 - (2 * Real.cos x ^ 2 - 1)) =
        2 * (1 - Real.cos x) ^ 2 + 12 * (1 - Real.cos x) := by ring
    linarith [sq_nonneg (1 - Real.cos x)]
  · push_cast
    rw [ha.2.1]
    have hdiff : 16 * (1 - Real.cos x) - (1 - (4 * Real.cos x ^ 3 - 3 * Real.cos x)) =
        (1 - Real.cos x) * (3 - 2 * Real.cos x) * (5 + 2 * Real.cos x) := by ring
    have hp1 : 0 ≤ (1 - Real.cos x) * (3 - 2 * Real.cos x) :=
      mul_nonneg h1c (by linarith)
    have hp2 : 0 ≤ (1 - Real.cos x) * (3 - 2 * Real.cos x) * (5 + 2 * Real.cos x) :=
      mul_nonneg hp1 (by linarith)
    linarith
  · push_cast
    rw [ha.2.2.1]
    have hdiff : 16 * (1 - Real.cos x) - (1 - (8 * Real.cos x ^ 4 - 8 * Real.cos x ^ 2 + 1)) =
        8 * (1 - Real.cos x) ^ 2 * ((1 + Real.cos x) ^ 2 + 1) := by ring
    have hp : 0 ≤ 8 * (1 - Real.cos x) ^ 2 * ((1 + Real.cos x) ^ 2 + 1) := by positivity
    linarith

end B4Block.N05

open B4Block in
theorem B4Block.itemN05 : B4Block.ItemN05 := by
  intro k x hk
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  rcases abs_le.mp hk with ⟨hk1, hk2⟩
  rcases le_total 0 k with hk0 | hk0
  · exact N05.bound_nonneg hk0 hk2 x
  · have hcos : Real.cos ((k : ℝ) * x) = Real.cos (((-k : ℤ) : ℝ) * x) := by
      rw [← Real.cos_neg ((k : ℝ) * x)]
      congr 1
      push_cast
      ring
    rw [hcos]
    exact N05.bound_nonneg (by omega) (by omega) x
