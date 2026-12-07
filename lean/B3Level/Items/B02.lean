import B3Level.Statements
import Omega3.Items.L02

namespace B3Level.B02

open B3Level B3Block Finset

lemma zero_mem_box (H K : ℕ) : (0 : Fin K → ℤ) ∈ B3Block.box H K := by
  simp [B3Block.box, Fintype.mem_piFinset]

lemma digitF_nonneg (θ : ℝ) : 0 ≤ digitF θ :=
  abs_nonneg _

lemma digitF_le_one (θ : ℝ) : digitF θ ≤ 1 := by
  unfold digitF
  rw [abs_le]
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  constructor <;> linarith

end B3Level.B02

theorem B3Level.itemB02 : B3Level.ItemB02 := by
  intro H K μ p hB hp0 hp1
  have h0_mem : (0 : Fin K → ℤ) ∈ B3Block.box H K := B3Level.B02.zero_mem_box H K
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro v
      unfold flat
      have h1 : 0 ≤ p * μ v := mul_nonneg hp0.le (hB.nonneg v)
      have h2 : 0 ≤ if v = 0 then 1 - p else 0 := by
        split_ifs <;> linarith
      linarith
    · intro v hv
      have hne : v ≠ 0 := by
        rintro rfl
        exact hv h0_mem
      simp [flat, hB.supp v hv, hne]
    · unfold flat
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB.mass]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro v _ hv
        simp [hv]
      · intro h
        exact absurd h0_mem h
    · intro v
      simp [flat, hB.symm v, neg_eq_zero]
  · intro x
    have hT : ∑ v ∈ B3Block.box H K, flat p μ v * Real.cos (∑ j, (v j : ℝ) * x j) =
        p * (∑ v ∈ B3Block.box H K, μ v * Real.cos (∑ j, (v j : ℝ) * x j)) + (1 - p) := by
      simp_rw [flat, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp
      · intro v _ hv
        simp [hv]
      · intro h
        exact absurd h0_mem h
    rw [hT]
    set F : ℝ := ∏ j, B3Block.digitF (x j)
    have hF0 : 0 ≤ F := Finset.prod_nonneg (fun j _ => B3Level.B02.digitF_nonneg (x j))
    have hF1 : F ≤ 1 := Finset.prod_le_one₀
      (fun j _ => B3Level.B02.digitF_nonneg (x j))
      (fun j _ => B3Level.B02.digitF_le_one (x j))
    have hBern : ∀ t q : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ q → q ≤ 1 → t ^ q ≤ q * t + (1 - q) :=
      fun t q ht0 ht1 hq0 hq1 => by
        have := Omega3.itemL02 t q ht0 ht1 hq0 hq1
        linarith
    have h1 := hBern F p hF0 hF1 hp0.le hp1
    have h2 : F ≤ ∑ v ∈ B3Block.box H K, μ v * Real.cos (∑ j, (v j : ℝ) * x j) := hB.major x
    nlinarith
