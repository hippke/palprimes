import B3Level.Statements

namespace B3Level.O01
open B3Level Finset

lemma g3_nonneg (a : ℕ) : 0 ≤ g3 a := by
  unfold g3; split_ifs <;> norm_num

lemma g3_le (a : ℕ) : g3 a ≤ 2 / 5 := by
  unfold g3; split_ifs <;> norm_num

def g3Int (a : ℕ) : ℕ := if a = 0 then 3 else if a = 1 then 4 else if a = 2 then 3 else 0

lemma ten_mul_g3 (a : ℕ) : (10 : ℝ) * g3 a = (g3Int a : ℝ) := by
  unfold g3 g3Int; split_ifs <;> norm_num

end B3Level.O01

theorem B3Level.itemO01 : B3Level.ItemO01 := by
  intro N n
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.prod_nonneg fun k _ => B3Level.O01.g3_nonneg _
  · calc B3Level.palWeight N n
        = ∏ k ∈ Finset.range (N + 1), B3Level.g3 (n / 3 ^ k % 3) := rfl
      _ ≤ ∏ _k ∈ Finset.range (N + 1), (2 / 5 : ℝ) :=
          Finset.prod_le_prod₀ (fun k _ => B3Level.O01.g3_nonneg _) (fun k _ => B3Level.O01.g3_le _)
      _ = (2 / 5 : ℝ) ^ (N + 1) := by rw [Finset.prod_const, Finset.card_range]
  · refine ⟨∏ k ∈ Finset.range (N + 1), B3Level.O01.g3Int (n / 3 ^ k % 3), ?_⟩
    calc (10 : ℝ) ^ (N + 1) * B3Level.palWeight N n
        = (∏ _k ∈ Finset.range (N + 1), (10 : ℝ)) * ∏ k ∈ Finset.range (N + 1), B3Level.g3 (n / 3 ^ k % 3) := by
            rw [Finset.prod_const, Finset.card_range]; rfl
      _ = ∏ k ∈ Finset.range (N + 1), ((10 : ℝ) * B3Level.g3 (n / 3 ^ k % 3)) := by
            rw [← Finset.prod_mul_distrib]
      _ = ∏ k ∈ Finset.range (N + 1), ((B3Level.O01.g3Int (n / 3 ^ k % 3) : ℕ) : ℝ) := by
            refine Finset.prod_congr rfl fun k _ => B3Level.O01.ten_mul_g3 _
      _ = ((∏ k ∈ Finset.range (N + 1), B3Level.O01.g3Int (n / 3 ^ k % 3) : ℕ) : ℝ) := by
            rw [Nat.cast_prod]
