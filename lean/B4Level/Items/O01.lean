import B4Level.Statements

namespace B4Level.O01
open B4Level Finset

lemma g3_nonneg (a : ℕ) : 0 ≤ g4 a := by
  unfold g4; split_ifs <;> norm_num

lemma g3_le (a : ℕ) : g4 a ≤ 3 / 10 := by
  unfold g4; split_ifs <;> norm_num

def g3Int (a : ℕ) : ℕ := if a = 0 then 2 else if a = 1 then 3 else if a = 2 then 3 else if a = 3 then 2 else 0

lemma ten_mul_g3 (a : ℕ) : (10 : ℝ) * g4 a = (g3Int a : ℝ) := by
  unfold g4 g3Int; split_ifs <;> norm_num

end B4Level.O01

theorem B4Level.itemO01 : B4Level.ItemO01 := by
  intro N n
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.prod_nonneg fun k _ => B4Level.O01.g3_nonneg _
  · calc B4Level.palWeight N n
        = ∏ k ∈ Finset.range (N + 1), B4Level.g4 (n / 4 ^ k % 4) := rfl
      _ ≤ ∏ _k ∈ Finset.range (N + 1), (3 / 10 : ℝ) :=
          Finset.prod_le_prod₀ (fun k _ => B4Level.O01.g3_nonneg _) (fun k _ => B4Level.O01.g3_le _)
      _ = (3 / 10 : ℝ) ^ (N + 1) := by rw [Finset.prod_const, Finset.card_range]
  · refine ⟨∏ k ∈ Finset.range (N + 1), B4Level.O01.g3Int (n / 4 ^ k % 4), ?_⟩
    calc (10 : ℝ) ^ (N + 1) * B4Level.palWeight N n
        = (∏ _k ∈ Finset.range (N + 1), (10 : ℝ)) * ∏ k ∈ Finset.range (N + 1), B4Level.g4 (n / 4 ^ k % 4) := by
            rw [Finset.prod_const, Finset.card_range]; rfl
      _ = ∏ k ∈ Finset.range (N + 1), ((10 : ℝ) * B4Level.g4 (n / 4 ^ k % 4)) := by
            rw [← Finset.prod_mul_distrib]
      _ = ∏ k ∈ Finset.range (N + 1), ((B4Level.O01.g3Int (n / 4 ^ k % 4) : ℕ) : ℝ) := by
            refine Finset.prod_congr rfl fun k _ => B4Level.O01.ten_mul_g3 _
      _ = ((∏ k ∈ Finset.range (N + 1), B4Level.O01.g3Int (n / 4 ^ k % 4) : ℕ) : ℝ) := by
            rw [Nat.cast_prod]
