import B3Block.Statements

namespace B3Block.S01
open B3Block Finset
end B3Block.S01

theorem B3Block.itemS01 : B3Block.ItemS01 := by
  intro hs03 hs04 ι α _ t a b ht
  let Uneg : Set ℝ := {τ : ℝ | ∃ M, B3Block.Active t a b τ M ∧ ∑ i : ι, a i (M i) ≤ 0}
  let Upos : Set ℝ := {τ : ℝ | ∃ M, B3Block.Active t a b τ M ∧ 0 ≤ ∑ i : ι, a i (M i)}
  by_cases h0 : (0 : ℝ) ∈ Upos
  · exact Or.inl h0
  by_cases h1 : (1 : ℝ) ∈ Uneg
  · exact Or.inr (Or.inl h1)
  have hUneg : IsClosed Uneg := hs04 ι α t a b (fun M => ∑ i : ι, a i (M i) ≤ 0)
  have hUpos : IsClosed Upos := hs04 ι α t a b (fun M => 0 ≤ ∑ i : ι, a i (M i))
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ Uneg ∪ Upos := by
    intro τ _
    obtain ⟨M, hM⟩ := hs03 ι α t a b τ ht
    rcases le_total (∑ i : ι, a i (M i)) 0 with hle | hge
    · exact Or.inl ⟨M, hM, hle⟩
    · exact Or.inr ⟨M, hM, hge⟩
  have h0neg : (0 : ℝ) ∈ Uneg := by
    rcases hcover ⟨le_rfl, zero_le_one⟩ with h | h
    · exact h
    · exact absurd h h0
  have h1pos : (1 : ℝ) ∈ Upos := by
    rcases hcover ⟨zero_le_one, le_rfl⟩ with h | h
    · exact absurd h h1
    · exact h
  obtain ⟨τ, ⟨hτ0, hτ1⟩, ⟨M, hM, hMle⟩, ⟨M', hM', hM'ge⟩⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc Uneg Upos hUneg hUpos hcover
      ⟨0, ⟨le_rfl, zero_le_one⟩, h0neg⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, h1pos⟩
  exact Or.inr (Or.inr ⟨τ, hτ0, hτ1, M, M', hM, hM', hMle, hM'ge⟩)
