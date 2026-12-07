import B3Block.Statements

namespace B3Block.S04
open B3Block Finset

end B3Block.S04

theorem B3Block.itemS04 : B3Block.ItemS04 := by
  intro ι α _ t a b P
  let S : Set (ι → α) := {M | (∀ i, M i ∈ t i) ∧ P M}
  have hS : S.Finite :=
    (Set.Finite.pi' fun i => (t i).finite_toSet).subset fun _ h => h.1
  have heq : {τ : ℝ | ∃ M, Active t a b τ M ∧ P M} =
      ⋃ M ∈ S, {τ : ℝ | ∀ i, ∀ m ∈ t i, b i m + τ * a i m ≤ b i (M i) + τ * a i (M i)} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Active, S]
    exact exists_congr fun _ => by tauto
  rw [heq]
  refine hS.isClosed_biUnion fun M _ => ?_
  have hinter : {τ : ℝ | ∀ i, ∀ m ∈ t i, b i m + τ * a i m ≤ b i (M i) + τ * a i (M i)} =
      ⋂ i, ⋂ m ∈ (t i : Set α), {τ : ℝ | b i m + τ * a i m ≤ b i (M i) + τ * a i (M i)} := by
    ext τ
    simp
  rw [hinter]
  exact isClosed_iInter fun i =>
    isClosed_biInter fun m _ => isClosed_le (by fun_prop) (by fun_prop)
