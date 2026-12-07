import B3Block.Statements

namespace B3Block.S03
open B3Block Finset
end B3Block.S03

theorem B3Block.itemS03 : B3Block.ItemS03 := by
  intro ι α t a b τ hne
  have hex : ∀ i, ∃ m ∈ t i, ∀ m' ∈ t i, b i m' + τ * a i m' ≤ b i m + τ * a i m :=
    fun i => Finset.exists_max_image (t i) (fun m => b i m + τ * a i m) (hne i)
  choose M hM using hex
  exact ⟨M, fun i => (hM i).1, fun i => (hM i).2⟩
