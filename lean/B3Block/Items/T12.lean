import B3Block.Statements

namespace B3Block.T12
open B3Block Finset

lemma mem_cls_comp {H n : ℕ} {m : Fin (H + 1) → ℕ} {ζ : Fin n → Fin (H + 1)}
    (σ : Equiv.Perm (Fin n)) (hζ : ζ ∈ cls n m) : (ζ ∘ σ) ∈ cls n m := by
  rw [cls, Finset.mem_filter] at hζ ⊢
  refine ⟨Finset.mem_univ _, fun k => ?_⟩
  have hcard : (Finset.univ.filter fun j => (ζ ∘ σ) j = k).card =
      (Finset.univ.filter fun j => ζ j = k).card :=
    Finset.card_equiv σ (fun j => by simp)
  rw [hcard]
  exact hζ.2 k

end B3Block.T12

theorem B3Block.itemT12 : B3Block.ItemT12 := by
  intro H n m σ i j
  refine Finset.sum_bij' (fun q _ => (q.1 ∘ σ, q.2 ∘ σ))
    (fun q _ => (q.1 ∘ σ.symm, q.2 ∘ σ.symm)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    exact Finset.mem_product.mpr ⟨B3Block.T12.mem_cls_comp σ hq1, B3Block.T12.mem_cls_comp σ hq2⟩
  · intro q hq
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    exact Finset.mem_product.mpr
      ⟨B3Block.T12.mem_cls_comp σ.symm hq1, B3Block.T12.mem_cls_comp σ.symm hq2⟩
  · intro q _
    ext k <;> simp
  · intro q _
    ext k <;> simp
  · intro q _
    rfl
