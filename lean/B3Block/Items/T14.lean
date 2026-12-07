import B3Block.Statements

namespace B3Block.T14
open B3Block Finset

lemma sum_cls {H n : ℕ} {m : Fin (H + 1) → ℕ} {ζ : Fin n → Fin (H + 1)} (hζ : ζ ∈ cls n m) :
    ∑ j : Fin n, (ζ j : ℕ) = ∑ k : Fin (H + 1), m k * (k : ℕ) := by
  have hm : ∀ k, (Finset.univ.filter fun j => ζ j = k).card = m k :=
    (Finset.mem_filter.mp hζ).2
  have hfib : (∑ k : Fin (H + 1), ∑ j ∈ Finset.univ.filter (fun j => ζ j = k), (ζ j : ℕ)) =
      ∑ j : Fin n, (ζ j : ℕ) := by
    refine Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hm k]
  refine Finset.sum_const_nat fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

end B3Block.T14

theorem B3Block.itemT14 : B3Block.ItemT14 := by
  intro H n m ζ hζ ζ' hζ'
  rw [B3Block.T14.sum_cls hζ, B3Block.T14.sum_cls hζ']
