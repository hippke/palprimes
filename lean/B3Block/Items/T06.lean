import B3Block.Statements

namespace B3Block.T06
open B3Block Finset

end B3Block.T06

theorem B3Block.itemT06 : B3Block.ItemT06 := by
  intro H n m
  unfold B3Block.typeMu B3Block.clsN
  have hset :
      ((B3Block.cls n m ×ˢ B3Block.cls n m).filter fun q =>
        ∀ j, ((q.1 j : ℕ) : ℤ) - ((q.2 j : ℕ) : ℤ) = (0 : Fin n → ℤ) j) =
      (B3Block.cls n m).image (fun ζ => (ζ, ζ)) := by
    ext ⟨ζ₁, ζ₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Pi.zero_apply,
      sub_eq_zero, Int.natCast_inj, Fin.val_inj]
    constructor
    · rintro ⟨⟨h1, h2⟩, heq⟩
      exact ⟨ζ₁, h1, Prod.ext rfl (funext heq)⟩
    · rintro ⟨ζ, hζ, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨⟨hζ, hζ⟩, fun _ => rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  set N : ℝ := ((B3Block.cls n m).card : ℝ)
  by_cases hN : N = 0
  · simp [hN]
  · field_simp [hN]
