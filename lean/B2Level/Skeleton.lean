import B2Level.SkelTL

/-! # The skeleton: the level theorems from the items -/

set_option linter.style.longLine false

open Finset

namespace B2Level

/-- The level `157/500`, in the words of `Palprimes.level_theta`. -/
theorem skeleton (J : AllItems) : LevelB2 :=
  Palprimes.level_theta 2 le_rfl (157 / 500) kap0 (by norm_num) (by norm_num) (by unfold kap0; norm_num)
    (by unfold kap0; norm_num) (tl1 J)

/-- The elementary form at `157/500` is the same statement. -/
theorem levelAt_of (h : LevelB2) : LevelAt (157 / 500) := by
  obtain ⟨N₀, h⟩ := h
  refine ⟨N₀, fun N hN => ?_⟩
  have h := h N hN
  rw [Nat.cast_ofNat] at h
  exact h

/-- A smaller `θ` only drops moduli. -/
theorem levelAt_mono {θ θ' : ℝ} (hθ : θ ≤ θ') (h : LevelAt θ') : LevelAt θ := by
  obtain ⟨N₀, h⟩ := h
  refine ⟨N₀, fun N hN => le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (h N hN)⟩
  refine Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_le_floor ?_))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hθ

theorem skeleton_elem (J : AllItems) : LevelElem := fun _ hθ => levelAt_mono hθ (levelAt_of (skeleton J))

end B2Level
