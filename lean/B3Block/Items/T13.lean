import B3Block.Statements

namespace B3Block.T13
open B3Block Finset
end B3Block.T13

theorem B3Block.itemT13 : B3Block.ItemT13 := by
  intro n p q p' q' hpq hpq'
  let q₁ := Equiv.swap p p' q
  have hq₁ : p' ≠ q₁ := by
    intro h
    have h' : Equiv.swap p p' p = Equiv.swap p p' q := by
      rw [Equiv.swap_apply_left]
      exact h
    exact hpq ((Equiv.swap p p').injective h')
  refine ⟨Equiv.swap q₁ q' * Equiv.swap p p', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hq₁ hpq'
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left q₁ q'
