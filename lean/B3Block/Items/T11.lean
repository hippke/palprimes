import B3Block.Statements

namespace B3Block.T11
open B3Block Finset

end B3Block.T11

theorem B3Block.itemT11 : B3Block.ItemT11 := by
  intro H n m
  unfold B3Block.clsN
  have h : (B3Block.cls n m).card ≤ (H + 1) ^ n := by
    calc
      (B3Block.cls n m).card ≤ Fintype.card (Fin n → Fin (H + 1)) := Finset.card_le_univ _
      _ = (H + 1) ^ n := by simp
  exact_mod_cast h
