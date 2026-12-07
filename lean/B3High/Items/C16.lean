import B3High.Statements

namespace B3High.C16
open B3Block Finset

end B3High.C16

theorem B3High.itemC16 : B3High.ItemC16 := by
  intro ι T c g l s
  induction l generalizing s with
  | nil => rfl
  | cons d l ih =>
    simp only [runW]
    split_ifs
    · exact ih _
    · simp
