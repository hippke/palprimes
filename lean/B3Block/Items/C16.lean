import B3Block.Statements

namespace B3Block.C16
open B3Block Finset

end B3Block.C16

theorem B3Block.itemC16 : B3Block.ItemC16 := by
  intro ι T c g l s
  induction l generalizing s with
  | nil => rfl
  | cons d l ih =>
    simp only [runW]
    split_ifs
    · exact ih _
    · simp
