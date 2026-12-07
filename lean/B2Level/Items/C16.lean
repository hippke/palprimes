import B2Level.Statements

namespace B2Level.C16
open B3Block Finset

end B2Level.C16

theorem B2Level.itemC16 : B2Level.ItemC16 := by
  intro ι T c g l s
  induction l generalizing s with
  | nil => rfl
  | cons d l ih =>
    simp only [runW]
    split_ifs
    · exact ih _
    · simp
