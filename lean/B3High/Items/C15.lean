import B3High.Statements

namespace B3High.C15
open B3Block

end B3High.C15

theorem B3High.itemC15 : B3High.ItemC15 := by
  intro g l l' s
  induction l generalizing s with
  | nil => rfl
  | cons d l ih =>
    simp only [List.cons_append, runW]
    split_ifs
    · exact ih _
    · rfl
