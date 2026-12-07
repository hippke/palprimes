import B3Block.Statements

namespace B3Block.C15
open B3Block

end B3Block.C15

theorem B3Block.itemC15 : B3Block.ItemC15 := by
  intro g l l' s
  induction l generalizing s with
  | nil => rfl
  | cons d l ih =>
    simp only [List.cons_append, runW]
    split_ifs
    · exact ih _
    · rfl
