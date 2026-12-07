import B2Level.Statements

namespace B2Level.C15
open B3Block

end B2Level.C15

theorem B2Level.itemC15 : B2Level.ItemC15 := by
  intro g l l' s
  induction l generalizing s with
  | nil => rfl
  | cons d l ih =>
    simp only [List.cons_append, runW]
    split_ifs
    · exact ih _
    · rfl
