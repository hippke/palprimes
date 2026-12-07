import B3High.Statements

namespace B3High.C17
open B3Block

end B3High.C17

theorem B3High.itemC17 : B3High.ItemC17 := by
  intro g B l s hs hB
  induction l generalizing s with
  | nil =>
    simpa [runW] using hB s hs
  | cons d l ih =>
    simp only [runW]
    split_ifs with h
    · exact ih _ h.2
    · simp
