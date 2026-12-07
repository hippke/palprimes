import B2Level.Statements

namespace B2Level.C17
open B3Block

end B2Level.C17

theorem B2Level.itemC17 : B2Level.ItemC17 := by
  intro g B l s hs hB
  induction l generalizing s with
  | nil =>
    simpa [runW] using hB s hs
  | cons d l ih =>
    simp only [runW]
    split_ifs with h
    · exact ih _ h.2
    · simp
