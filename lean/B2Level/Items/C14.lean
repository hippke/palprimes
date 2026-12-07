import B2Level.Statements

namespace B2Level.C14
open B3Block Finset

end B2Level.C14

theorem B2Level.itemC14 : B2Level.ItemC14 := by
  intro l
  induction l with
  | nil =>
    intro s hs
    simp only [runW]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    intro g c _ hcg
    exact hcg s hs
  | cons d l ih =>
    intro s _
    simp only [runW]
    split_ifs with h
    · exact ih ((s.1 + d) / 2, 2 * s.2 + d) h.2
    · refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
      intro g c _ _
      simp
