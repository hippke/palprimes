import B3Block.Statements

namespace B3Block.C14
open B3Block Finset

end B3Block.C14

theorem B3Block.itemC14 : B3Block.ItemC14 := by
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
    · exact ih ((s.1 + d) / 3, 3 * s.2 + d) h.2
    · refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
      intro g c _ _
      simp
