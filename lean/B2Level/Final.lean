import B2Level.Items.AP1
import B2Level.Items.AP2
import B2Level.Items.AP3
import B2Level.Items.AP4
import B2Level.Items.AP5
import B2Level.Items.AP6
import B2Level.Items.AP7
import B2Level.Items.AP8
import B2Level.Items.D01
import B2Level.Items.D02
import B2Level.Items.D03
import B2Level.Items.D04
import B2Level.Items.D05
import B2Level.Items.D06
import B2Level.Items.D07
import B2Level.Items.D08
import B2Level.Items.D09
import B2Level.Items.D10
import B2Level.Items.L03
import B2Level.Items.L04
import B2Level.Items.C01
import B2Level.Items.C02
import B2Level.Items.C04
import B2Level.Items.C05
import B2Level.Items.C09
import B2Level.Items.C10
import B2Level.Items.C14
import B2Level.Items.C15
import B2Level.Items.C16
import B2Level.Items.C17
import B2Level.Items.X01
import B2Level.Items.X02
import B2Level.Items.F01
import B2Level.Items.F02
import B2Level.Items.F03
import B2Level.Items.K01
import B2Level.Items.K02
import B2Level.Items.K03
import B2Level.Items.K04
import B2Level.Items.K05
import B2Level.Skeleton

/-! # The theorems (all items are imported) -/

namespace B2Level

theorem allItems : AllItems :=
  ⟨itemAP1, itemAP2, itemAP3, itemAP4, itemAP5, itemAP6, itemAP7, itemAP8, itemD01, itemD02,
   itemD03, itemD04, itemD05, itemD06, itemD07, itemD08, itemD09, itemD10, itemL03, itemL04,
   itemC01, itemC02, itemC04, itemC05, itemC09, itemC10, itemC14, itemC15, itemC16, itemC17,
   itemX01, itemX02, itemF01, itemF02, itemF03, itemK01, itemK02, itemK03, itemK04, itemK05⟩

/-- **PF Theorem 1** at `θ = 157/500`: TL¹ for binary palindromes. -/
theorem main_tl1 : TL1B2 := tl1 allItems

/-- **Level of distribution `0.314` for binary palindromes**, as `Palprimes.level_theta` states it. -/
theorem main_level : LevelB2 := skeleton allItems

/-- The same in elementary terms, for every `θ ≤ 0.314`. -/
theorem main_elem : LevelElem := skeleton_elem allItems

end B2Level
