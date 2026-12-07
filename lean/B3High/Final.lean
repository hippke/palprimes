import B3High.Skeleton
import B3High.Items.AP1
import B3High.Items.AP2
import B3High.Items.AP3
import B3High.Items.AP4
import B3High.Items.AP5
import B3High.Items.AP6
import B3High.Items.AP7
import B3High.Items.D01
import B3High.Items.D02
import B3High.Items.D03
import B3High.Items.D04
import B3High.Items.D05
import B3High.Items.D06
import B3High.Items.D07
import B3High.Items.D08
import B3High.Items.D09
import B3High.Items.L01
import B3High.Items.L02
import B3High.Items.L03
import B3High.Items.L04
import B3High.Items.C02
import B3High.Items.C04
import B3High.Items.C05
import B3High.Items.C09
import B3High.Items.C10
import B3High.Items.C12
import B3High.Items.C14
import B3High.Items.C15
import B3High.Items.C16
import B3High.Items.C17
import B3High.Items.N02
import B3High.Items.N10
import B3High.Items.K02
import B3High.Items.K03
import B3High.Items.K06
import B3High.Items.K07
import B3High.Items.K08

/-! The main theorem, from all items. -/

namespace B3High

theorem main : MainTheorem := skeleton
  { AP1 := itemAP1, AP2 := itemAP2, AP3 := itemAP3, AP4 := itemAP4, AP5 := itemAP5, AP6 := itemAP6,
    AP7 := itemAP7, D01 := itemD01, D02 := itemD02, D03 := itemD03, D04 := itemD04, D05 := itemD05,
    D06 := itemD06, D07 := itemD07, D08 := itemD08, D09 := itemD09, L01 := itemL01, L02 := itemL02,
    L03 := itemL03, L04 := itemL04, C02 := itemC02, C04 := itemC04, C05 := itemC05, C09 := itemC09,
    C10 := itemC10, C12 := itemC12, C14 := itemC14, C15 := itemC15, C16 := itemC16, C17 := itemC17,
    N02 := itemN02, N10 := itemN10, K02 := itemK02, K03 := itemK03, K06 := itemK06, K07 := itemK07,
    K08 := itemK08 }

end B3High
