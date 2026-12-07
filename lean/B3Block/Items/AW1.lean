import B3Block.Statements

namespace B3Block.AW1
open B3Block Finset
end B3Block.AW1

theorem B3Block.itemAW1 : B3Block.ItemAW1 := by
  unfold B3Block.ItemAW1 B3Block.Majorises B3Block.QW1
  intro c hc1 hc2
  rw [abs_le]
  constructor <;> nlinarith
