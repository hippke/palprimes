import B4Block.Statements

namespace B4Block.N10
open B4Block Finset

lemma tile4_multinomial :
    Nat.multinomial Finset.univ tile4 =
      400312048607045519699115517235573349235700480160000 := by
  rw [Nat.multinomial, Fin.sum_univ_five, Fin.prod_univ_five]
  have hsum : tile4 0 + tile4 1 + tile4 2 + tile4 3 + tile4 4 = 120 := by rfl
  have h0 : tile4 0 = 3 := rfl
  have h1 : tile4 1 = 18 := rfl
  have h2 : tile4 2 = 78 := rfl
  have h3 : tile4 3 = 18 := rfl
  have h4 : tile4 4 = 3 := rfl
  rw [hsum, h0, h1, h2, h3, h4]
  decide +kernel

end B4Block.N10

set_option exponentiation.threshold 5000

open B4Block in
theorem B4Block.itemN10 : B4Block.ItemN10 := by
  unfold B4Block.ItemN10
  rw [B4Block.N10.tile4_multinomial]
  unfold th1
  norm_num
