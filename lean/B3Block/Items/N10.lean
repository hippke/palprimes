import B3Block.Statements

namespace B3Block.N10
open B3Block Finset

lemma tileM_multinomial :
    Nat.multinomial Finset.univ tileM =
      56609096674658045269657816991530898110588994669174924512985222400 := by
  rw [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three]
  have hsum : tileM 0 + tileM 1 + tileM 2 = 200 := by rfl
  have h0 : tileM 0 = 27 := rfl
  have h1 : tileM 1 = 146 := rfl
  have h2 : tileM 2 = 27 := rfl
  rw [hsum, h0, h1, h2]
  decide +kernel

end B3Block.N10

theorem B3Block.itemN10 : B3Block.ItemN10 := by
  unfold B3Block.ItemN10
  rw [B3Block.N10.tileM_multinomial]
  have hq : (19 / 40 : ℝ) ≤ B3Block.q0 := by
    unfold B3Block.q0
    norm_num
  have hpow : (19 / 40 : ℝ) ^ 200 ≤ B3Block.q0 ^ 200 :=
    pow_le_pow_left₀ (by norm_num) hq 200
  have hnum : (4 : ℝ) / 10 ^ 66 +
      1 / ((56609096674658045269657816991530898110588994669174924512985222400 : ℕ) : ℝ) ≤
      (19 / 40 : ℝ) ^ 200 := by
    norm_num
  linarith
