import B4Block.Statements

namespace B4Block.F03
open B4Block Finset
end B4Block.F03

open B4Block in
theorem B4Block.itemF03 : B4Block.ItemF03 := by
  intro n f s hf hfs hs hS
  have hsle : ∀ j, s j ≤ 1 / 2 := fun j =>
    le_trans (Finset.single_le_sum (fun i _ => hs i) (Finset.mem_univ j)) hS
  -- one coordinate: 1 - 3/2 s ≤ f
  have key : ∀ j, 1 - 3 / 2 * s j ≤ f j := by
    intro j
    have hs0 := hs j
    have hs1 := hsle j
    have hpoly : (1 - 3 / 2 * s j) ^ 2 ≤ fsq (s j) := by
      unfold fsq
      nlinarith [mul_nonneg hs0 hs0, mul_nonneg (mul_nonneg hs0 hs0) hs0,
        mul_nonneg hs0 (sub_nonneg.mpr hs1), mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.mpr hs1)]
    have hsq : (1 - 3 / 2 * s j) ^ 2 ≤ f j ^ 2 := by rw [hfs j]; exact hpoly
    by_contra! hcon
    have hf0 := hf j
    have hc : 0 < 1 - 3 / 2 * s j := by linarith
    nlinarith [mul_self_lt_mul_self hf0 hcon]
  have hprod : ∏ j, (1 - 3 / 2 * s j) ≤ ∏ j, f j :=
    Finset.prod_le_prod₀ (fun j _ => by linarith [hsle j]) (fun j _ => key j)
  have hK := B3Block.K05.one_sub_sum_le_prod Finset.univ (fun j => 3 / 2 * s j)
    (fun j _ => by linarith [hs j]) (fun j _ => by linarith [hsle j])
  have hsum : ∑ j, 3 / 2 * s j = 3 / 2 * ∑ j, s j := by rw [Finset.mul_sum]
  rw [hsum] at hK
  linarith
