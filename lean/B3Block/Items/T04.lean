import B3Block.Statements

namespace B3Block.T04
open B3Block Finset

theorem holder {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (ha : ∀ k, 0 ≤ a k)
    (m : ι → ℕ) (p : ℝ) (hp : 1 ≤ p) :
    (∏ k, a k ^ m k) * (Nat.multinomial Finset.univ m : ℝ) ≤
      ((∑ k, a k ^ p) ^ (∑ k, m k)) ^ (1 / p) * (Nat.multinomial Finset.univ m : ℝ) ^ (1 - 1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne : p ≠ 0 := hp_pos.ne'
  set N : ℝ := (Nat.multinomial Finset.univ m : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ m)
  have hN_nonneg : 0 ≤ N := hN_pos.le
  have hb_nonneg : ∀ k, 0 ≤ a k ^ p := fun k => Real.rpow_nonneg (ha k) p
  -- Step 1: N * ∏ k, (a k ^ p) ^ m k ≤ (∑ k, a k ^ p) ^ (∑ k, m k)
  have hstep1 : N * ∏ k, (a k ^ p) ^ m k ≤ (∑ k, a k ^ p) ^ (∑ k, m k) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun k => a k ^ p) (∑ k, m k)]
    have hm_mem : m ∈ Finset.piAntidiag Finset.univ (∑ k, m k) :=
      Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ => Finset.mem_univ _⟩
    exact Finset.single_le_sum
      (f := fun g : ι → ℕ => (Nat.multinomial Finset.univ g : ℝ) * ∏ k, (a k ^ p) ^ g k)
      (fun g _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun k _ => pow_nonneg (hb_nonneg k) _))
      hm_mem
  -- Step 2: raise Step 1 to power 1 / p
  have hstep2 : N ^ (1 / p) * ∏ k, a k ^ m k ≤ ((∑ k, a k ^ p) ^ (∑ k, m k)) ^ (1 / p) := by
    have hpow := Real.rpow_le_rpow
      (mul_nonneg hN_nonneg (Finset.prod_nonneg fun k _ => pow_nonneg (hb_nonneg k) _))
      hstep1 (one_div_nonneg.mpr hp_pos.le)
    rw [Real.mul_rpow hN_nonneg (Finset.prod_nonneg fun k _ => pow_nonneg (hb_nonneg k) _),
      ← Real.finsetProd_rpow Finset.univ (fun k => (a k ^ p) ^ m k)
        (fun k _ => pow_nonneg (hb_nonneg k) _) (1 / p)] at hpow
    have hsimp : (∏ k, ((a k ^ p) ^ m k) ^ (1 / p)) = ∏ k, a k ^ m k := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Real.rpow_natCast (a k ^ p), ← Real.rpow_mul (ha k), ← Real.rpow_mul (ha k),
        mul_comm p (m k : ℝ), mul_assoc, mul_one_div_cancel hp_ne, mul_one, Real.rpow_natCast]
    rwa [hsimp] at hpow
  -- Step 3: multiply by N ^ (1 - 1 / p)
  have hstep3 := mul_le_mul_of_nonneg_right hstep2 (Real.rpow_nonneg hN_nonneg (1 - 1 / p))
  calc
    (∏ k, a k ^ m k) * N
      = (∏ k, a k ^ m k) * (N ^ (1 / p) * N ^ (1 - 1 / p)) := by
          rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
    _ = (N ^ (1 / p) * ∏ k, a k ^ m k) * N ^ (1 - 1 / p) := by ring
    _ ≤ ((∑ k, a k ^ p) ^ (∑ k, m k)) ^ (1 / p) * N ^ (1 - 1 / p) := hstep3

end B3Block.T04

theorem B3Block.itemT04 : B3Block.ItemT04 :=
  fun _ _ _ a ha m p hp => B3Block.T04.holder a ha m p hp
