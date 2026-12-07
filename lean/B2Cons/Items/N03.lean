import B2Cons.Statements

open Finset

namespace B2Cons.N03

lemma pow2_rpow (n : ℕ) (e : ℝ) : ((2 : ℝ) ^ n) ^ e = (2 : ℝ) ^ ((n : ℝ) * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

lemma rpow_pow2 (e : ℝ) (n : ℕ) : ((2 : ℝ) ^ e) ^ n = (2 : ℝ) ^ (e * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

end B2Cons.N03

theorem B2Cons.itemN03 : B2Cons.ItemN03 := by
  intro κ hκ
  have hρ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(κ / 2)) := by positivity
  have hρ1 : (2 : ℝ) ^ (-(κ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨n₀, hn₀⟩ := Palprimes.eventually_poly_geom 2 1 _ hρ0 hρ1 1 one_pos
  refine ⟨max n₀ 1, fun N hN => ?_⟩
  have hNn : n₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have h1 : 2 * ((N : ℝ) + 1) * ((2 : ℝ) ^ (-(κ / 2))) ^ N ≤ 1 := by
    have := hn₀ N hNn
    simpa only [pow_one] using this
  have hc0 : 0 ≤ ((2 : ℝ) ^ (-(κ / 2))) ^ N := by positivity
  have hsq : ((2 : ℝ) ^ N) ^ (-κ) = ((2 : ℝ) ^ (-(κ / 2))) ^ N * ((2 : ℝ) ^ (-(κ / 2))) ^ N := by
    rw [B2Cons.N03.pow2_rpow, B2Cons.N03.rpow_pow2, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hsmall : ((2 : ℝ) ^ (-(κ / 2))) ^ N ≤ (2 : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * (-(κ / 8))) := by
    rw [B2Cons.N03.rpow_pow2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hN1)]
  have hR : B2Level.xN N ^ (-(κ / 8)) = (2 : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * (-(κ / 8))) := by
    unfold B2Level.xN
    exact B2Cons.N03.pow2_rpow (2 * N + 1) (-(κ / 8))
  have hfin : 2 * ((N : ℝ) + 1) * (((2 : ℝ) ^ (-(κ / 2))) ^ N * ((2 : ℝ) ^ (-(κ / 2))) ^ N)
      ≤ ((2 : ℝ) ^ (-(κ / 2))) ^ N := by
    have e : 2 * ((N : ℝ) + 1) * (((2 : ℝ) ^ (-(κ / 2))) ^ N * ((2 : ℝ) ^ (-(κ / 2))) ^ N)
        = (2 * ((N : ℝ) + 1) * ((2 : ℝ) ^ (-(κ / 2))) ^ N) * ((2 : ℝ) ^ (-(κ / 2))) ^ N := by
      ring
    rw [e]
    calc (2 * ((N : ℝ) + 1) * ((2 : ℝ) ^ (-(κ / 2))) ^ N) * ((2 : ℝ) ^ (-(κ / 2))) ^ N
        ≤ 1 * ((2 : ℝ) ^ (-(κ / 2))) ^ N := mul_le_mul_of_nonneg_right h1 hc0
      _ = ((2 : ℝ) ^ (-(κ / 2))) ^ N := one_mul _
  rw [hsq, hR]
  exact hfin.trans hsmall
