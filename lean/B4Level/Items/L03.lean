import B4Level.Statements
import Palprimes.Level.Level

namespace B4Level.L03

open B4Level Finset Real
open scoped ArithmeticFunction.omega

lemma xN_pos (N : ℕ) : 0 < xN N := by
  unfold xN
  positivity

lemma one_lt_xN (N : ℕ) : 1 < xN N := by
  unfold xN
  exact one_lt_pow₀ (by norm_num) (by omega)

lemma log_xN (N : ℕ) : Real.log (xN N) = ((2 * N + 1 : ℕ) : ℝ) * Real.log 4 := by
  unfold xN
  rw [Real.log_pow]

lemma harmonic_le (N : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    ∑ e ∈ Icc 1 ⌊xN N ^ θ⌋₊, (3 : ℝ) ^ ω e / e ≤ (1 + Real.log (xN N)) ^ 3 := by
  set D := ⌊xN N ^ θ⌋₊
  set L := Real.log (xN N)
  have hL0 : 0 < L := Real.log_pos (one_lt_xN N)
  refine le_trans (Palprimes.sum_three_pow_omega_div_le D) ?_
  have h0 : 0 ≤ ∑ a ∈ Icc 1 D, (1 : ℝ) / a :=
    Finset.sum_nonneg (fun a _ => by positivity)
  have h1 := Palprimes.sum_inv_le_log D
  have hlogD : Real.log D ≤ L := by
    rcases Nat.eq_zero_or_pos D with h | h
    · rw [h]
      simp
      exact hL0.le
    · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast h
      have hx1 : 1 ≤ xN N := (one_lt_xN N).le
      have hDx : (D : ℝ) ≤ xN N := by
        have hfl := Nat.floor_le (Real.rpow_nonneg (xN_pos N).le θ)
        refine le_trans hfl ?_
        calc xN N ^ θ ≤ xN N ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ = xN N := Real.rpow_one _
      exact Real.log_le_log (by linarith) hDx
  have hsum : ∑ a ∈ Icc 1 D, (1 : ℝ) / a ≤ 1 + L := by linarith
  gcongr

lemma poly_le_exp (c L : ℝ) (hc : 0 < c) (h1s : 1 ≤ Real.sqrt L)
    (hs : 96 * 5040 / (c / 2) ^ 7 ≤ Real.sqrt L) :
    12 * (1 + L) ^ 3 ≤ Real.exp ((c / 2) * Real.sqrt L) := by
  set s := Real.sqrt L
  have hs0 : 0 ≤ s := by linarith
  have hL0 : 0 ≤ L := by
    by_contra h
    have : Real.sqrt L = 0 := Real.sqrt_eq_zero_of_nonpos (not_le.1 h).le
    linarith
  have hs2 : s ^ 2 = L := Real.sq_sqrt hL0
  have h1L : 1 + L ≤ 2 * s ^ 2 := by
    have : 1 ≤ s ^ 2 := by nlinarith
    linarith
  have hpow : 12 * (1 + L) ^ 3 ≤ 96 * s ^ 6 := by
    calc 12 * (1 + L) ^ 3 ≤ 12 * (2 * s ^ 2) ^ 3 := by gcongr
      _ = 96 * s ^ 6 := by ring
  have hc2 : 0 < c / 2 := by linarith
  have hc7 : 0 < (c / 2) ^ 7 := pow_pos hc2 7
  have h64 : 96 ≤ (c / 2) ^ 7 * s / 5040 := by
    rw [le_div_iff₀ (by norm_num)]
    rw [div_le_iff₀ hc7] at hs
    linarith
  have hs6 : 0 ≤ s ^ 6 := pow_nonneg hs0 6
  have h7 : 96 * s ^ 6 ≤ ((c / 2) * s) ^ 7 / ((Nat.factorial 7 : ℕ) : ℝ) := by
    have hfac : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hfac]
    calc 96 * s ^ 6 ≤ ((c / 2) ^ 7 * s / 5040) * s ^ 6 :=
          mul_le_mul_of_nonneg_right h64 hs6
      _ = ((c / 2) * s) ^ 7 / 5040 := by ring
  have hexp := @Real.pow_div_factorial_le_exp ((c / 2) * s) (mul_nonneg hc2.le hs0) 7
  exact hpow.trans (h7.trans hexp)

end B4Level.L03

theorem B4Level.itemL03 : B4Level.ItemL03 := by
  intro θ c hθ0 hθ1 hc
  have hcard : (Palprimes.bigB 4).divisors.card = 12 := by decide +kernel
  have hlog3 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set M : ℝ := max 1 (96 * 5040 / (c / 2) ^ 7)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMs : 96 * 5040 / (c / 2) ^ 7 ≤ M := le_max_right _ _
  refine ⟨⌈M ^ 2 / Real.log 4⌉₊, fun N hN => ?_⟩
  have hN_real : M ^ 2 / Real.log 4 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have h2N1 : (N : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N ≤ 2 * N + 1)
  have hML : M ^ 2 ≤ Real.log (xN N) := by
    rw [B4Level.L03.log_xN]
    rw [div_le_iff₀ hlog3] at hN_real
    calc M ^ 2 ≤ (N : ℝ) * Real.log 4 := hN_real
      _ ≤ ((2 * N + 1 : ℕ) : ℝ) * Real.log 4 := mul_le_mul_of_nonneg_right h2N1 hlog3.le
  have hMs_sqrt : M ≤ Real.sqrt (Real.log (xN N)) := Real.le_sqrt_of_sq_le hML
  have h1s : 1 ≤ Real.sqrt (Real.log (xN N)) := hM1.trans hMs_sqrt
  have hs : 96 * 5040 / (c / 2) ^ 7 ≤ Real.sqrt (Real.log (xN N)) := hMs.trans hMs_sqrt
  have hpoly := B4Level.L03.poly_le_exp c (Real.log (xN N)) hc h1s hs
  have hharm := B4Level.L03.harmonic_le N hθ0 hθ1
  have hexp_nonneg : 0 ≤ Real.exp (-c * Real.sqrt (Real.log (xN N))) := (Real.exp_pos _).le
  rw [hcard]
  simp only [Nat.cast_ofNat]
  calc (12 : ℝ) * (∑ e ∈ Finset.Icc 1 ⌊xN N ^ θ⌋₊, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) *
        Real.exp (-c * Real.sqrt (Real.log (xN N)))
      ≤ (12 : ℝ) * (1 + Real.log (xN N)) ^ 3 * Real.exp (-c * Real.sqrt (Real.log (xN N))) := by
          gcongr
    _ ≤ Real.exp ((c / 2) * Real.sqrt (Real.log (xN N))) *
          Real.exp (-c * Real.sqrt (Real.log (xN N))) := by
          gcongr
    _ = Real.exp (-(c / 2) * Real.sqrt (Real.log (xN N))) := by
          rw [← Real.exp_add]
          congr 1
          ring
