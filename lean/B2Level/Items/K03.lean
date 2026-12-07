import B2Level.Statements

namespace B2Level.K03
open B2Level Finset

lemma rpow_Y (N : ℕ) (c : ℝ) : ((2 : ℝ) ^ N) ^ c = Real.exp (c * ((N : ℝ) * Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  congr 1
  ring

lemma E_bound (N : ℕ) : (10 * (2 : ℝ) ^ (2 * N + 1)) ^ (1 / 10 ^ 8 : ℝ) ≤
    Real.exp (1 / 10 ^ 8 * (Real.log 10 + Real.log 2)) *
      Real.exp (2 / 10 ^ 8 * ((N : ℝ) * Real.log 2)) := by
  rw [← Real.exp_add, Real.rpow_def_of_pos (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  apply le_of_eq
  congr 1
  push_cast
  ring

lemma exp_nat_pow (N : ℕ) (x : ℝ) : Real.exp x ^ N = Real.exp ((N : ℝ) * x) := by
  rw [← Real.exp_natCast_mul]

end B2Level.K03

open Finset in
theorem B2Level.itemK03 : B2Level.ItemK03 := by
  intro A A' Ce B k hCe hB
  unfold B2Level.kap0
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hK0pos : 0 < Real.exp (1 / 10 ^ 8 * (Real.log 10 + Real.log 2)) := Real.exp_pos _
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = Real.exp (1 / 10 ^ 8 * (Real.log 10 + Real.log 2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * |A'| + 2 * Ce * K0 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD, hK0]
    have h1 : 0 ≤ 2 * Ce * Real.exp (1 / 10 ^ 8 * (Real.log 10 + Real.log 2)) :=
      mul_nonneg (mul_nonneg (by norm_num) hCe) hK0pos.le
    have h2 := abs_nonneg A'
    linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = Real.exp (A + 1 / 10 ^ 6 * (k : ℝ)) * D := ⟨_, rfl⟩
  obtain ⟨ρ1, hρ1⟩ : ∃ r : ℝ, r = Real.exp (-(1 / 10 ^ 6 - 3 * (1 / 10 ^ 8) * Real.log 2)) :=
    ⟨_, rfl⟩
  obtain ⟨ρ3, hρ3⟩ : ∃ r : ℝ, r = Real.exp (-(5 * (1 / 10 ^ 8) * Real.log 2)) := ⟨_, rfl⟩
  have hρ1_0 : 0 ≤ ρ1 := by rw [hρ1]; exact (Real.exp_pos _).le
  have hρ3_0 : 0 ≤ ρ3 := by rw [hρ3]; exact (Real.exp_pos _).le
  have hρ1_1 : ρ1 < 1 := by
    rw [hρ1]
    exact (Real.exp_lt_exp.2 (show -(1 / 10 ^ 6 - 3 * (1 / 10 ^ 8) * Real.log 2) < (0 : ℝ) by
      linarith)).trans_eq Real.exp_zero
  have hρ3_1 : ρ3 < 1 := by
    rw [hρ3]
    exact (Real.exp_lt_exp.2 (show -(5 * (1 / 10 ^ 8) * Real.log 2) < (0 : ℝ) by linarith)).trans_eq
      Real.exp_zero
  -- thresholds
  obtain ⟨n1, hn1⟩ := Palprimes.eventually_poly_geom C1 0 ρ1 hρ1_0 hρ1_1 (1 / 2) (by norm_num)
  obtain ⟨n3, hn3⟩ := Palprimes.eventually_poly_geom (32 * B) 1 ρ3 hρ3_0 hρ3_1 (1 / 2) (by norm_num)
  refine ⟨max n1 n3, fun N hN n hnk => ?_⟩
  have hN1 : n1 ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : n3 ≤ N := le_trans (le_max_right _ _) hN
  have h1 := hn1 N hN1
  have h3 := hn3 N hN3
  simp only [pow_zero, pow_one] at h1 h3
  rw [K03.rpow_Y N (-(6 * (1 / 10 ^ 8))), K03.rpow_Y N (-(1 / 10 ^ 8))]
  have hnk' : (N : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hnk
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have he2 : 1 ≤ Real.exp (2 / 10 ^ 8 * ((N : ℝ) * Real.log 2)) :=
    Real.one_le_exp (by positivity)
  have hE := K03.E_bound N
  rw [← hK0] at hE
  -- first summand
  have ha1 : Real.exp (-(1 / 10 ^ 6) * (n : ℝ) + A) ≤
      Real.exp (A + 1 / 10 ^ 6 * (k : ℝ)) * Real.exp (-(1 / 10 ^ 6) * (N : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hCE : Ce * (10 * (2 : ℝ) ^ (2 * N + 1)) ^ (1 / 10 ^ 8 : ℝ) ≤
      Ce * (K0 * Real.exp (2 / 10 ^ 8 * ((N : ℝ) * Real.log 2))) :=
    mul_le_mul_of_nonneg_left hE hCe
  have hb : 4 * A' + 2 * (Ce * (10 * (2 : ℝ) ^ (2 * N + 1)) ^ (1 / 10 ^ 8 : ℝ)) ≤
      D * Real.exp (2 / 10 ^ 8 * ((N : ℝ) * Real.log 2)) := by
    rw [hD]
    have hA : 4 * A' ≤ 4 * |A'| * Real.exp (2 / 10 ^ 8 * ((N : ℝ) * Real.log 2)) := by
      have h1 := le_abs_self A'
      have h2 := abs_nonneg A'
      nlinarith
    linarith [hA, hCE]
  have hp1 : Real.exp (-(1 / 10 ^ 6) * (n : ℝ) + A) *
      (4 * A' + 2 * (Ce * (10 * (2 : ℝ) ^ (2 * N + 1)) ^ (1 / 10 ^ 8 : ℝ))) ≤
      Real.exp (A + 1 / 10 ^ 6 * (k : ℝ)) * Real.exp (-(1 / 10 ^ 6) * (N : ℝ)) *
        (D * Real.exp (2 / 10 ^ 8 * ((N : ℝ) * Real.log 2))) := by
    calc _ ≤ Real.exp (-(1 / 10 ^ 6) * (n : ℝ) + A) *
          (D * Real.exp (2 / 10 ^ 8 * ((N : ℝ) * Real.log 2))) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right ha1 (mul_nonneg hD0 (Real.exp_pos _).le)
  have hpow1 : Real.exp (-(1 / 10 ^ 6) * (N : ℝ)) *
      Real.exp (2 / 10 ^ 8 * ((N : ℝ) * Real.log 2)) =
      Real.exp (-(1 / 10 ^ 8) * ((N : ℝ) * Real.log 2)) * ρ1 ^ N := by
    rw [hρ1, K03.exp_nat_pow, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have key1 : Real.exp (A + 1 / 10 ^ 6 * (k : ℝ)) * Real.exp (-(1 / 10 ^ 6) * (N : ℝ)) *
      (D * Real.exp (2 / 10 ^ 8 * ((N : ℝ) * Real.log 2))) =
      Real.exp (-(1 / 10 ^ 8) * ((N : ℝ) * Real.log 2)) * (C1 * ρ1 ^ N) := by
    rw [hC1]
    linear_combination (Real.exp (A + 1 / 10 ^ 6 * (k : ℝ)) * D) * hpow1
  have hT1 := hp1.trans (le_of_eq key1)
  -- second summand
  have hT2 : (32 * (N : ℝ) + 18) * B * Real.exp (-(6 * (1 / 10 ^ 8)) * ((N : ℝ) * Real.log 2)) ≤
      Real.exp (-(1 / 10 ^ 8) * ((N : ℝ) * Real.log 2)) * (32 * B * ((N : ℝ) + 1) * ρ3 ^ N) := by
    have hpow3 : Real.exp (-(6 * (1 / 10 ^ 8)) * ((N : ℝ) * Real.log 2)) =
        Real.exp (-(1 / 10 ^ 8) * ((N : ℝ) * Real.log 2)) * ρ3 ^ N := by
      rw [hρ3, K03.exp_nat_pow, ← Real.exp_add]
      congr 1
      ring
    have hBn : (32 * (N : ℝ) + 18) * B ≤ 32 * B * ((N : ℝ) + 1) := by nlinarith
    have hE3 : 0 ≤ Real.exp (-(1 / 10 ^ 8) * ((N : ℝ) * Real.log 2)) * ρ3 ^ N :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hρ3_0 N)
    rw [hpow3]
    calc (32 * (N : ℝ) + 18) * B *
          (Real.exp (-(1 / 10 ^ 8) * ((N : ℝ) * Real.log 2)) * ρ3 ^ N)
        = ((32 * (N : ℝ) + 18) * B) * (Real.exp (-(1 / 10 ^ 8) * ((N : ℝ) * Real.log 2)) * ρ3 ^ N) := by
          ring
      _ ≤ (32 * B * ((N : ℝ) + 1)) * (Real.exp (-(1 / 10 ^ 8) * ((N : ℝ) * Real.log 2)) * ρ3 ^ N) :=
          mul_le_mul_of_nonneg_right hBn hE3
      _ = _ := by ring
  -- combine
  have hsum : C1 * ρ1 ^ N + 32 * B * ((N : ℝ) + 1) * ρ3 ^ N ≤ 1 := by linarith [h1, h3]
  have hfin := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-(1 / 10 ^ 8) * ((N : ℝ) * Real.log 2))).le
  linarith [hT1, hT2, hfin]
