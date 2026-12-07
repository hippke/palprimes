import B2Cons.Statements

namespace B2Cons.F02

open Finset

lemma exists_key : ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ N : ℕ, 2500 ≤ N → ∀ D : ℕ, 1 ≤ D →
    (D : ℝ) ≤ ((2 : ℝ) ^ (2 * N + 1)) ^ ((6 : ℝ) / 25) → ∀ k : ℤ,
    ∑ q ∈ (Icc 2 D).filter (fun q => Nat.Coprime q 6),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h ∈ Palprimes.redRes q, Palprimes.Fprod 2 N ((h : ℝ) / q + (k : ℝ) / 6) ≤
      (Nat.log 2 D : ℝ) * (K0 * (((Nat.sqrt N : ℕ) : ℝ) + 1) ^ 4 * Palprimes.rhoL 2 ^ Nat.sqrt N) := by
  obtain ⟨Cw, hCw⟩ := Palprimes.three_pow_omega_le_rpow (Palprimes.del0 2) (Palprimes.del0_pos 2 le_rfl)
  obtain ⟨Ce, hCe⟩ := Palprimes.card_divisors_le_rpow (Palprimes.del0 2) (Palprimes.del0_pos 2 le_rfl)
  have hCw0 : 0 ≤ Cw := by
    have := hCw 1 le_rfl
    simp [ArithmeticFunction.cardDistinctFactors_one] at this
    linarith
  have hCe0 : 0 ≤ Ce := by
    have := hCe 1 le_rfl
    simp at this
    linarith
  have hF : ∀ N : ℕ, ∀ α : ℝ, Palprimes.Fprod 2 N α =
      ∏ n ∈ Ico 1 N, Real.sqrt (Palprimes.psiB 2 (Palprimes.cK 2 N n * α)) := fun N α => rfl
  refine ⟨Cw * (1 + 50 * Ce * 2) * (32 * 2 ^ 2 + 12) * Real.exp (5 * Palprimes.colC 2) +
      Cw * (1 + 18 * Ce * 2) * (32 * 2 ^ 2 + 12) * Real.exp (Palprimes.m0 2) ^ 150,
    by positivity, fun N hN D hD1 hD k => ?_⟩
  have hfar := Palprimes.farey_total_le 2 le_rfl Cw Ce hCw0 hCe0 hCw hCe N D hN
    (by exact_mod_cast hD) hD1 k
    ((Cw * (1 + 50 * Ce * 2) * (32 * 2 ^ 2 + 12) * Real.exp (5 * Palprimes.colC 2) +
      Cw * (1 + 18 * Ce * 2) * (32 * 2 ^ 2 + 12) * Real.exp (Palprimes.m0 2) ^ 150) *
      (((Nat.sqrt N : ℕ) : ℝ) + 1) ^ 4 * Palprimes.rhoL 2 ^ Nat.sqrt N)
    (by push_cast; ring)
  rw [show Palprimes.bigB 2 = 6 from rfl] at hfar
  simp only [Nat.cast_ofNat] at hfar
  simp only [hF]
  exact hfar

end B2Cons.F02

open Finset

theorem B2Cons.itemF02 : B2Cons.ItemF02 := by
  unfold B2Cons.ItemF02
  intro A
  obtain ⟨K0, hK0, hkey⟩ := B2Cons.F02.exists_key
  obtain ⟨s₀, hs₀⟩ := Palprimes.eventually_poly_geom (3 * K0) (6 + 2 * A) (Palprimes.rhoL 2)
    (Palprimes.rhoL_nonneg 2) (Palprimes.rhoL_lt_one 2 le_rfl) 1 one_pos
  refine ⟨max 2500 (s₀ * s₀), fun n hn D hD k => ?_⟩
  have hN : 2500 ≤ n := le_trans (le_max_left _ _) hn
  have hss : s₀ * s₀ ≤ n := le_trans (le_max_right _ _) hn
  have hs : s₀ ≤ Nat.sqrt n := Nat.le_sqrt.2 hss
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ A := by positivity
  rw [le_div_iff₀ hpos]
  rcases Nat.eq_zero_or_pos D with rfl | hD1
  · simp
  have hD' := hkey n hN D hD1 hD k
  have hnlt : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hDle : D ≤ 2 ^ (2 * n + 1) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) := one_le_pow₀ (by norm_num)
    have h2 : ((2 : ℝ) ^ (2 * n + 1)) ^ ((6 : ℝ) / 25) ≤ (2 : ℝ) ^ (2 * n + 1) := by
      calc ((2 : ℝ) ^ (2 * n + 1)) ^ ((6 : ℝ) / 25) ≤ ((2 : ℝ) ^ (2 * n + 1)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = (2 : ℝ) ^ (2 * n + 1) := Real.rpow_one _
    have h3 : (D : ℝ) ≤ ((2 ^ (2 * n + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hlog : Nat.log 2 D ≤ 2 * n + 1 :=
    (Nat.log_mono_right hDle).trans (le_of_eq (Nat.log_pow (by norm_num) _))
  have hlogR : (Nat.log 2 D : ℝ) ≤ 3 * ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    have h1 : (Nat.log 2 D : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hlog
    have h2 : (n : ℝ) + 1 ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
      have : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := hnlt
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hρ0 : 0 ≤ Palprimes.rhoL 2 := Palprimes.rhoL_nonneg 2
  have hKq : 0 ≤ K0 * (((Nat.sqrt n : ℕ) : ℝ) + 1) ^ 4 * Palprimes.rhoL 2 ^ Nat.sqrt n :=
    mul_nonneg (mul_nonneg hK0 (by positivity)) (pow_nonneg hρ0 _)
  have hS0 : (0 : ℝ) ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by positivity
  have hnS : (n : ℝ) + 1 ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    have : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := hnlt
    exact_mod_cast this
  have hA : ((n : ℝ) + 1) ^ A ≤ ((Nat.sqrt n : ℝ) + 1) ^ (2 * A) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hnS A
  have hmain := hs₀ (Nat.sqrt n) hs
  have e : ∀ x K r : ℝ, 3 * x ^ 2 * (K * x ^ 4 * r) * x ^ (2 * A) = 3 * K * x ^ (6 + 2 * A) * r := by
    intro x K r
    rw [show 6 + 2 * A = 2 + 4 + 2 * A by omega, pow_add, pow_add]
    ring
  calc _ ≤ ((Nat.log 2 D : ℝ) * (K0 * (((Nat.sqrt n : ℕ) : ℝ) + 1) ^ 4 * Palprimes.rhoL 2 ^ Nat.sqrt n)) *
        ((n : ℝ) + 1) ^ A := mul_le_mul_of_nonneg_right hD' hpos.le
    _ ≤ (3 * ((Nat.sqrt n : ℝ) + 1) ^ 2 * (K0 * (((Nat.sqrt n : ℕ) : ℝ) + 1) ^ 4 * Palprimes.rhoL 2 ^ Nat.sqrt n)) *
        (((Nat.sqrt n : ℝ) + 1) ^ (2 * A)) := by
          apply mul_le_mul _ hA (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hlogR hKq
    _ = 3 * K0 * (((Nat.sqrt n : ℝ) + 1)) ^ (6 + 2 * A) * Palprimes.rhoL 2 ^ Nat.sqrt n := e _ _ _
    _ ≤ 1 := hmain
