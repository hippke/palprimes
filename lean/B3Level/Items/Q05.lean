import B3Level.Statements
import Palprimes.Level.Level

namespace B3Level.Q05

open B3Level Finset Real

lemma xN_pos (N : ℕ) : 0 < xN N := by
  unfold xN
  positivity

lemma one_le_xN (N : ℕ) : 1 ≤ xN N := by
  unfold xN
  exact one_le_pow₀ (by norm_num)

lemma rpow_xN_ge (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, (18 : ℝ) ≤ xN N ^ c₀ := by
  have h1 : 1 < (3 : ℝ) ^ c₀ := Real.one_lt_rpow (by norm_num) hc₀
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (18 : ℝ) h1
  refine ⟨N₁, fun N hN => ?_⟩
  have hpow : ((3 : ℝ) ^ c₀) ^ N₁ ≤ ((3 : ℝ) ^ c₀) ^ (2 * N + 1) :=
    pow_le_pow_right₀ h1.le (by omega)
  have heq : ((3 : ℝ) ^ c₀) ^ (2 * N + 1) = xN N ^ c₀ := by
    unfold xN
    rw [← Real.rpow_natCast ((3 : ℝ) ^ c₀), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [← heq]
  exact hN₁.le.trans hpow

end B3Level.Q05

theorem B3Level.itemQ05 : B3Level.ItemQ05 := by
  intro F c₀ c₁ C' η₁ hF0 hc₀ hc₀₁ hc₁ hC' hη₁ hbound
  set η : ℝ := c₀ * η₁ / 2
  have hη : 0 < η := by positivity
  refine ⟨η, hη, ?_⟩
  obtain ⟨N₁, hN₁⟩ := B3Level.Q05.rpow_xN_ge c₀ hc₀
  have hρ0 : 0 ≤ (3 : ℝ) ^ (-2 * η) := by positivity
  have hρ1 : (3 : ℝ) ^ (-2 * η) < 1 := by
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Palprimes.eventually_poly_geom (4 * C' * (2 : ℝ) ^ η₁) 2 ((3 : ℝ) ^ (-2 * η))
    hρ0 hρ1 1 one_pos
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h18 : (18 : ℝ) ≤ xN N ^ c₀ := hN₁ N (le_trans (le_max_left _ _) hN)
  have hpoly : 4 * C' * (2 : ℝ) ^ η₁ * ((N : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (-2 * η)) ^ N ≤ 1 :=
    hN₂ N (le_trans (le_max_right _ _) hN)
  have hxpos : 0 < xN N := B3Level.Q05.xN_pos N
  have hx1 : 1 ≤ xN N := B3Level.Q05.one_le_xN N
  set S := (Finset.Icc 1 ⌊xN N ^ c₁⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ c₀ < (p : ℝ))
  have hmaps : ∀ p ∈ S, Nat.log 2 p ∈ Finset.range (2 * (2 * N + 1)) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp1 : 1 ≤ p := hp.1.1
    have hp_fl : p ≤ ⌊xN N ^ c₁⌋₊ := hp.1.2
    have hp_real : (p : ℝ) ≤ xN N ^ c₁ :=
      le_trans (by exact_mod_cast hp_fl) (Nat.floor_le (Real.rpow_nonneg hxpos.le c₁))
    have hx_le : xN N ^ c₁ ≤ xN N := by
      calc xN N ^ c₁ ≤ xN N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = xN N := Real.rpow_one _
    have hp_nat : p ≤ 3 ^ (2 * N + 1) := by
      have : (p : ℝ) ≤ ((3 ^ (2 * N + 1) : ℕ) : ℝ) := by
        simpa [xN] using hp_real.trans hx_le
      exact_mod_cast this
    have h34 : 3 ^ (2 * N + 1) < 2 ^ (2 * (2 * N + 1)) := by
      have hlt : 3 ^ (2 * N + 1) < 4 ^ (2 * N + 1) :=
        Nat.pow_lt_pow_left (by norm_num) (by omega)
      have h42 : 4 ^ (2 * N + 1) = 2 ^ (2 * (2 * N + 1)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      omega
    rw [Finset.mem_range]
    exact Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hp_nat h34)
  set B : ℝ := C' * ((N : ℝ) + 1) * (2 : ℝ) ^ η₁ * xN N ^ (-(c₀ * η₁))
  have hB0 : 0 ≤ B := by positivity
  have hfibre : ∀ i ∈ Finset.range (2 * (2 * N + 1)),
      ∑ p ∈ S.filter (fun p => Nat.log 2 p = i), F N p ≤ B := by
    intro i _
    by_cases hne : (S.filter (fun p => Nat.log 2 p = i)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      simp only [Finset.mem_filter] at hp₀
      have hp₀S := hp₀.1
      have hi₀ : Nat.log 2 p₀ = i := hp₀.2
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp₀S
      have hp₀_prime : p₀.Prime := hp₀S.2.1
      have hp₀_lo : xN N ^ c₀ < (p₀ : ℝ) := hp₀S.2.2
      have hp₀_hi : (p₀ : ℝ) ≤ xN N ^ c₁ := by
        have := Nat.floor_le (Real.rpow_nonneg hxpos.le c₁)
        exact le_trans (by exact_mod_cast hp₀S.1.2) this
      set Q : ℕ := 2 ^ i
      have hQ_le_p₀ : Q ≤ p₀ := by
        dsimp only [Q]
        rw [← hi₀]
        exact Nat.pow_log_le_self 2 hp₀_prime.ne_zero
      have hp₀_lt_2Q : p₀ < 2 * Q := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p₀
        rw [hi₀, pow_succ'] at this
        exact this
      have hQ_ub : (Q : ℝ) ≤ xN N ^ c₁ :=
        le_trans (by exact_mod_cast hQ_le_p₀) hp₀_hi
      have h2Q_lb : xN N ^ c₀ < 2 * (Q : ℝ) := by
        have : (p₀ : ℝ) < 2 * (Q : ℝ) := by exact_mod_cast hp₀_lt_2Q
        linarith
      have hQ9 : 9 ≤ Q := by
        have : (18 : ℝ) < 2 * (Q : ℝ) := lt_of_le_of_lt h18 h2Q_lb
        have : (9 : ℝ) < (Q : ℝ) := by linarith
        exact_mod_cast this.le
      have hsub : S.filter (fun p => Nat.log 2 p = i) ⊆ primesIn Q := by
        intro p hp
        simp only [Finset.mem_filter, S, Finset.mem_Icc] at hp
        have hp_prime : p.Prime := hp.1.2.1
        have hp_log : Nat.log 2 p = i := hp.2
        simp only [primesIn, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨?_, ?_⟩, hp_prime⟩
        · dsimp only [Q]
          rw [← hp_log]
          exact Nat.pow_log_le_self 2 hp_prime.ne_zero
        · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
          rw [hp_log, pow_succ'] at this
          exact this
      have hsum_sub : ∑ p ∈ S.filter (fun p => Nat.log 2 p = i), F N p ≤ ∑ p ∈ primesIn Q, F N p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hF0 N p)
      have hQb : ∑ p ∈ primesIn Q, F N p ≤ C' * ((N : ℝ) + 1) * (Q : ℝ) ^ (-η₁) :=
        hbound N Q hQ9 hQ_ub
      have hQ_rpow : (Q : ℝ) ^ (-η₁) ≤ (2 : ℝ) ^ η₁ * xN N ^ (-(c₀ * η₁)) := by
        have hpos_half : 0 < xN N ^ c₀ / 2 := by linarith
        have hle_half : xN N ^ c₀ / 2 ≤ (Q : ℝ) := by linarith
        have hr1 : (Q : ℝ) ^ (-η₁) ≤ (xN N ^ c₀ / 2) ^ (-η₁) :=
          Real.rpow_le_rpow_of_nonpos hpos_half hle_half (by linarith)
        have hr2 : (xN N ^ c₀ / 2) ^ (-η₁) = (2 : ℝ) ^ η₁ * xN N ^ (-(c₀ * η₁)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hxpos.le _) (by norm_num)]
          rw [← Real.rpow_mul hxpos.le, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          ring_nf
        exact hr1.trans_eq hr2
      calc ∑ p ∈ S.filter (fun p => Nat.log 2 p = i), F N p
          ≤ ∑ p ∈ primesIn Q, F N p := hsum_sub
        _ ≤ C' * ((N : ℝ) + 1) * (Q : ℝ) ^ (-η₁) := hQb
        _ ≤ C' * ((N : ℝ) + 1) * ((2 : ℝ) ^ η₁ * xN N ^ (-(c₀ * η₁))) := by
            gcongr
        _ = B := by simp only [B]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      exact hB0
  have htotal : ∑ p ∈ S, F N p ≤ ((2 * (2 * N + 1) : ℕ) : ℝ) * B := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ i ∈ Finset.range (2 * (2 * N + 1)), ∑ p ∈ S.filter (fun p => Nat.log 2 p = i), F N p
        ≤ ∑ _i ∈ Finset.range (2 * (2 * N + 1)), B := Finset.sum_le_sum hfibre
      _ = ((2 * (2 * N + 1) : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcoeff : ((2 * (2 * N + 1) : ℕ) : ℝ) ≤ 4 * ((N : ℝ) + 1) := by
    push_cast
    linarith
  have hrpow_split : xN N ^ (-(c₀ * η₁)) = xN N ^ (-η) * xN N ^ (-η) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    simp only [η]
    ring
  have hx_geom : xN N ^ (-η) ≤ ((3 : ℝ) ^ (-2 * η)) ^ N := by
    unfold xN
    rw [← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((3 : ℝ) ^ (-2 * η)), ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith [hη.le]
  calc ∑ p ∈ S, F N p
      ≤ ((2 * (2 * N + 1) : ℕ) : ℝ) * B := htotal
    _ ≤ (4 * ((N : ℝ) + 1)) * B := mul_le_mul_of_nonneg_right hcoeff hB0
    _ = (4 * C' * (2 : ℝ) ^ η₁ * ((N : ℝ) + 1) ^ 2 * xN N ^ (-η)) * xN N ^ (-η) := by
        simp only [B, hrpow_split]
        ring
    _ ≤ (4 * C' * (2 : ℝ) ^ η₁ * ((N : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (-2 * η)) ^ N) * xN N ^ (-η) := by
        gcongr
    _ ≤ 1 * xN N ^ (-η) := mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hxpos.le _)
    _ = xN N ^ (-η) := one_mul _
