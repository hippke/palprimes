import B4Level.Statements

namespace B4Level.Q04
open B4Level B3Block Finset

lemma mw4_nonneg (g : ℕ → ℝ) : 0 ≤ Omega3.mw4 4 g := by
  unfold Omega3.mw4
  exact Finset.sum_nonneg fun s _ => sq_nonneg _

/-- `Nat.log 2 (H · 3^(2N+1)) ≤ H + 4N + 2`. -/
lemma log_bound (H N : ℕ) : Nat.log 2 (H * 4 ^ (2 * N + 1)) ≤ H + 4 * N + 2 := by
  rcases Nat.eq_zero_or_pos H with hH | hH
  · subst hH
    simp
  · have hH2 : H < 2 ^ H := Nat.lt_two_pow_self
    have h4 : (4 : ℕ) ^ (2 * N + 1) = 2 ^ (4 * N + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      ring_nf
    have hlt : H * 4 ^ (2 * N + 1) < 2 ^ (H + (4 * N + 2)) := by
      rw [pow_add 2 H (4 * N + 2), ← h4]
      calc H * 4 ^ (2 * N + 1) ≤ H * 4 ^ (2 * N + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
        _ < 2 ^ H * 4 ^ (2 * N + 1) := by gcongr
    have hne : H * 4 ^ (2 * N + 1) ≠ 0 := by positivity
    have := Nat.log_lt_of_lt_pow hne hlt
    omega

/-- The `M`-bound: `q^(5/4) · M^j ≤ 9^(5/4)` whenever `M ≤ 3^(-5/4)` and `q ≤ 9 · 4^j`. -/
lemma M_bound (q M : ℝ) (j : ℕ) (hq0 : 0 ≤ q) (hq : q ≤ 16 * 4 ^ j) (hM0 : 0 ≤ M)
    (hM : M ≤ (4 : ℝ) ^ (-(1 + 1 / 5) : ℝ)) :
    q ^ ((6 : ℝ) / 5) * M ^ j ≤ (16 : ℝ) ^ ((6 : ℝ) / 5) := by
  have hMj : M ^ j ≤ ((4 : ℝ) ^ (-(1 + 1 / 5) : ℝ)) ^ j := pow_le_pow_left₀ hM0 hM j
  have hV : (((4 : ℝ)) ^ j) ^ ((6 : ℝ) / 5) = (4 : ℝ) ^ ((j : ℝ) * ((6 : ℝ) / 5)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hR : ((4 : ℝ) ^ (-(1 + 1 / 5) : ℝ)) ^ j = (4 : ℝ) ^ ((j : ℝ) * (-(1 + 1 / 5) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hprod : ((4 : ℝ) ^ (-(1 + 1 / 5) : ℝ)) ^ j * (((4 : ℝ)) ^ j) ^ ((6 : ℝ) / 5) = 1 := by
    rw [hR, hV, ← Real.rpow_add (by norm_num)]
    rw [show (j : ℝ) * (-(1 + 1 / 5) : ℝ) + (j : ℝ) * ((6 : ℝ) / 5) = 0 by ring, Real.rpow_zero]
  have hq' : q ^ ((6 : ℝ) / 5) ≤ (16 * 4 ^ j) ^ ((6 : ℝ) / 5) :=
    Real.rpow_le_rpow hq0 hq (by norm_num)
  have hq2 : (16 * (4 : ℝ) ^ j) ^ ((6 : ℝ) / 5) =
      (16 : ℝ) ^ ((6 : ℝ) / 5) * ((4 : ℝ) ^ j) ^ ((6 : ℝ) / 5) :=
    Real.mul_rpow (by norm_num) (by positivity)
  have hq3 : q ^ ((6 : ℝ) / 5) ≤ (16 : ℝ) ^ ((6 : ℝ) / 5) * ((4 : ℝ) ^ j) ^ ((6 : ℝ) / 5) := by
    rw [← hq2]
    exact hq'
  calc q ^ ((6 : ℝ) / 5) * M ^ j
      ≤ ((16 : ℝ) ^ ((6 : ℝ) / 5) * ((4 : ℝ) ^ j) ^ ((6 : ℝ) / 5)) *
          ((4 : ℝ) ^ (-(1 + 1 / 5) : ℝ)) ^ j :=
        mul_le_mul hq3 hMj (pow_nonneg hM0 j) (by positivity)
    _ = (16 : ℝ) ^ ((6 : ℝ) / 5) * (((4 : ℝ) ^ (-(1 + 1 / 5) : ℝ)) ^ j *
          ((4 : ℝ) ^ j) ^ ((6 : ℝ) / 5)) := by ring
    _ = (16 : ℝ) ^ ((6 : ℝ) / 5) := by rw [hprod, mul_one]

end B4Level.Q04

theorem B4Level.itemQ04 : B4Level.ItemQ04 := by
  intro hG H p ψ C c₁ hp0 hp1 hC hc₁0 hc₁1 hψ
  have hG' : Omega3.IsDigitWeight 4 g4 ∧ 0 < g4 0 ∧ 0 < g4 1 ∧ (∀ a, g4 a ≤ 3 / 10) ∧
      Omega3.mw4 4 g4 ≤ (4 : ℝ) ^ (-(1 + 1 / 5) : ℝ) := hG
  have hM := hG'.2.2.2.2
  have hK0 : (0 : ℝ) < (16 : ℝ) ^ ((6 : ℝ) / 5) := by positivity
  have hHR : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  refine ⟨16 * C + 4 * ((H : ℝ) + 4) + 4 * (16 : ℝ) ^ ((6 : ℝ) / 5), by linarith, ?_⟩
  intro N Q hQ9 hQN
  have hq9 : (16 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ9
  have hq0 : (0 : ℝ) < (Q : ℝ) := by linarith
  -- the block index `j`: `4^(j+1) ≤ Q < 4^(j+2)`
  have hL2 : 2 ≤ Nat.log 4 Q := Nat.le_log_of_pow_le (by norm_num) (by simpa using hQ9)
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 4 Q = j + 1 := ⟨Nat.log 4 Q - 1, by omega⟩
  have hlo : 4 ^ (j + 1) ≤ Q := by
    have := Nat.pow_log_le_self 4 (show Q ≠ 0 by omega)
    rwa [hj] at this
  have hhi : Q < 4 ^ (j + 2) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) Q
    rw [hj] at this
    exact this
  have hj1 : 1 ≤ j := by omega
  have hq9j : (Q : ℝ) ≤ 16 * 4 ^ j := by
    have h : (Q : ℝ) < 4 ^ (j + 2) := by exact_mod_cast hhi
    rw [pow_add] at h
    norm_num at h
    linarith
  -- `j < N`
  have hQR : (4 : ℝ) ^ (j + 1) ≤ (Q : ℝ) := by exact_mod_cast hlo
  have hxc : (B4Level.xN N) ^ c₁ = (4 : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * c₁) := by
    unfold B4Level.xN
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hxc] at hQN
  have hjN : ((j + 1 : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) * c₁ := by
    have h := le_trans hQR hQN
    rw [← Real.rpow_natCast] at h
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 4)).1 h
  have hjN' : j < N := by
    push_cast at hjN
    have h1 : (j : ℝ) < N := by
      nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * N + 1) (by linarith : (0 : ℝ) < 1 / 2 - c₁)]
    exact_mod_cast h1
  refine ⟨j, (Q : ℝ) ^ (-(1 / 24 : ℝ)), hj1, hjN', ?_, Real.rpow_pos_of_pos hq0 _, ?_⟩
  · calc 2 * 4 ^ (2 * j + 1) ≤ 4 * 4 ^ (2 * j + 1) := Nat.mul_le_mul_right _ (by norm_num)
      _ = (4 ^ (j + 1)) ^ 2 := by ring
      _ ≤ Q ^ 2 := Nat.pow_le_pow_left hlo 2
  have hE0 : 0 < (Q : ℝ) ^ (-((1 - p) / 24)) := Real.rpow_pos_of_pos hq0 _
  have hw0 : 0 < (Q : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hq0 _
  have h1 : ((Q : ℝ) ^ (-(1 / 24 : ℝ))) ^ (1 - p) = (Q : ℝ) ^ (-((1 - p) / 24)) := by
    rw [← Real.rpow_mul hq0.le]
    congr 1
    ring
  have h2 : ((Q : ℝ) ^ (-(1 / 24 : ℝ)))⁻¹ ^ 3 = (Q : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_neg hq0.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  rw [h1, h2]
  -- the three ingredients
  have hX : (Q : ℝ) * (4 : ℝ) ^ (-ψ * (N : ℝ)) ≤ 4 := by
    have e1 : (Q : ℝ) * (4 : ℝ) ^ (-ψ * (N : ℝ)) ≤
        (4 : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * c₁) * (4 : ℝ) ^ (-ψ * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hQN (by positivity)
    rw [← Real.rpow_add (by norm_num)] at e1
    have e2 : (4 : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * c₁ + -ψ * (N : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (by linarith : (0 : ℝ) ≤ ψ - 2 * c₁)])
    rw [Real.rpow_one] at e2
    linarith
  have hLg : ((Nat.log 2 (H * 4 ^ (2 * N + 1)) : ℕ) : ℝ) ≤ ((H : ℝ) + 4) * ((N : ℝ) + 1) := by
    have h := B4Level.Q04.log_bound H N
    have h' : ((Nat.log 2 (H * 4 ^ (2 * N + 1)) : ℕ) : ℝ) ≤ (H : ℝ) + 4 * N + 2 := by
      exact_mod_cast h
    nlinarith [mul_nonneg hHR (Nat.cast_nonneg (α := ℝ) N)]
  have hEw : 1 ≤ (Q : ℝ) ^ (-((1 - p) / 24)) * (Q : ℝ) ^ ((3 : ℝ) / 40) := by
    rw [← Real.rpow_add hq0]
    exact Real.one_le_rpow (by linarith) (by linarith)
  have hqM : (Q : ℝ) ^ ((6 : ℝ) / 5) * (Omega3.mw4 4 g4) ^ j ≤ (16 : ℝ) ^ ((6 : ℝ) / 5) :=
    B4Level.Q04.M_bound (Q : ℝ) (Omega3.mw4 4 g4) j hq0.le hq9j (B4Level.Q04.mw4_nonneg g4) hM
  have hww : (Q : ℝ) ^ ((1 : ℝ) / 8) * (Q : ℝ) ^ ((3 : ℝ) / 40) = (Q : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_add hq0]
    norm_num
  have hq54 : (Q : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 5) = (Q : ℝ) ^ ((6 : ℝ) / 5) := by
    rw [show (6 : ℝ) / 5 = 1 + 1 / 5 by norm_num, Real.rpow_add hq0, Real.rpow_one]
  have hT3 : (Q : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 8) * (Omega3.mw4 4 g4) ^ j ≤
      (16 : ℝ) ^ ((6 : ℝ) / 5) * (Q : ℝ) ^ (-((1 - p) / 24)) := by
    have hnn : 0 ≤ (Q : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 8) * (Omega3.mw4 4 g4) ^ j :=
      mul_nonneg (mul_nonneg hq0.le hw0.le) (pow_nonneg (B4Level.Q04.mw4_nonneg g4) j)
    calc (Q : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 8) * (Omega3.mw4 4 g4) ^ j
        ≤ (Q : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 8) * (Omega3.mw4 4 g4) ^ j *
            ((Q : ℝ) ^ (-((1 - p) / 24)) * (Q : ℝ) ^ ((3 : ℝ) / 40)) := le_mul_of_one_le_right hnn hEw
      _ = (Q : ℝ) ^ (-((1 - p) / 24)) *
            ((Q : ℝ) * ((Q : ℝ) ^ ((1 : ℝ) / 8) * (Q : ℝ) ^ ((3 : ℝ) / 40)) * (Omega3.mw4 4 g4) ^ j) := by
          ring
      _ = (Q : ℝ) ^ (-((1 - p) / 24)) * ((Q : ℝ) ^ ((6 : ℝ) / 5) * (Omega3.mw4 4 g4) ^ j) := by
          rw [hww, hq54]
      _ ≤ (Q : ℝ) ^ (-((1 - p) / 24)) * (16 : ℝ) ^ ((6 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hqM hE0.le
      _ = (16 : ℝ) ^ ((6 : ℝ) / 5) * (Q : ℝ) ^ (-((1 - p) / 24)) := by ring
  -- assemble
  have eq : ((Q : ℝ) ^ 2)⁻¹ * ((Q : ℝ) ^ (-((1 - p) / 24)) * (4 * (Q : ℝ) ^ 3 *
        (C * (4 : ℝ) ^ (-ψ * (N : ℝ))) + 4 * (Q : ℝ) ^ 2 * ((Nat.log 2 (H * 4 ^ (2 * N + 1)) : ℕ) : ℝ)) +
      (Q : ℝ) ^ ((1 : ℝ) / 8) * (4 * (Q : ℝ) ^ 3 * (Omega3.mw4 4 g4) ^ j)) =
      4 * C * (Q : ℝ) ^ (-((1 - p) / 24)) * ((Q : ℝ) * (4 : ℝ) ^ (-ψ * (N : ℝ))) +
        4 * (Q : ℝ) ^ (-((1 - p) / 24)) * ((Nat.log 2 (H * 4 ^ (2 * N + 1)) : ℕ) : ℝ) +
        4 * ((Q : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 8) * (Omega3.mw4 4 g4) ^ j) := by
    field_simp
  rw [eq]
  have t1 : 4 * C * (Q : ℝ) ^ (-((1 - p) / 24)) * ((Q : ℝ) * (4 : ℝ) ^ (-ψ * (N : ℝ))) ≤
      4 * C * (Q : ℝ) ^ (-((1 - p) / 24)) * 4 :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hC) hE0.le)
  have t2 : 4 * (Q : ℝ) ^ (-((1 - p) / 24)) * ((Nat.log 2 (H * 4 ^ (2 * N + 1)) : ℕ) : ℝ) ≤
      4 * (Q : ℝ) ^ (-((1 - p) / 24)) * (((H : ℝ) + 4) * ((N : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hLg (mul_nonneg (by norm_num) hE0.le)
  have t3 : 4 * ((Q : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / 8) * (Omega3.mw4 4 g4) ^ j) ≤
      4 * ((16 : ℝ) ^ ((6 : ℝ) / 5) * (Q : ℝ) ^ (-((1 - p) / 24))) := by
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have t5 : 16 * C * (Q : ℝ) ^ (-((1 - p) / 24)) ≤ 16 * C * (Q : ℝ) ^ (-((1 - p) / 24)) * ((N : ℝ) + 1) :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hC) hE0.le) hN1
  have t6 : 4 * (16 : ℝ) ^ ((6 : ℝ) / 5) * (Q : ℝ) ^ (-((1 - p) / 24)) ≤
      4 * (16 : ℝ) ^ ((6 : ℝ) / 5) * (Q : ℝ) ^ (-((1 - p) / 24)) * ((N : ℝ) + 1) :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hK0.le) hE0.le) hN1
  nlinarith [t1, t2, t3, t5, t6]
