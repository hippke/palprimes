import B3Level.Statements
import Omega3.Items.L10
import Palprimes.TL1.Asymp

namespace B3Level.C02
open B3Level B3Block

end B3Level.C02

theorem B3Level.itemC02 : B3Level.ItemC02 := by
  intro hG01 h29 hC01 H p ψ C θ θ₀ κ hp0 hp1 hC hκ hθ₀ hθ₀θ hθ hii hiii hMaj
  have hm4 : Omega3.mw4 3 g3 ≤ (3 : ℝ) ^ (-(1 + 1 / 4) : ℝ) := by
    have h := hG01
    unfold ItemG01 at h
    exact h.2.2.2.2
  have hm0 : 0 ≤ Omega3.mw4 3 g3 := by unfold Omega3.mw4; positivity
  have hb0 : (0 : ℝ) < 3 := by norm_num
  have hb1 : (1 : ℝ) < 3 := by norm_num
  have hlb : 0 < Real.log 3 := Real.log_pos hb1
  have hxx : ∀ N : ℕ, Omega3.xx 3 N = (3 : ℝ) ^ (2 * N + 1) := fun N => by
    unfold Omega3.xx; norm_num
  have hbe : ∀ n : ℕ, (3 : ℝ) ^ n = Real.exp (n * Real.log 3) := fun n => by
    rw [Real.exp_natCast_mul, Real.exp_log hb0]
  unfold Omega3.TL1w
  intro ε hε
  obtain ⟨Ce, hCe⟩ := Palprimes.card_divisors_le_rpow (ε / 2) (by positivity)
  have hCe0 : 0 ≤ Ce := by
    have := hCe 1 le_rfl; simp at this; linarith
  set K0 : ℝ := Ce * ((H : ℝ) + 1) ^ (ε / 2) with hK0
  have hK00 : 0 ≤ K0 := mul_nonneg hCe0 (Real.rpow_nonneg (by positivity) _)
  set C1 : ℝ := 2 * C * Real.exp (ψ * Real.log 3 / 2) with hC1
  set C2 : ℝ := 2 * K0 with hC2
  set C3 : ℝ := 60 * Real.exp ((1 + 1 / 4) * Real.log 3) with hC3
  have hr : (1 : ℝ) < Real.exp (Real.log 3 * (ε / 2)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (mul_pos hlb (half_pos hε))
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (C1 + C2 + C3) hr
  refine ⟨max n₁ ⌈1 / θ₀⌉₊, ?_⟩
  intro N hN D hdy hDlo hDhi β
  simp only [hxx] at hDlo hDhi ⊢
  have hNn₁ : n₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNθ : 1 / θ₀ ≤ (N : ℝ) := by
    have h1 : 1 / θ₀ ≤ (⌈1 / θ₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / θ₀⌉₊ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
    linarith
  set ℓ : ℝ := (2 * (N : ℝ) + 1) * Real.log 3 with hℓ
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]; exact mul_nonneg (by positivity) hlb.le
  have hx : (3 : ℝ) ^ (2 * N + 1) = Real.exp ℓ := by
    rw [hℓ, show (2 * (N : ℝ) + 1) = ((2 * N + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log hb0]
  have hxr : ∀ a : ℝ, ((3 : ℝ) ^ (2 * N + 1)) ^ a = Real.exp (ℓ * a) := by
    intro a; rw [hx, ← Real.exp_mul]
  have hD1 : 1 ≤ D := by obtain ⟨k, rfl⟩ := hdy; exact Nat.one_le_two_pow
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  set δ := Real.log D with hδdef
  have hDe : (D : ℝ) = Real.exp δ := (Real.exp_log hDpos).symm
  have hδhi : δ ≤ ℓ * θ := by
    have h := hDhi; rw [hxr, hDe] at h; exact Real.exp_le_exp.1 h
  have hδlo : ℓ * θ₀ < δ := by
    have h := hDlo; rw [hxr, hDe] at h; exact Real.exp_lt_exp.1 h
  -- 3 ≤ D
  have hbD : 3 ≤ D := by
    have h1 : Real.log 3 ≤ ℓ * θ₀ := by
      have : 1 ≤ (N : ℝ) * θ₀ := by rwa [div_le_iff₀ hθ₀] at hNθ
      have h2 : 1 ≤ (2 * (N : ℝ) + 1) * θ₀ := by linarith
      rw [hℓ, show (2 * (N : ℝ) + 1) * Real.log 3 * θ₀ = Real.log 3 * ((2 * (N : ℝ) + 1) * θ₀) by ring]
      exact le_mul_of_one_le_right hlb.le h2
    have : (3 : ℝ) < D := by
      rw [hDe, ← Real.exp_log hb0]; exact Real.exp_lt_exp.2 (by linarith)
    exact_mod_cast this.le
  set j := Nat.log 3 D with hjdef
  have hj1 : 1 ≤ j := Nat.log_pos (by norm_num) hbD
  have hbj : 3 ^ j ≤ D := Nat.pow_log_le_self 3 (by omega)
  have hbj1 : D < 3 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hjN : j ≤ N := by
    have h1 : (D : ℝ) < (3 : ℝ) ^ (N + 1) := by
      rw [hbe, hDe]
      apply Real.exp_lt_exp.2
      have : ℓ * θ < ((N + 1 : ℕ) : ℝ) * Real.log 3 := by
        have h3 : (2 * (N : ℝ) + 1) * θ < (2 * (N : ℝ) + 1) * (1 / 2) :=
          mul_lt_mul_of_pos_left hθ (by positivity)
        have h4 : (2 * (N : ℝ) + 1) * θ < (N : ℝ) + 1 := by linarith
        rw [hℓ, show (2 * (N : ℝ) + 1) * Real.log 3 * θ = ((2 * (N : ℝ) + 1) * θ) * Real.log 3 by ring]
        push_cast
        exact mul_lt_mul_of_pos_right h4 hlb
      linarith
    have h1' : D < 3 ^ (N + 1) := by exact_mod_cast h1
    have h2 : 3 ^ j < 3 ^ (N + 1) := lt_of_le_of_lt hbj h1'
    by_contra hcon
    have : 3 ^ (N + 1) ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hδj : δ < ((j : ℝ) + 1) * Real.log 3 := by
    have h1 : (D : ℝ) < (3 : ℝ) ^ (j + 1) := by exact_mod_cast hbj1
    rw [hbe, hDe] at h1
    have := Real.exp_lt_exp.1 h1
    push_cast at this; linarith
  have hbjD : (3 : ℝ) ^ j ≤ D := by exact_mod_cast hbj
  -- the block parameters
  obtain ⟨τs, hτsdef⟩ : ∃ τs : ℝ, τs = Real.exp (-(1 / 4 * δ) / 3 + κ * ℓ / 3) := ⟨_, rfl⟩
  have hτs : 0 < τs := by rw [hτsdef]; exact Real.exp_pos _
  obtain ⟨Td, hTddef⟩ : ∃ Td : ℝ, Td = Ce * (((H : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1)) ^ (ε / 2) :=
    ⟨_, rfl⟩
  have hTde : Td = K0 * Real.exp (ℓ * (ε / 2)) := by
    rw [hTddef, Real.mul_rpow (by positivity) (by positivity), hxr, hK0]; ring
  have hTd0 : 0 ≤ Td := by rw [hTde]; exact mul_nonneg hK00 (Real.exp_pos _).le
  have hTd : ∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 3 ^ (2 * N + 1) →
      (((Finset.Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td := by
    intro w hw hwle
    have hQ : ∀ q ∈ Finset.Ico D (2 * D), 0 < q := fun q hq => by
      rw [Finset.mem_Ico] at hq; omega
    have h1 := Palprimes.card_filter_dvd_le_divisors (Finset.Ico D (2 * D)) hQ w hw
    have h2 := hCe w.natAbs (Int.natAbs_pos.2 hw)
    have h3 : (w.natAbs : ℝ) ≤ ((H : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1) := by
      have h3' : (w.natAbs : ℤ) ≤ (H : ℤ) * 3 ^ (2 * N + 1) := by
        rw [Int.natCast_natAbs]; exact hwle
      have h3'' : (w.natAbs : ℝ) ≤ (H : ℝ) * (3 : ℝ) ^ (2 * N + 1) := by exact_mod_cast h3'
      have hpow : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * N + 1) := by positivity
      have key : ((H : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1) = (H : ℝ) * (3 : ℝ) ^ (2 * N + 1) + (3 : ℝ) ^ (2 * N + 1) := by ring
      rw [key]
      linarith
    calc (((Finset.Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ)
        ≤ ((w.natAbs.divisors).card : ℝ) := by exact_mod_cast h1
      _ ≤ Ce * (w.natAbs : ℝ) ^ (ε / 2) := h2
      _ ≤ Td := by
        rw [hTddef]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) h3 (by positivity)) hCe0
  -- the block bound from C01
  obtain ⟨P, hP⟩ := hMaj N
  have hV0 : 0 ≤ C * (3 : ℝ) ^ (-ψ * (N : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hb0.le _)
  have hblock := hC01 hG01 h29 N H p (C * (3 : ℝ) ^ (-ψ * (N : ℝ))) P hp0 hp1 hP D j β τs Td
    hD1 hj1 hjN hτs hV0 hTd0 hTd
  -- exponent identities
  have hD2 : (D : ℝ) ^ 2 = Real.exp (2 * δ) := by
    rw [hDe, ← Real.exp_natCast_mul]; norm_num
  have hτp : τs ^ (1 - p) = Real.exp ((-(1 / 4 * δ) / 3 + κ * ℓ / 3) * (1 - p)) := by
    rw [hτsdef, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hτi : τs⁻¹ ^ 3 = Real.exp (3 * -(-(1 / 4 * δ) / 3 + κ * ℓ / 3)) := by
    rw [hτsdef, ← Real.exp_neg, ← Real.exp_natCast_mul]; norm_num
  have hV : (3 : ℝ) ^ (-ψ * (N : ℝ)) = Real.exp (N * (Real.log 3 * (-ψ))) := by
    rw [Real.rpow_def_of_pos hb0]; congr 1; ring
  have hmw : Omega3.mw4 3 g3 ^ j ≤ Real.exp (j * (Real.log 3 * (-(1 + 1 / 4)))) := by
    rw [Real.exp_natCast_mul, ← Real.rpow_def_of_pos hb0]
    exact pow_le_pow_left₀ hm0 hm4 j
  -- the three exponent inequalities (L10 with θw = 1/4, lA = 0)
  have e1 : (-(1 / 4 * δ) / 3 + κ * ℓ / 3) * (1 - p) + 2 * δ + N * (Real.log 3 * (-ψ))
      ≤ ψ * Real.log 3 / 2 + (δ - κ * ℓ) :=
    Omega3.L10_exp1 p (1 / 4) δ κ ℓ ψ θ (Real.log 3) N hℓ hp0 hp1 (by norm_num) (by norm_num) hδhi hℓ0 hii
  have e2 : (-(1 / 4 * δ) / 3 + κ * ℓ / 3) * (1 - p) + δ + ℓ * (ε / 2) ≤ δ - κ * ℓ + ℓ * (ε / 2) := by
    have := Omega3.L10_exp2 p (1 / 4) δ κ ℓ 0 θ₀ (Real.log 3) ε N hℓ hp1 (by norm_num) hδlo hℓ0
      (by linarith [hiii])
    linarith
  have e3 : 3 * -(-(1 / 4 * δ) / 3 + κ * ℓ / 3) + 2 * δ + j * (Real.log 3 * (-(1 + 1 / 4)))
      ≤ (1 + 1 / 4) * Real.log 3 + (δ - κ * ℓ) :=
    Omega3.L10_exp3 (1 / 4) δ κ ℓ (Real.log 3) j (by norm_num) hδj
  -- the three terms of the C01 bound
  have hT1 : τs ^ (1 - p) * (2 * (D : ℝ) ^ 2 * (C * (3 : ℝ) ^ (-ψ * (N : ℝ))))
      ≤ C1 * Real.exp (δ - κ * ℓ) := by
    have eq : τs ^ (1 - p) * (2 * (D : ℝ) ^ 2 * (C * (3 : ℝ) ^ (-ψ * (N : ℝ))))
        = (2 * C) * Real.exp ((-(1 / 4 * δ) / 3 + κ * ℓ / 3) * (1 - p) + 2 * δ + N * (Real.log 3 * (-ψ))) := by
      rw [hτp, hD2, hV, Real.exp_add, Real.exp_add]; ring
    rw [eq, hC1]
    have h := Real.exp_le_exp.2 e1
    rw [Real.exp_add (ψ * Real.log 3 / 2)] at h
    calc _ ≤ 2 * C * (Real.exp (ψ * Real.log 3 / 2) * Real.exp (δ - κ * ℓ)) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = _ := by ring
  have hT2 : τs ^ (1 - p) * (2 * (D : ℝ) * Td) ≤ C2 * Real.exp (δ - κ * ℓ + ℓ * (ε / 2)) := by
    have eq : τs ^ (1 - p) * (2 * (D : ℝ) * Td)
        = (2 * K0) * Real.exp ((-(1 / 4 * δ) / 3 + κ * ℓ / 3) * (1 - p) + δ + ℓ * (ε / 2)) := by
      rw [hτp, hDe, hTde, Real.exp_add, Real.exp_add]; ring
    rw [eq, hC2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e2) (by linarith)
  have h9 : (3 : ℝ) ^ (2 * j) ≤ (D : ℝ) ^ 2 := by
    rw [pow_mul']; exact pow_le_pow_left₀ (by positivity) hbjD 2
  have hA : 6 * (4 * (D : ℝ) ^ 2 + 6 * (3 : ℝ) ^ (2 * j)) ≤ 60 * (D : ℝ) ^ 2 := by linarith
  have hT3 : τs⁻¹ ^ 3 * (6 * (4 * (D : ℝ) ^ 2 + 6 * (3 : ℝ) ^ (2 * j)) * Omega3.mw4 3 g3 ^ j)
      ≤ C3 * Real.exp (δ - κ * ℓ) := by
    have hB : τs⁻¹ ^ 3 * (6 * (4 * (D : ℝ) ^ 2 + 6 * (3 : ℝ) ^ (2 * j)) * Omega3.mw4 3 g3 ^ j)
        ≤ τs⁻¹ ^ 3 * (60 * (D : ℝ) ^ 2 * Real.exp (j * (Real.log 3 * (-(1 + 1 / 4))))) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.2 hτs.le) 3)
      calc 6 * (4 * (D : ℝ) ^ 2 + 6 * (3 : ℝ) ^ (2 * j)) * Omega3.mw4 3 g3 ^ j
          ≤ 60 * (D : ℝ) ^ 2 * Omega3.mw4 3 g3 ^ j :=
            mul_le_mul_of_nonneg_right hA (pow_nonneg hm0 _)
        _ ≤ 60 * (D : ℝ) ^ 2 * Real.exp (j * (Real.log 3 * (-(1 + 1 / 4)))) :=
            mul_le_mul_of_nonneg_left hmw (by positivity)
    have eq : τs⁻¹ ^ 3 * (60 * (D : ℝ) ^ 2 * Real.exp (j * (Real.log 3 * (-(1 + 1 / 4)))))
        = 60 * Real.exp (3 * -(-(1 / 4 * δ) / 3 + κ * ℓ / 3) + 2 * δ + j * (Real.log 3 * (-(1 + 1 / 4)))) := by
      rw [hτi, hD2, Real.exp_add, Real.exp_add]; ring
    have h := Real.exp_le_exp.2 e3
    rw [Real.exp_add ((1 + 1 / 4) * Real.log 3)] at h
    calc _ ≤ _ := hB
      _ = 60 * Real.exp (3 * -(-(1 / 4 * δ) / 3 + κ * ℓ / 3) + 2 * δ + j * (Real.log 3 * (-(1 + 1 / 4)))) := eq
      _ ≤ 60 * (Real.exp ((1 + 1 / 4) * Real.log 3) * Real.exp (δ - κ * ℓ)) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by rw [hC3]; ring
  -- assembling
  have hC1nn : 0 ≤ C1 := by
    rw [hC1]; exact mul_nonneg (mul_nonneg (by norm_num) hC) (Real.exp_pos _).le
  have hC2nn : 0 ≤ C2 := by rw [hC2]; linarith
  have hC3nn : 0 ≤ C3 := by rw [hC3]; positivity
  have hmono : Real.exp (δ - κ * ℓ) ≤ Real.exp (δ - κ * ℓ + ℓ * (ε / 2)) :=
    Real.exp_le_exp.2 (by have := mul_nonneg hℓ0 (by linarith : (0 : ℝ) ≤ ε / 2); linarith)
  have hCs : C1 + C2 + C3 ≤ Real.exp (ℓ * (ε / 2)) := by
    have h1 : Real.exp (Real.log 3 * (ε / 2)) ^ n₁ ≤ Real.exp (Real.log 3 * (ε / 2)) ^ (2 * N + 1) :=
      pow_le_pow_right₀ hr.le (by omega)
    have h2 : Real.exp (Real.log 3 * (ε / 2)) ^ (2 * N + 1) = Real.exp (ℓ * (ε / 2)) := by
      rw [← Real.exp_natCast_mul, hℓ]; push_cast; ring_nf
    linarith
  have hsum : τs ^ (1 - p) * (2 * (D : ℝ) ^ 2 * (C * (3 : ℝ) ^ (-ψ * (N : ℝ))) + 2 * (D : ℝ) * Td)
      + τs⁻¹ ^ 3 * (6 * (4 * (D : ℝ) ^ 2 + 6 * (3 : ℝ) ^ (2 * j)) * Omega3.mw4 3 g3 ^ j)
      ≤ (C1 + C2 + C3) * Real.exp (δ - κ * ℓ + ℓ * (ε / 2)) := by
    have hd : τs ^ (1 - p) * (2 * (D : ℝ) ^ 2 * (C * (3 : ℝ) ^ (-ψ * (N : ℝ))) + 2 * (D : ℝ) * Td)
        + τs⁻¹ ^ 3 * (6 * (4 * (D : ℝ) ^ 2 + 6 * (3 : ℝ) ^ (2 * j)) * Omega3.mw4 3 g3 ^ j)
        = τs ^ (1 - p) * (2 * (D : ℝ) ^ 2 * (C * (3 : ℝ) ^ (-ψ * (N : ℝ))))
          + τs ^ (1 - p) * (2 * (D : ℝ) * Td)
          + τs⁻¹ ^ 3 * (6 * (4 * (D : ℝ) ^ 2 + 6 * (3 : ℝ) ^ (2 * j)) * Omega3.mw4 3 g3 ^ j) := by ring
    rw [hd, add_mul, add_mul]
    have hr3 := mul_le_mul_of_nonneg_left hmono hC1nn
    have hr4 := mul_le_mul_of_nonneg_left hmono hC3nn
    linarith [hT1, hT2, hT3, hr3, hr4]
  calc Omega3.blockL1 3 g3 N D β
      ≤ _ := hblock
    _ ≤ (C1 + C2 + C3) * Real.exp (δ - κ * ℓ + ℓ * (ε / 2)) := hsum
    _ ≤ Real.exp (ℓ * (ε / 2)) * Real.exp (δ - κ * ℓ + ℓ * (ε / 2)) :=
        mul_le_mul_of_nonneg_right hCs (Real.exp_pos _).le
    _ = (D : ℝ) * (3 ^ (2 * N + 1)) ^ (-κ + ε) := by
        rw [hDe, hxr, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
