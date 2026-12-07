import KappaP.Statements

namespace KappaP.N09
open Finset

lemma tau_exists (b μ : ℝ) (hb : 3 ≤ b) (h0 : 0 ≤ μ) (h : μ < 1 / b) :
    ∃ τ : ℝ, 0 < τ ∧ μ * b ^ (1 + τ) ≤ 1 := by
  have hb0 : (0 : ℝ) < b := by linarith
  have hL : 0 < Real.log b := Real.log_pos (by linarith)
  have hLne : Real.log b ≠ 0 := ne_of_gt hL
  have ht1 : μ * b < 1 := (lt_div_iff₀ hb0).mp h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = μ * b := ⟨_, rfl⟩
  rw [← ht] at ht1
  have ht0 : 0 ≤ t := by rw [ht]; exact mul_nonneg h0 hb0.le
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (1 - t) / (2 * Real.log b) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    rw [hτ]; exact div_pos (by linarith) (by positivity)
  have hy : Real.log b * τ = (1 - t) / 2 := by
    rw [hτ]; field_simp
  have hexp1 : Real.exp ((1 - t) / 2) * Real.exp (-((1 - t) / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp2 : -((1 - t) / 2) + 1 ≤ Real.exp (-((1 - t) / 2)) := Real.add_one_le_exp _
  have he0 : 0 ≤ Real.exp ((1 - t) / 2) := (Real.exp_pos _).le
  have hE : Real.exp ((1 - t) / 2) * ((1 + t) / 2) ≤ 1 := by
    calc Real.exp ((1 - t) / 2) * ((1 + t) / 2)
        ≤ Real.exp ((1 - t) / 2) * Real.exp (-((1 - t) / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) he0
      _ = 1 := hexp1
  have hp : (b : ℝ) ^ τ = Real.exp ((1 - t) / 2) := by
    rw [Real.rpow_def_of_pos hb0, hy]
  refine ⟨τ, hτ0, ?_⟩
  rw [Real.rpow_add hb0, Real.rpow_one, hp]
  have e : μ * (b * Real.exp ((1 - t) / 2)) = t * Real.exp ((1 - t) / 2) := by
    rw [ht]; ring
  rw [e]
  nlinarith [mul_nonneg he0 (sub_nonneg.2 ht1.le)]

lemma pow_rpow_swap (b : ℝ) (hb : 0 ≤ b) (k : ℕ) (s : ℝ) : (b ^ k) ^ s = (b ^ s) ^ k := by
  rw [← Real.rpow_natCast_mul hb, ← Real.rpow_natCast (b ^ s) k, ← Real.rpow_mul hb]
  congr 1; ring

lemma pow_rpow_split (b : ℝ) (hb : 0 < b) (k : ℕ) (τ : ℝ) :
    (b ^ k) ^ (1 + τ) = b ^ k * b ^ ((k : ℝ) * τ) := by
  rw [← Real.rpow_natCast b k, ← Real.rpow_mul hb.le, ← Real.rpow_add hb]
  congr 1; ring

lemma key_pow (b μ τ : ℝ) (k : ℕ) (hb0 : 0 < b) (h0 : 0 ≤ μ) (hμ : μ * b ^ (1 + τ) ≤ 1) :
    μ ^ k * (b ^ k) ^ (1 + τ) ≤ 1 := by
  rw [pow_rpow_swap b hb0.le k (1 + τ), ← mul_pow]
  exact pow_le_one₀ (mul_nonneg h0 (Real.rpow_nonneg hb0.le _)) hμ

lemma finish_le (A x σ CD : ℝ) (hx : 0 < x) (h : A * x ^ σ ≤ CD) : A ≤ CD * x ^ (-σ) := by
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx σ)]
  exact h

lemma caseA (b μ τ σ x D : ℝ) (k : ℕ) (hb : 1 ≤ b) (hμ0 : 0 ≤ μ) (hτ : 0 < τ)
    (hμτ : μ * b ^ (1 + τ) ≤ 1) (hστ : σ ≤ τ / 200) (hx1 : 1 ≤ x)
    (hD1 : x ^ (1 / 200 : ℝ) ≤ D) (hbk : b ^ k ≤ D) (hDk : D < b ^ (k + 1)) :
    (D ^ 2 + b * (b ^ k) ^ 2) * μ ^ k * x ^ σ ≤ (1 + b) * b ^ (1 + τ) * D := by
  have hb0 : (0 : ℝ) < b := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1' : (0 : ℝ) < x ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le hx1' hD1
  have hxτ : x ^ σ ≤ D ^ τ := by
    calc x ^ σ ≤ x ^ (τ / 200) := Real.rpow_le_rpow_of_exponent_le hx1 hστ
      _ = (x ^ (1 / 200 : ℝ)) ^ τ := by rw [← Real.rpow_mul hx0.le]; congr 1; ring
      _ ≤ D ^ τ := Real.rpow_le_rpow hx1'.le hD1 hτ.le
  have hbk0 : (0 : ℝ) ≤ b ^ k := pow_nonneg hb0.le k
  have hkey := key_pow b μ τ k hb0 hμ0 hμτ
  have h1 : D ^ (1 + τ) ≤ (b ^ (k + 1)) ^ (1 + τ) :=
    Real.rpow_le_rpow hD0.le hDk.le (by linarith)
  have h2 : (b ^ (k + 1)) ^ (1 + τ) = b ^ (1 + τ) * (b ^ k) ^ (1 + τ) := by
    rw [pow_succ, Real.mul_rpow hbk0 hb0.le, mul_comm]
  have h3 : D ^ (1 + τ) = D * D ^ τ := by rw [Real.rpow_add hD0, Real.rpow_one]
  have hDpow : μ ^ k * (D * D ^ τ) ≤ b ^ (1 + τ) := by
    calc μ ^ k * (D * D ^ τ) = μ ^ k * D ^ (1 + τ) := by rw [h3]
      _ ≤ μ ^ k * (b ^ (1 + τ) * (b ^ k) ^ (1 + τ)) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) (pow_nonneg hμ0 k)
      _ = b ^ (1 + τ) * (μ ^ k * (b ^ k) ^ (1 + τ)) := by ring
      _ ≤ b ^ (1 + τ) * 1 := mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hb0.le _)
      _ = b ^ (1 + τ) := mul_one _
  have hbk2 : (b ^ k) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hbk0 hbk 2
  have hX : D ^ 2 + b * (b ^ k) ^ 2 ≤ (1 + b) * D ^ 2 := by
    have := mul_le_mul_of_nonneg_left hbk2 hb0.le
    nlinarith
  calc (D ^ 2 + b * (b ^ k) ^ 2) * μ ^ k * x ^ σ
      ≤ (1 + b) * D ^ 2 * μ ^ k * D ^ τ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hX (pow_nonneg hμ0 k)) hxτ
          (Real.rpow_nonneg hx0.le _) (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg D)) (pow_nonneg hμ0 k))
    _ = (1 + b) * D * (μ ^ k * (D * D ^ τ)) := by ring
    _ ≤ (1 + b) * D * b ^ (1 + τ) := mul_le_mul_of_nonneg_left hDpow (mul_nonneg (by linarith) hD0.le)
    _ = (1 + b) * b ^ (1 + τ) * D := by ring

lemma caseB (b μ τ σ D : ℝ) (N n f : ℕ) (hb : 3 ≤ b) (hμ0 : 0 ≤ μ) (hτ : 0 < τ)
    (hμτ : μ * b ^ (1 + τ) ≤ 1) (hσ : 0 < σ) (hστ : σ ≤ τ / 200) (hσ10 : σ ≤ 1 / 10)
    (hN : N = n + f + 1) (h50 : 13 * N ≤ 50 * (f + 1) + 49) (hn200 : 2 * N + 1 ≤ 200 * n)
    (hD1 : 1 ≤ D) (hD2 : D ≤ (b ^ (2 * N + 1)) ^ (85 / 167 : ℝ)) (hbn : b ^ n ≤ D) :
    (D ^ 2 + b ^ (2 * N + 1)) * (μ ^ n / (b ^ f) ^ 2) * (b ^ (2 * N + 1)) ^ σ ≤ (b ^ 4 + b ^ 3) * D := by
  have hb0 : (0 : ℝ) < b := by linarith
  have hx0 : (0 : ℝ) < b ^ (2 * N + 1) := pow_pos hb0 _
  have hD0 : (0 : ℝ) < D := by linarith
  have hpos_f : (0 : ℝ) < (b ^ f) ^ 2 := pow_pos (pow_pos hb0 f) 2
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = μ ^ n / (b ^ f) ^ 2 := ⟨_, rfl⟩
  rw [← hE]
  have hE0 : 0 ≤ E := by rw [hE]; exact div_nonneg (pow_nonneg hμ0 n) hpos_f.le
  have hEV : E * (b ^ f) ^ 2 = μ ^ n := by rw [hE]; exact div_mul_cancel₀ _ hpos_f.ne'
  have hxid : b ^ (2 * N + 1) = b ^ 3 * (b ^ n) ^ 2 * (b ^ f) ^ 2 := by
    rw [show 2 * N + 1 = 3 + 2 * n + 2 * f by omega]; ring
  have hμn : μ ^ n * (b ^ n * b ^ ((n : ℝ) * τ)) ≤ 1 := by
    have := key_pow b μ τ n hb0 hμ0 hμτ
    rwa [pow_rpow_split b hb0 n τ] at this
  have hEx : E * b ^ (2 * N + 1) = b ^ 3 * (b ^ n) ^ 2 * μ ^ n := by
    rw [hxid]
    calc E * (b ^ 3 * (b ^ n) ^ 2 * (b ^ f) ^ 2) = b ^ 3 * (b ^ n) ^ 2 * (E * (b ^ f) ^ 2) := by ring
      _ = b ^ 3 * (b ^ n) ^ 2 * μ ^ n := by rw [hEV]
  -- the first term: x^σ ≤ b^(nτ)
  have hT1 : (b ^ (2 * N + 1)) ^ σ ≤ b ^ ((n : ℝ) * τ) := by
    rw [← Real.rpow_natCast b (2 * N + 1), ← Real.rpow_mul hb0.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hn200R : (2 * (N : ℝ) + 1) ≤ 200 * n := by exact_mod_cast hn200
    have h1 : (2 * (N : ℝ) + 1) * σ ≤ (2 * (N : ℝ) + 1) * (τ / 200) :=
      mul_le_mul_of_nonneg_left hστ (by positivity)
    have h2 : (2 * (N : ℝ) + 1) * τ ≤ 200 * n * τ := mul_le_mul_of_nonneg_right hn200R hτ.le
    push_cast
    nlinarith
  have hbn0 : (0 : ℝ) ≤ b ^ n := pow_nonneg hb0.le n
  have hterm1 : (b ^ (2 * N + 1) * E) * (b ^ (2 * N + 1)) ^ σ ≤ b ^ 3 * b ^ n := by
    have hxE0 : 0 ≤ b ^ (2 * N + 1) * E := mul_nonneg hx0.le hE0
    calc (b ^ (2 * N + 1) * E) * (b ^ (2 * N + 1)) ^ σ
        ≤ (b ^ (2 * N + 1) * E) * b ^ ((n : ℝ) * τ) := mul_le_mul_of_nonneg_left hT1 hxE0
      _ = (E * b ^ (2 * N + 1)) * b ^ ((n : ℝ) * τ) := by ring
      _ = b ^ 3 * (b ^ n) ^ 2 * μ ^ n * b ^ ((n : ℝ) * τ) := by rw [hEx]
      _ = b ^ 3 * b ^ n * (μ ^ n * (b ^ n * b ^ ((n : ℝ) * τ))) := by ring
      _ ≤ b ^ 3 * b ^ n * 1 := mul_le_mul_of_nonneg_left hμn (mul_nonneg (pow_nonneg hb0.le 3) hbn0)
      _ = b ^ 3 * b ^ n := mul_one _
  -- the second term: D² E x^σ ≤ b⁴ D
  have hDD : D ^ 2 ≤ D * (b ^ (2 * N + 1)) ^ (85 / 167 : ℝ) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hD2 hD0.le
  have hGexp : (b ^ (2 * N + 1)) ^ (85 / 167 + σ : ℝ) ≤
      b ^ 4 * ((b ^ f) ^ 2 * (b ^ n * b ^ ((n : ℝ) * τ))) := by
    have eR : b ^ 4 * ((b ^ f) ^ 2 * (b ^ n * b ^ ((n : ℝ) * τ)))
        = b ^ ((((4 + 2 * f + n) : ℕ) : ℝ) + (n : ℝ) * τ) := by
      rw [Real.rpow_add hb0, Real.rpow_natCast]; ring
    rw [eR, ← Real.rpow_natCast b (2 * N + 1), ← Real.rpow_mul hb0.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hNR : (N : ℝ) = n + f + 1 := by exact_mod_cast hN
    have h50R : 13 * (N : ℝ) ≤ 50 * ((f : ℝ) + 1) + 49 := by exact_mod_cast h50
    have hnτ : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ.le
    have hsig : (2 * (N : ℝ) + 1) * σ ≤ (2 * (N : ℝ) + 1) * (1 / 10) :=
      mul_le_mul_of_nonneg_left hσ10 (by positivity)
    push_cast
    nlinarith
  have hGE : (b ^ (2 * N + 1)) ^ (85 / 167 + σ : ℝ) * E ≤ b ^ 4 := by
    have hW : E * ((b ^ f) ^ 2 * (b ^ n * b ^ ((n : ℝ) * τ))) ≤ 1 := by
      calc E * ((b ^ f) ^ 2 * (b ^ n * b ^ ((n : ℝ) * τ)))
          = (E * (b ^ f) ^ 2) * (b ^ n * b ^ ((n : ℝ) * τ)) := by ring
        _ = μ ^ n * (b ^ n * b ^ ((n : ℝ) * τ)) := by rw [hEV]
        _ ≤ 1 := hμn
    calc (b ^ (2 * N + 1)) ^ (85 / 167 + σ : ℝ) * E
        ≤ (b ^ 4 * ((b ^ f) ^ 2 * (b ^ n * b ^ ((n : ℝ) * τ)))) * E :=
          mul_le_mul_of_nonneg_right hGexp hE0
      _ = b ^ 4 * (E * ((b ^ f) ^ 2 * (b ^ n * b ^ ((n : ℝ) * τ)))) := by ring
      _ ≤ b ^ 4 * 1 := mul_le_mul_of_nonneg_left hW (pow_nonneg hb0.le 4)
      _ = b ^ 4 := mul_one _
  have hterm2 : D ^ 2 * E * (b ^ (2 * N + 1)) ^ σ ≤ b ^ 4 * D := by
    calc D ^ 2 * E * (b ^ (2 * N + 1)) ^ σ
        ≤ (D * (b ^ (2 * N + 1)) ^ (85 / 167 : ℝ)) * E * (b ^ (2 * N + 1)) ^ σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD hE0)
            (Real.rpow_nonneg hx0.le _)
      _ = D * ((b ^ (2 * N + 1)) ^ (85 / 167 + σ : ℝ) * E) := by
          rw [Real.rpow_add hx0]; ring
      _ ≤ D * b ^ 4 := mul_le_mul_of_nonneg_left hGE hD0.le
      _ = b ^ 4 * D := mul_comm _ _
  have hsum : (D ^ 2 + b ^ (2 * N + 1)) * E * (b ^ (2 * N + 1)) ^ σ
      = D ^ 2 * E * (b ^ (2 * N + 1)) ^ σ + (b ^ (2 * N + 1) * E) * (b ^ (2 * N + 1)) ^ σ := by
    ring
  rw [hsum]
  have h3 : b ^ 3 * b ^ n ≤ b ^ 3 * D := mul_le_mul_of_nonneg_left hbn (pow_nonneg hb0.le 3)
  nlinarith [hterm1, hterm2, h3]

end KappaP.N09

open KappaP KappaP.N09 Finset in
open KappaOmega2 (xx mw4) in
theorem KappaP.itemN09 : KappaP.ItemN09 := by
  intro hW b g hb hg hμ
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hμ0 : 0 ≤ mw4 b g := by
    unfold mw4; exact Finset.sum_nonneg (fun s _ => sq_nonneg _)
  obtain ⟨τ, hτ, hμτ⟩ := tau_exists (b : ℝ) (mw4 b g) hb3 hμ0 hμ
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = min (τ / 200) (1 / 10) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (b ^ 4 + b ^ 3) + (1 + b) * b ^ (1 + τ) := ⟨_, rfl⟩
  have hσpos : 0 < σ := by rw [hσ]; exact lt_min (div_pos hτ (by norm_num)) (by norm_num)
  have hσ1 : σ ≤ τ / 200 := by rw [hσ]; exact min_le_left _ _
  have hσ2 : σ ≤ 1 / 10 := by rw [hσ]; exact min_le_right _ _
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact add_nonneg (add_nonneg (pow_nonneg hb0.le 4) (pow_nonneg hb0.le 3))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hb0.le _))
  refine ⟨σ, C, hσpos, hC0, 4, ?_⟩
  intro N hN D hD1 hD2
  obtain ⟨hWin1, hWin2⟩ := hW b N g hb hN hg
  have hxx : xx b N = (b : ℝ) ^ (2 * N + 1) := rfl
  rw [hxx] at hD1 hD2 ⊢
  have hx0 : (0 : ℝ) < (b : ℝ) ^ (2 * N + 1) := pow_pos hb0 _
  have hx1 : (1 : ℝ) ≤ (b : ℝ) ^ (2 * N + 1) := one_le_pow₀ hb1
  have hD1' : (1 : ℝ) ≤ D := le_trans (Real.one_le_rpow hx1 (by norm_num)) hD1
  have hDpos : (0 : ℝ) < D := by linarith
  have hD1N : 1 ≤ D := by exact_mod_cast hD1'
  have hDn : D ≠ 0 := by omega
  have hcast : ((b ^ (2 * N + 1) : ℕ) : ℝ) = (b : ℝ) ^ (2 * N + 1) := Nat.cast_pow b (2 * N + 1)
  rcases lt_or_ge (Nat.log b D) (nN N) with hk | hk
  · -- the inner windows: `j = log_b D < n`
    have hWk := hWin1 (Nat.log b D) hk
    refine ⟨b ^ (2 * Nat.log b D + 1), mw4 b g ^ Nat.log b D, hWk, ?_⟩
    rw [Nat.cast_pow]
    have hbk : (b : ℝ) ^ Nat.log b D ≤ D := by exact_mod_cast Nat.pow_log_le_self b hDn
    have hDk : (D : ℝ) < (b : ℝ) ^ (Nat.log b D + 1) := by
      have h' : D < b ^ (Nat.log b D + 1) := Nat.lt_pow_succ_log_self (by omega) D
      exact_mod_cast h'
    have hX : (b : ℝ) ^ (2 * Nat.log b D + 1) = b * ((b : ℝ) ^ Nat.log b D) ^ 2 := by ring
    rw [hX]
    apply finish_le _ _ _ _ hx0
    have key := caseA (b : ℝ) (mw4 b g) τ σ ((b : ℝ) ^ (2 * N + 1)) D (Nat.log b D) hb1 hμ0 hτ
      hμτ hσ1 hx1 hD1 hbk hDk
    have hCD : (1 + (b : ℝ)) * (b : ℝ) ^ (1 + τ) * (D : ℝ) ≤ C * (D : ℝ) := by
      rw [hC]
      apply mul_le_mul_of_nonneg_right _ hDpos.le
      linarith [pow_nonneg hb0.le 4, pow_nonneg hb0.le 3]
    linarith
  · -- the full window: `j = n`
    have hbnN : b ^ nN N ≤ D :=
      le_trans (Nat.pow_le_pow_right (by omega) hk) (Nat.pow_log_le_self b hDn)
    have hbn : (b : ℝ) ^ nN N ≤ D := by exact_mod_cast hbnN
    refine ⟨b ^ (2 * N + 1), mw4 b g ^ nN N / (VN b N : ℝ) ^ 2, hWin2, ?_⟩
    rw [hcast]
    have hf1 : 1 ≤ fN N := by unfold fN; omega
    obtain ⟨f, hf⟩ : ∃ f, fN N = f + 1 := ⟨fN N - 1, by omega⟩
    have hVN' : (VN b N : ℝ) = (b : ℝ) ^ f := by
      have : VN b N = b ^ f := by unfold VN; rw [hf]; simp
      rw [this, Nat.cast_pow]
    rw [hVN']
    have hfN : fN N ≤ N := by unfold fN; omega
    have hNn : N = nN N + f + 1 := by unfold nN; omega
    have h50 : 13 * N ≤ 50 * (f + 1) + 49 := by rw [← hf]; unfold fN; omega
    have hn200 : 2 * N + 1 ≤ 200 * nN N := by unfold nN fN; omega
    apply finish_le _ _ _ _ hx0
    have key := caseB (b : ℝ) (mw4 b g) τ σ D N (nN N) f hb3 hμ0 hτ hμτ hσpos hσ1 hσ2 hNn h50
      hn200 hD1' hD2 hbn
    have hCD : ((b : ℝ) ^ 4 + (b : ℝ) ^ 3) * (D : ℝ) ≤ C * (D : ℝ) := by
      rw [hC]
      apply mul_le_mul_of_nonneg_right _ hDpos.le
      have : 0 ≤ (1 + (b : ℝ)) * (b : ℝ) ^ (1 + τ) := mul_nonneg (by linarith) (Real.rpow_nonneg hb0.le _)
      linarith
    linarith
