import KappaP.Statements

namespace KappaP.N13
open Finset

/-- Polynomial factors in `N` are absorbed by an exponential with a positive rate. -/
lemma n13_poly_le_exp (L c C : ℝ) (hL : 0 < L) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C * (1 + (N : ℝ) * L) ^ 2 ≤ Real.exp (L * (c * N)) := by
  have hcL : 0 < (c * L) ^ 3 := pow_pos (mul_pos hc hL) 3
  have hX : 0 ≤ 6 * C * (1 + L) ^ 2 / (c * L) ^ 3 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)) hcL.le
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (6 * C * (1 + L) ^ 2 / (c * L) ^ 3 + 1)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNR : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hbig : 6 * C * (1 + L) ^ 2 < (c * L) ^ 3 * N := by
    have h1 : 6 * C * (1 + L) ^ 2 / (c * L) ^ 3 < N := by linarith
    rw [div_lt_iff₀ hcL] at h1
    linarith
  have hy0 : 0 ≤ L * (c * N) :=
    mul_nonneg hL.le (mul_nonneg hc.le (Nat.cast_nonneg N))
  have hexp : (L * (c * N)) ^ 3 / 6 ≤ Real.exp (L * (c * N)) := by
    have h := Real.pow_div_factorial_le_exp _ hy0 3
    have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at h
    exact h
  have hpoly : C * (1 + (N : ℝ) * L) ^ 2 ≤ (L * (c * N)) ^ 3 / 6 := by
    have h1 : 1 + (N : ℝ) * L ≤ N * (1 + L) := by nlinarith
    have h0 : 0 ≤ 1 + (N : ℝ) * L :=
      add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg N) hL.le)
    have h2 : (1 + (N : ℝ) * L) ^ 2 ≤ (N * (1 + L)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 : C * (1 + (N : ℝ) * L) ^ 2 ≤ C * (N * (1 + L)) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 hC
    have h5 : C * (N * (1 + L)) ^ 2 ≤ (c * L) ^ 3 * N * N ^ 2 / 6 := by
      nlinarith [mul_le_mul_of_nonneg_right hbig.le (sq_nonneg (N : ℝ))]
    have h4 : (L * (c * N)) ^ 3 / 6 = (c * L) ^ 3 * N * N ^ 2 / 6 := by ring
    linarith
  linarith

/-- Splitting the exponential of the total exponent: the final comparison. -/
lemma n13_combine (L N c0 e g Θ : ℝ) (_hL : 0 < L) (hΘ : Θ = e + g / 2)
    (hpoly : 10000 * Real.exp (L * (c0 + e)) * (1 + N * L) ^ 2 ≤ Real.exp (L * (g * N))) :
    (100 * (1 + N * L)) ^ 2 * Real.exp (L * (c0 - 2 * Θ * N)) ≤
      Real.exp ((2 * N + 1) * L * (-e)) := by
  subst hΘ
  have e1 : Real.exp ((2 * N + 1) * L * (-e)) =
      Real.exp (L * (g * N)) * Real.exp (L * (-2 * (e + g / 2) * N)) * Real.exp (-(L * e)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (L * (c0 - 2 * (e + g / 2) * N)) =
      Real.exp (L * (c0 + e)) * Real.exp (L * (-2 * (e + g / 2) * N)) * Real.exp (-(L * e)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  have hPQ : 0 ≤ Real.exp (L * (-2 * (e + g / 2) * N)) * Real.exp (-(L * e)) := by positivity
  have h := mul_le_mul_of_nonneg_right hpoly hPQ
  nlinarith [h]

/-- A cosine majorant stays one when its zero-mass bound is weakened. -/
lemma n13_cos_mono (x : ℝ) (F : ℝ → ℂ) (p V V' A : ℝ) (h : CosMaj x F p V A) (hV : V ≤ V') :
    CosMaj x F p V' A := by
  unfold CosMaj at h ⊢
  obtain ⟨ι, I, c, φ, hc, hcos, hV0, hA, hφ⟩ := h
  exact ⟨ι, I, c, φ, hc, hcos, hV0.trans hV, hA, hφ⟩

end KappaP.N13

open KappaP KappaP.N13 Finset in
theorem KappaP.itemN13 : KappaP.ItemN13 := by
  intro hMaj b H K g p ρ hb hg hGood hBlock
  unfold GoodPar at hGood
  unfold BlockP at hBlock
  unfold FamMaj
  obtain ⟨hH, hK, hp1, hp2, hlev⟩ := hGood
  obtain ⟨μ, hμ, hB, hnu⟩ := hBlock
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hL : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hρ : 0 < ρ := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨gg, hgg⟩ : ∃ r : ℝ, r = 37 / 100 * ρ + 26 / 100 * p - 85 / 167 := ⟨_, rfl⟩
  have hgpos : 0 < gg := by linarith
  obtain ⟨Npoly, hpoly⟩ := n13_poly_le_exp (Real.log b) gg
    (10000 * Real.exp (Real.log b * ((4 * p + ρ * (4 + K)) + (85 / 167 + gg / 2))))
    hL hgpos (by positivity)
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  refine ⟨p, 10000 * ((H : ℝ) + 1), gg / 2, hp0, hp2, by linarith, by linarith, Npoly + 20,
    fun N hN => ?_⟩
  have hN20 : 20 ≤ N := by omega
  have hNp : Npoly ≤ N := by omega
  -- natural number bookkeeping
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = fN N - 1 := ⟨_, rfl⟩
  have hf1 : 50 * fN N ≤ 13 * N := by unfold fN; omega
  have hf2 : 13 * N < 50 * fN N + 50 := by unfold fN; omega
  have hf5 : 5 ≤ fN N := by omega
  have hm13 : 13 * N ≤ 50 * m + 99 := by omega
  have hmN : m ≤ N := by omega
  have hm4 : 4 ≤ m := by omega
  have hn : 37 * N ≤ 50 * nN N := by unfold nN; omega
  have hn4 : 4 ≤ nN N := by omega
  have hVdef : VN b N = b ^ m := by rw [hm]; rfl
  have hV16 : 16 ≤ VN b N := by
    rw [hVdef]
    exact (by norm_num : 16 ≤ 3 ^ 4).trans
      ((Nat.pow_le_pow_left hb 4).trans (Nat.pow_le_pow_right (by omega) hm4))
  have hVR : ((VN b N : ℕ) : ℝ) = (b : ℝ) ^ m := by rw [hVdef, Nat.cast_pow]
  have hVpos : (0 : ℝ) < ((VN b N : ℕ) : ℝ) := by rw [hVR]; exact pow_pos hbpos m
  have hlogV : Real.log ((VN b N : ℕ) : ℝ) = (m : ℝ) * Real.log b := by
    rw [hVR, Real.log_pow]
  -- the block length
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = (nN N - 4) / K := ⟨_, rfl⟩
  have hKpos : 0 < K := by omega
  have hMK : M * K ≤ nN N - 4 := by rw [hMdef]; exact Nat.div_mul_le_self _ _
  have hMdm : M * K + (nN N - 4) % K = nN N - 4 := by
    rw [hMdef, mul_comm]; exact Nat.div_add_mod (nN N - 4) K
  have hmodlt : (nN N - 4) % K < K := Nat.mod_lt _ hKpos
  have hMn : M * K + 4 ≤ nN N := by omega
  have hMK2 : nN N < M * K + K + 4 := by omega
  -- real versions
  have hm13R : (13 : ℝ) * N ≤ 50 * (m : ℝ) + 99 := by exact_mod_cast hm13
  have hmR : 13 / 50 * (N : ℝ) - 2 ≤ (m : ℝ) := by linarith
  have hmNR : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hMKR : (nN N : ℝ) < (M : ℝ) * K + K + 4 := by exact_mod_cast hMK2
  have hnR : (37 : ℝ) * N ≤ 50 * (nN N : ℝ) := by exact_mod_cast hn
  have hKM : 37 / 50 * (N : ℝ) - 4 - K ≤ (K : ℝ) * M := by linarith
  -- the mass of the block
  have hν0 : 0 ≤ nuP b H K μ M := by
    unfold nuP
    exact Finset.sum_nonneg fun u _ => Finset.prod_nonneg fun i _ => hμ.nonneg (u i)
  have hν : nuP b H K μ M ≤ Real.exp (Real.log b * (-ρ * ((K : ℝ) * (M : ℝ)))) := by
    have h := hnu M
    rwa [Real.rpow_def_of_pos hbpos] at h
  -- the majorant of `N12`
  have hMaj' := hMaj b H K M N g p μ hb hg hH hp1 hp2 hμ hB (by omega) hMn hV16
  -- the numerical bound
  have hE : ((VN b N : ℕ) : ℝ) ^ (-p) = Real.exp ((m : ℝ) * Real.log b * (-p)) := by
    rw [Real.rpow_def_of_pos hVpos, hlogV]
  have hstep : (100 * (1 + Real.log ((VN b N : ℕ) : ℝ)) * ((VN b N : ℕ) : ℝ) ^ (-p)) ^ 2
      * nuP b H K μ M ≤
      (100 * (1 + (N : ℝ) * Real.log b)) ^ 2 *
        Real.exp (Real.log b * ((4 * p + ρ * (4 + K)) - 2 * ((26 * p + 37 * ρ) / 100) * N)) := by
    rw [hlogV, hE]
    have hmono : (100 * (1 + (m : ℝ) * Real.log b)) ^ 2 ≤
        (100 * (1 + (N : ℝ) * Real.log b)) ^ 2 := by
      have h0 : 0 ≤ 100 * (1 + (m : ℝ) * Real.log b) := by
        have := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hL.le
        linarith
      have h1 : 100 * (1 + (m : ℝ) * Real.log b) ≤ 100 * (1 + (N : ℝ) * Real.log b) := by
        have := mul_le_mul_of_nonneg_right hmNR hL.le
        linarith
      exact pow_le_pow_left₀ h0 h1 2
    have hexpE : 0 ≤ Real.exp ((m : ℝ) * Real.log b * (-p)) *
        Real.exp ((m : ℝ) * Real.log b * (-p)) := by positivity
    have hexpbound : Real.exp ((m : ℝ) * Real.log b * (-p) + (m : ℝ) * Real.log b * (-p) +
        Real.log b * (-ρ * ((K : ℝ) * (M : ℝ)))) ≤
        Real.exp (Real.log b * ((4 * p + ρ * (4 + K)) - 2 * ((26 * p + 37 * ρ) / 100) * N)) := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_nonneg (mul_nonneg hp0.le hL.le) (sub_nonneg.mpr hmR)
      have h2 := mul_nonneg (mul_nonneg hρ.le hL.le) (sub_nonneg.mpr hKM)
      nlinarith [h1, h2]
    calc (100 * (1 + (m : ℝ) * Real.log b) * Real.exp ((m : ℝ) * Real.log b * (-p))) ^ 2
            * nuP b H K μ M
        = (100 * (1 + (m : ℝ) * Real.log b)) ^ 2 *
            (Real.exp ((m : ℝ) * Real.log b * (-p)) * Real.exp ((m : ℝ) * Real.log b * (-p)))
            * nuP b H K μ M := by ring
      _ ≤ (100 * (1 + (N : ℝ) * Real.log b)) ^ 2 *
            (Real.exp ((m : ℝ) * Real.log b * (-p)) * Real.exp ((m : ℝ) * Real.log b * (-p)))
            * Real.exp (Real.log b * (-ρ * ((K : ℝ) * (M : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hmono hexpE) hν hν0 (by positivity)
      _ = (100 * (1 + (N : ℝ) * Real.log b)) ^ 2 * Real.exp ((m : ℝ) * Real.log b * (-p) +
            (m : ℝ) * Real.log b * (-p) + Real.log b * (-ρ * ((K : ℝ) * (M : ℝ)))) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexpbound (by positivity)
  -- conclusion for this `N`
  have hxpos : (0 : ℝ) < KappaOmega2.xx b N := by
    unfold KappaOmega2.xx; exact pow_pos hbpos _
  have hlogxx : Real.log (KappaOmega2.xx b N) = (2 * (N : ℝ) + 1) * Real.log b := by
    unfold KappaOmega2.xx; rw [Real.log_pow]; push_cast; ring
  refine n13_cos_mono _ _ _ _ _ _ hMaj' ?_
  rw [Real.rpow_def_of_pos hxpos, hlogxx]
  exact le_trans hstep (n13_combine (Real.log b) (N : ℝ) (4 * p + ρ * (4 + K)) (85 / 167 + gg / 2) gg
    ((26 * p + 37 * ρ) / 100) hL (by linarith) (hpoly N hNp))
