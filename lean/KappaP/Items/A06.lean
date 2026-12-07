import KappaP.Statements
import KappaOmega2.SkelLevelK

namespace KappaP.A06

open KappaOmega2 (xx)

/-- For a fixed positive exponent, `xx b N ^ η` eventually exceeds any constant. -/
lemma exists_ge_rpow (b : ℕ) (hb : 2 ≤ b) (C η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C ≤ xx b N ^ η := by
  have hm : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
  obtain ⟨N₀, h⟩ := KappaOmega2.xx_large b hb ((max C 1) ^ (1 / η))
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hm.le _) (h N hN) hη.le
  rw [← Real.rpow_mul hm.le, one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one] at h1
  exact le_trans (le_max_left C 1) h1

end KappaP.A06

open KappaP KappaP.A06 Finset in
open KappaOmega2 (xx Gg) in
theorem KappaP.itemA06 : KappaP.ItemA06 := by
  intro hA01 hA03 hA04 hA16 b a hb hMaj hWin
  obtain ⟨p, A, δ, hp0, hp1, hA1, hδ, N₁, hN₁⟩ := hMaj
  obtain ⟨σ, C, hσ, hC, N₂, hN₂⟩ := hWin
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = σ / 6 * (1 - p) / 2 := ⟨_, rfl⟩
  have h1p : 0 < 1 - p := by linarith
  have hκ : 0 < κ := by
    rw [hκdef]; exact div_pos (mul_pos (div_pos hσ (by norm_num)) h1p) (by norm_num)
  obtain ⟨C₁, hC₁, hcard⟩ := hA16 κ hκ
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min δ (min κ (σ / 2)) := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; exact lt_min hδ (lt_min hκ (by linarith))
  have hmδ : m ≤ δ := by rw [hmdef]; exact min_le_left _ _
  have hmκ : m ≤ κ := by rw [hmdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hmσ : m ≤ σ / 2 := by rw [hmdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 + 2 * C₁ * (A ^ κ * A) + 16 * C := ⟨_, rfl⟩
  obtain ⟨N₃, hN₃⟩ := exists_ge_rpow b hb K (m / 2) (by linarith)
  refine ⟨m / 2, by linarith, max N₁ (max N₂ N₃), fun N hN D hD1 hD2 β => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨X, E, hWinF, hE⟩ := hN₂ N hN2 D hD1 hD2
  have hCos := hN₁ N hN1
  have hK3 := hN₃ N hN3
  have hx1 : 1 < xx b N := KappaOmega2.one_lt_xx b N hb
  set x := xx b N with hxdef
  have hx0 : 0 < x := by linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hD1' : 1 ≤ D := by
    have h := le_trans (Real.one_le_rpow hx1.le (by norm_num : (0 : ℝ) ≤ 1 / 200)) hD1
    exact_mod_cast h
  have hV0 : 0 ≤ x ^ (-(85 / 167 + δ)) := Real.rpow_nonneg hx0.le _
  have hAk : 0 ≤ A ^ κ * A := mul_nonneg (Real.rpow_nonneg hA0 _) hA0
  have hTd : 0 ≤ C₁ * (A * x) ^ κ :=
    mul_nonneg hC₁ (Real.rpow_nonneg (mul_nonneg hA0 hx0.le) _)
  have hdiv : ∀ w : ℤ, w ≠ 0 → |(w : ℝ)| ≤ A * x →
      (((Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ C₁ * (A * x) ^ κ :=
    fun w hw hle => hcard (A * x) (Ico D (2 * D)) w hw hle
  have hblock := hA04 hA01 hA03 b X D (Gg (b ^ (2 * N + 1)) (a N)) x p (x ^ (-(85 / 167 + δ))) A E β
    (x ^ (-(σ / 6))) (C₁ * (A * x) ^ κ) hb hD1' hp0 hp1 (Real.rpow_pos_of_pos hx0 _) hV0 hA0 hTd
    hCos hWinF hdiv
  -- exponent identities
  have hu : (x ^ (-(σ / 6))) ^ (1 - p) = x ^ (-(σ / 6) * (1 - p)) := by
    rw [← Real.rpow_mul hx0.le]
  have hg : (x ^ (-(σ / 6)))⁻¹ ^ 3 = x ^ (σ / 2) := by
    rw [Real.rpow_neg hx0.le, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1; push_cast; ring
  have hgσ : x ^ (σ / 2) * x ^ (-σ) = x ^ (-(σ / 2)) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hux : x ^ (-(σ / 6) * (1 - p)) * x ^ κ = x ^ (-κ) := by
    rw [← Real.rpow_add hx0, hκdef]; congr 1; ring
  have hxθ : x ^ (85 / 167 : ℝ) * x ^ (-(85 / 167 + δ)) = x ^ (-δ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have e : x ^ (-(m / 2)) = x ^ (m / 2) * x ^ (-m) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [hu, hg] at hblock
  -- the first term: `D^2 V ≤ D x^(-δ)`
  have hV' : (D : ℝ) ^ 2 * x ^ (-(85 / 167 + δ)) ≤ D * x ^ (-δ) := by
    have h1 : (D : ℝ) * x ^ (-(85 / 167 + δ)) ≤ x ^ (85 / 167 : ℝ) * x ^ (-(85 / 167 + δ)) :=
      mul_le_mul_of_nonneg_right hD2 hV0
    calc (D : ℝ) ^ 2 * x ^ (-(85 / 167 + δ)) = D * ((D : ℝ) * x ^ (-(85 / 167 + δ))) := by ring
      _ ≤ D * (x ^ (85 / 167 : ℝ) * x ^ (-(85 / 167 + δ))) := mul_le_mul_of_nonneg_left h1 hD0
      _ = D * x ^ (-δ) := by rw [hxθ]
  have hu1 : x ^ (-(σ / 6) * (1 - p)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by nlinarith [mul_pos hσ h1p])
  have B1 : x ^ (-(σ / 6) * (1 - p)) * (2 * (D : ℝ) ^ 2 * x ^ (-(85 / 167 + δ))) ≤ 2 * D * x ^ (-δ) := by
    have h0 : 0 ≤ 2 * (D : ℝ) ^ 2 * x ^ (-(85 / 167 + δ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hV0
    calc x ^ (-(σ / 6) * (1 - p)) * (2 * (D : ℝ) ^ 2 * x ^ (-(85 / 167 + δ)))
        ≤ 2 * (D : ℝ) ^ 2 * x ^ (-(85 / 167 + δ)) := mul_le_of_le_one_left h0 hu1
      _ = 2 * ((D : ℝ) ^ 2 * x ^ (-(85 / 167 + δ))) := by ring
      _ ≤ 2 * (D * x ^ (-δ)) := mul_le_mul_of_nonneg_left hV' (by norm_num)
      _ = 2 * D * x ^ (-δ) := by ring
  have B2 : x ^ (-(σ / 6) * (1 - p)) * (2 * (D : ℝ) * (C₁ * (A * x) ^ κ) * A)
      = 2 * D * C₁ * (A ^ κ * A) * x ^ (-κ) := by
    rw [Real.mul_rpow hA0 hx0.le, ← hux]; ring
  have B3 : x ^ (σ / 2) * (16 * ((D : ℝ) ^ 2 + X) * E) ≤ 16 * C * D * x ^ (-(σ / 2)) := by
    have h := mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 16)
    calc x ^ (σ / 2) * (16 * ((D : ℝ) ^ 2 + X) * E)
        = x ^ (σ / 2) * (16 * (((D : ℝ) ^ 2 + X) * E)) := by ring
      _ ≤ x ^ (σ / 2) * (16 * (C * D * x ^ (-σ))) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx0.le _)
      _ = 16 * C * D * (x ^ (σ / 2) * x ^ (-σ)) := by ring
      _ = 16 * C * D * x ^ (-(σ / 2)) := by rw [hgσ]
  have hfinal_block : blockF b (Gg (b ^ (2 * N + 1)) (a N)) D β ≤
      2 * D * x ^ (-δ) + 2 * D * C₁ * (A ^ κ * A) * x ^ (-κ) + 16 * C * D * x ^ (-(σ / 2)) := by
    calc _ ≤ _ := hblock
      _ = x ^ (-(σ / 6) * (1 - p)) * (2 * (D : ℝ) ^ 2 * x ^ (-(85 / 167 + δ)))
            + x ^ (-(σ / 6) * (1 - p)) * (2 * (D : ℝ) * (C₁ * (A * x) ^ κ) * A)
            + x ^ (σ / 2) * (16 * ((D : ℝ) ^ 2 + X) * E) := by ring
      _ ≤ _ := add_le_add (add_le_add B1 (le_of_eq B2)) B3
  -- the constant term
  have hcoef : 0 ≤ 2 * (D : ℝ) * C₁ * (A ^ κ * A) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD0) hC₁) hAk
  have hcoef3 : 0 ≤ 16 * C * D := mul_nonneg (mul_nonneg (by norm_num) hC) hD0
  have c1 : 2 * D * x ^ (-δ) ≤ 2 * D * x ^ (-m) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (by positivity)
  have c2 : 2 * D * C₁ * (A ^ κ * A) * x ^ (-κ) ≤ 2 * D * C₁ * (A ^ κ * A) * x ^ (-m) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) hcoef
  have c3 : 16 * C * D * x ^ (-(σ / 2)) ≤ 16 * C * D * x ^ (-m) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) hcoef3
  have hfin : 2 * D * x ^ (-m) + 2 * D * C₁ * (A ^ κ * A) * x ^ (-m) + 16 * C * D * x ^ (-m)
      = D * (K * x ^ (-m)) := by
    rw [hKdef]; ring
  have hKx : K * x ^ (-m) ≤ x ^ (-(m / 2)) := by
    rw [e]; exact mul_le_mul_of_nonneg_right hK3 (Real.rpow_nonneg hx0.le _)
  calc _ ≤ _ := hfinal_block
    _ ≤ 2 * D * x ^ (-m) + 2 * D * C₁ * (A ^ κ * A) * x ^ (-m) + 16 * C * D * x ^ (-m) :=
        add_le_add (add_le_add c1 c2) c3
    _ = D * (K * x ^ (-m)) := hfin
    _ ≤ D * x ^ (-(m / 2)) := mul_le_mul_of_nonneg_left hKx hD0
