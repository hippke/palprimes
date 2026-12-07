import KappaP.Statements
import KappaOmega2.SkelLevelK

namespace KappaP.A07
open Finset

/-- `(x ^ (1/200)) ^ 200 = x` for `x ≥ 0`. -/
lemma root200_pow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 200 : ℝ)) ^ (200 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Term one: the mass `V = x^(-(85/167+δ))` at frequency zero, with `Q ≤ x^(85/167)`. -/
lemma term1 (x Q T δ : ℝ) (hx : 0 < x) (hQ0 : 0 < Q) (hQx : Q ≤ x ^ (85 / 167 : ℝ))
    (hT1 : T ≤ 1) :
    (Q ^ 2)⁻¹ * (T * (4 * Q ^ 3 * x ^ (-(85 / 167 + δ)))) ≤ 4 * x ^ (-δ) := by
  have hQV : Q * x ^ (-(85 / 167 + δ)) ≤ x ^ (-δ) := by
    calc Q * x ^ (-(85 / 167 + δ)) ≤ x ^ (85 / 167 : ℝ) * x ^ (-(85 / 167 + δ)) :=
          mul_le_mul_of_nonneg_right hQx (Real.rpow_nonneg hx.le _)
      _ = x ^ (-δ) := by rw [← Real.rpow_add hx]; congr 1; ring
  have hQV0 : 0 ≤ Q * x ^ (-(85 / 167 + δ)) :=
    mul_nonneg hQ0.le (Real.rpow_nonneg hx.le _)
  have hinv : (Q ^ 2)⁻¹ * Q ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hQ0.ne')
  calc (Q ^ 2)⁻¹ * (T * (4 * Q ^ 3 * x ^ (-(85 / 167 + δ))))
      = (Q ^ 2)⁻¹ * Q ^ 2 * (4 * T * (Q * x ^ (-(85 / 167 + δ)))) := by ring
    _ = 4 * T * (Q * x ^ (-(85 / 167 + δ))) := by rw [hinv, one_mul]
    _ ≤ 4 * 1 * x ^ (-δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT1 (by norm_num)) hQV hQV0 (by norm_num)
    _ = 4 * x ^ (-δ) := by ring

/-- Term two: the off-diagonal part, `t^(1-p) = x^(-2κ)` and `(A x)^κ`. -/
lemma term2 (x Q t p A C₁ ε κ : ℝ) (hx : 0 < x) (hA : 0 ≤ A) (hQ0 : 0 < Q)
    (ht : t = x ^ (-ε)) (hκ : κ = ε * (1 - p) / 2) :
    (Q ^ 2)⁻¹ * (t ^ (1 - p) * (4 * Q ^ 2 * (C₁ * (A * x) ^ κ) * A)) ≤
      4 * C₁ * A * A ^ κ * x ^ (-κ) := by
  have hpow : t ^ (1 - p) = x ^ (-ε * (1 - p)) := by
    rw [ht, ← Real.rpow_mul hx.le]
  have hmul : (A * x) ^ κ = A ^ κ * x ^ κ := Real.mul_rpow hA hx.le
  have hexp : x ^ (-ε * (1 - p)) * x ^ κ = x ^ (-κ) := by
    rw [← Real.rpow_add hx]; congr 1; rw [hκ]; ring
  have hinv : (Q ^ 2)⁻¹ * Q ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hQ0.ne')
  have heq : (Q ^ 2)⁻¹ * (t ^ (1 - p) * (4 * Q ^ 2 * (C₁ * (A * x) ^ κ) * A)) =
      4 * C₁ * A * A ^ κ * (x ^ (-ε * (1 - p)) * x ^ κ) := by
    rw [hpow, hmul]
    calc (Q ^ 2)⁻¹ * (x ^ (-ε * (1 - p)) * (4 * Q ^ 2 * (C₁ * (A ^ κ * x ^ κ)) * A))
        = (Q ^ 2)⁻¹ * Q ^ 2 * (4 * C₁ * A * A ^ κ * (x ^ (-ε * (1 - p)) * x ^ κ)) := by ring
      _ = 4 * C₁ * A * A ^ κ * (x ^ (-ε * (1 - p)) * x ^ κ) := by rw [hinv, one_mul]
  rw [heq, hexp]

/-- Term three: the window term, `t⁻¹^3 = x^(3ε)` and `ε = σ/6`, so the saving is `x^(-σ/2)`. -/
lemma term3 (x Q t X E C σ ε : ℝ) (hx : 0 < x) (hQ0 : 0 < Q) (ht0 : 0 ≤ t)
    (ht : t = x ^ (-ε)) (hε : ε = σ / 6) (hE : (Q ^ 2 + X) * E ≤ C * Q * x ^ (-σ)) :
    (Q ^ 2)⁻¹ * (t⁻¹ ^ 3 * (Q * (4 * Q ^ 2 + 4 * X) * E)) ≤ 4 * C * x ^ (-(σ / 2)) := by
  have hti : t⁻¹ = x ^ ε := by rw [ht, Real.rpow_neg hx.le, inv_inv]
  have h3 : (x ^ ε) ^ 3 = x ^ (ε * 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hcomb : x ^ (ε * 3) * x ^ (-σ) = x ^ (-(σ / 2)) := by
    rw [← Real.rpow_add hx]; congr 1; rw [hε]; ring
  have hT : t⁻¹ ^ 3 * x ^ (-σ) = x ^ (-(σ / 2)) := by
    rw [hti, h3, hcomb]
  have hT0 : 0 ≤ t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 ht0) 3
  have hQ1 : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ0.ne'
  have hQi : (Q ^ 2)⁻¹ * Q = Q⁻¹ := by
    rw [pow_two, mul_inv]
    calc Q⁻¹ * Q⁻¹ * Q = Q⁻¹ * (Q⁻¹ * Q) := by ring
      _ = Q⁻¹ := by rw [hQ1, mul_one]
  calc (Q ^ 2)⁻¹ * (t⁻¹ ^ 3 * (Q * (4 * Q ^ 2 + 4 * X) * E))
      = ((Q ^ 2)⁻¹ * Q) * (t⁻¹ ^ 3 * (4 * ((Q ^ 2 + X) * E))) := by ring
    _ = Q⁻¹ * (t⁻¹ ^ 3 * (4 * ((Q ^ 2 + X) * E))) := by rw [hQi]
    _ ≤ Q⁻¹ * (t⁻¹ ^ 3 * (4 * (C * Q * x ^ (-σ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hE]) hT0)
          (inv_nonneg.2 hQ0.le)
    _ = (Q⁻¹ * Q) * (4 * C * (t⁻¹ ^ 3 * x ^ (-σ))) := by ring
    _ = 4 * C * (t⁻¹ ^ 3 * x ^ (-σ)) := by rw [hQ1, one_mul]
    _ = 4 * C * x ^ (-(σ / 2)) := by rw [hT]

end KappaP.A07

open KappaP KappaP.A07 Finset in
theorem KappaP.itemA07 : KappaP.ItemA07 := by
  intro hA02 hA03 hA05 hA16 b a hb hFam hWin
  obtain ⟨p, A, δ, hp0, hp1, hA1, hδ, N₁, hN₁⟩ := hFam
  obtain ⟨σ, C, hσ, hC0, N₂, hN₂⟩ := hWin
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = σ / 6 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact div_pos hσ (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ε * (1 - p) / 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]; exact div_pos (mul_pos hε0 (by linarith)) (by norm_num)
  obtain ⟨C₁, hC₁0, hC₁⟩ := hA16 κ hκ0
  obtain ⟨η₁, hη₁⟩ : ∃ η₁ : ℝ, η₁ = min δ (min κ (σ / 2)) := ⟨_, rfl⟩
  have hη₁0 : 0 < η₁ := by rw [hη₁]; exact lt_min hδ (lt_min hκ0 (div_pos hσ two_pos))
  have hη₁δ : η₁ ≤ δ := by rw [hη₁]; exact min_le_left _ _
  have hη₁κ : η₁ ≤ κ := by rw [hη₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hη₁σ : η₁ ≤ σ / 2 := by rw [hη₁]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = η₁ / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 + 4 * C₁ * A * A ^ κ + 4 * C := ⟨_, rfl⟩
  have hcoef : 0 ≤ 4 * C₁ * A * A ^ κ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₁0) hA0) (Real.rpow_nonneg hA0 _)
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  obtain ⟨N₃, hN₃⟩ := KappaOmega2.xx_large b hb (K ^ η⁻¹ + ((b : ℝ) ^ 200 + 1))
  refine ⟨η, hη0, max (max N₁ N₂) N₃, fun N hN Q hQlo hQhi => ?_⟩
  have hN1 : N₁ ≤ N := by omega
  have hN2 : N₂ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hx := hN₃ N hN3
  set x := KappaOmega2.xx b N with hxdef
  have hx0 : 0 < x := KappaOmega2.xx_pos b N hb
  have hx1 : 1 < x := KappaOmega2.one_lt_xx b N hb
  have hb200 : (0 : ℝ) ≤ (b : ℝ) ^ 200 := by positivity
  have hKr : 0 ≤ K ^ η⁻¹ := Real.rpow_nonneg hK0 _
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hQlo
  have hbQ : b < Q := by
    by_contra hcon
    have hQb : (Q : ℝ) ≤ (b : ℝ) := by exact_mod_cast not_lt.mp hcon
    have h1 : x ^ (1 / 200 : ℝ) ≤ (b : ℝ) := le_trans hQlo hQb
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) h1 200
    rw [root200_pow _ hx0.le] at h2
    linarith
  obtain ⟨X, E, hW, hE⟩ := hN₂ N hN2 Q hQlo hQhi
  have hcA := hN₁ N hN1
  have ht0 : 0 < x ^ (-ε) := Real.rpow_pos_of_pos hx0 _
  have ht1 : x ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
  have hcond : ∀ w : ℤ, w ≠ 0 → |(w : ℝ)| ≤ A * x →
      ((((primesIn Q).filter (fun r : ℕ => ((r ^ 2 : ℕ) : ℤ) ∣ w)).card : ℕ) : ℝ) ≤
        C₁ * (A * x) ^ κ := by
    intro w hw hwle
    have hsub : (primesIn Q).filter (fun r : ℕ => ((r ^ 2 : ℕ) : ℤ) ∣ w) ⊆
        (primesIn Q).filter (fun r : ℕ => (r : ℤ) ∣ w) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨hr.1, dvd_trans ?_ hr.2⟩
      push_cast
      exact dvd_pow_self _ two_ne_zero
    have hcard : ((((primesIn Q).filter (fun r : ℕ => ((r ^ 2 : ℕ) : ℤ) ∣ w)).card : ℕ) : ℝ) ≤
        ((((primesIn Q).filter (fun r : ℕ => (r : ℤ) ∣ w)).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hC₁ (A * x) (primesIn Q) w hw hwle)
  have hTd0 : 0 ≤ C₁ * (A * x) ^ κ :=
    mul_nonneg hC₁0 (Real.rpow_nonneg (mul_nonneg hA0 hx0.le) _)
  have hS := hA05 hA02 hA03 b X Q (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) x p
    (x ^ (-(85 / 167 + δ))) A E (x ^ (-ε)) (C₁ * (A * x) ^ κ) hb hbQ hp0 hp1 ht0
    (Real.rpow_nonneg hx0.le _) hA0 hTd0 hcA hW hcond
  have hTp0 : 0 ≤ (x ^ (-ε)) ^ (1 - p) := Real.rpow_nonneg ht0.le _
  have hTp1 : (x ^ (-ε)) ^ (1 - p) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
  have hT1 := term1 x Q ((x ^ (-ε)) ^ (1 - p)) δ hx0 hQ0 hQhi hTp1
  have hT2 := term2 x Q (x ^ (-ε)) p A C₁ ε κ hx0 hA0 hQ0 rfl hκ
  have hT3 := term3 x Q (x ^ (-ε)) (X : ℝ) E C σ ε hx0 hQ0 ht0.le rfl hε hE
  have hsplit : ((Q : ℝ) ^ 2)⁻¹ * ((x ^ (-ε)) ^ (1 - p) * (4 * (Q : ℝ) ^ 3 * x ^ (-(85 / 167 + δ))
      + 4 * (Q : ℝ) ^ 2 * (C₁ * (A * x) ^ κ) * A)
      + (x ^ (-ε))⁻¹ ^ 3 * ((Q : ℝ) * (4 * (Q : ℝ) ^ 2 + 4 * (X : ℝ)) * E))
      = ((Q : ℝ) ^ 2)⁻¹ * ((x ^ (-ε)) ^ (1 - p) * (4 * (Q : ℝ) ^ 3 * x ^ (-(85 / 167 + δ))))
        + ((Q : ℝ) ^ 2)⁻¹ * ((x ^ (-ε)) ^ (1 - p) * (4 * (Q : ℝ) ^ 2 * (C₁ * (A * x) ^ κ) * A))
        + ((Q : ℝ) ^ 2)⁻¹ * ((x ^ (-ε)) ⁻¹ ^ 3 * ((Q : ℝ) * (4 * (Q : ℝ) ^ 2 + 4 * (X : ℝ)) * E)) := by
    ring
  have hfin : sqBlock (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) Q ≤
      4 * x ^ (-δ) + 4 * C₁ * A * A ^ κ * x ^ (-κ) + 4 * C * x ^ (-(σ / 2)) := by
    refine hS.trans (Eq.trans_le hsplit ?_)
    linarith [hT1, hT2, hT3]
  have hmono1 : x ^ (-δ) ≤ x ^ (-η₁) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hmono2 : x ^ (-κ) ≤ x ^ (-η₁) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hmono3 : x ^ (-(σ / 2)) ≤ x ^ (-η₁) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hc1 : 4 * x ^ (-δ) ≤ 4 * x ^ (-η₁) := by linarith
  have hc2 : 4 * C₁ * A * A ^ κ * x ^ (-κ) ≤ 4 * C₁ * A * A ^ κ * x ^ (-η₁) :=
    mul_le_mul_of_nonneg_left hmono2 hcoef
  have hc3 : 4 * C * x ^ (-(σ / 2)) ≤ 4 * C * x ^ (-η₁) :=
    mul_le_mul_of_nonneg_left hmono3 (by linarith)
  have hKexp : K * x ^ (-η₁) = 4 * x ^ (-η₁) + 4 * C₁ * A * A ^ κ * x ^ (-η₁)
      + 4 * C * x ^ (-η₁) := by
    rw [hK]; ring
  have hsum : 4 * x ^ (-δ) + 4 * C₁ * A * A ^ κ * x ^ (-κ) + 4 * C * x ^ (-(σ / 2))
      ≤ K * x ^ (-η₁) := by
    linarith [hc1, hc2, hc3, hKexp]
  have hKx : K ≤ x ^ η := by
    calc K = (K ^ η⁻¹) ^ η := (Real.rpow_inv_rpow hK0 hη0.ne').symm
      _ ≤ x ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hK0 _) (by linarith) hη0.le
  have hxηη : x ^ (-η₁) = x ^ (-η) * x ^ (-η) := by
    rw [← Real.rpow_add hx0]; congr 1; rw [hη]; ring
  have hxη : x ^ η * x ^ (-η) = 1 := by
    rw [← Real.rpow_add hx0]; simp
  calc sqBlock (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) Q
      ≤ 4 * x ^ (-δ) + 4 * C₁ * A * A ^ κ * x ^ (-κ) + 4 * C * x ^ (-(σ / 2)) := hfin
    _ ≤ K * x ^ (-η₁) := hsum
    _ = K * (x ^ (-η) * x ^ (-η)) := by rw [hxηη]
    _ ≤ x ^ η * (x ^ (-η) * x ^ (-η)) :=
        mul_le_mul_of_nonneg_right hKx (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _))
    _ = x ^ (-η) := by rw [← mul_assoc, hxη, one_mul]
