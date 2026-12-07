import KappaP.Statements

namespace KappaP.A05
open Finset

/-- Pointwise cut at height `t`: from `f ≤ g` and `f ^ p ≤ P` we get `f ≤ t ^ (1 - p) * P + t⁻¹ ^ 3 * g ^ 4`. -/
lemma cut (f g P t p : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hfg : f ≤ g) (hP : f ^ p ≤ P) (ht : 0 < t)
    (hp0 : 0 < p) (hp1 : p < 1) :
    f ≤ t ^ (1 - p) * P + t⁻¹ ^ 3 * g ^ 4 := by
  have hP0 : 0 ≤ P := le_trans (Real.rpow_nonneg hf _) hP
  have hq : 0 ≤ t⁻¹ ^ 3 * g ^ 4 := by positivity
  have hm : 0 ≤ t ^ (1 - p) * P := mul_nonneg (Real.rpow_nonneg ht.le _) hP0
  by_cases h : f ≤ t
  · have h1 : p + (1 - p) = 1 := by ring
    have hsplit : f ^ p * f ^ (1 - p) = f := by
      rw [← Real.rpow_add' hf (by rw [h1]; norm_num), h1, Real.rpow_one]
    have hpow : f ^ (1 - p) ≤ t ^ (1 - p) := Real.rpow_le_rpow hf h (by linarith)
    calc f = f ^ p * f ^ (1 - p) := hsplit.symm
      _ ≤ P * t ^ (1 - p) := mul_le_mul hP hpow (Real.rpow_nonneg hf _) hP0
      _ = t ^ (1 - p) * P := mul_comm _ _
      _ ≤ t ^ (1 - p) * P + t⁻¹ ^ 3 * g ^ 4 := le_add_of_nonneg_right hq
  · rw [not_le] at h
    have hgt : t ≤ g := le_trans h.le hfg
    have h3 : t ^ 3 * f ≤ g ^ 4 := by
      calc t ^ 3 * f ≤ g ^ 3 * f := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hgt 3) hf
        _ ≤ g ^ 3 * g := mul_le_mul_of_nonneg_left hfg (pow_nonneg hg 3)
        _ = g ^ 4 := by ring
    have h4 : f ≤ t⁻¹ ^ 3 * g ^ 4 := by
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith [h3]
    linarith [hm, h4]

/-- Injectivity of squaring on `ℕ`. -/
lemma sq_inj : Function.Injective (fun r : ℕ => r ^ 2) := fun _ _ h => Nat.pow_left_injective (by norm_num) h

end KappaP.A05

open KappaP KappaP.A05 Finset in
theorem KappaP.itemA05 : KappaP.ItemA05 := by
  intro hA02 hA03 b X Q F x p V A E t Td hb hbQ hp0 hp1 ht hV hA hTd hCos hWin hcond
  obtain ⟨ι, I, c, φ, hc, hMaj, hV', hA', hφ⟩ := hCos
  obtain ⟨e, a, ha, hF, hE⟩ := hWin
  -- the primes and the moduli q = r ^ 2
  have hpr : ∀ r ∈ primesIn Q, Q ≤ r ∧ r < 2 * Q ∧ r.Prime := by
    intro r hr
    simp only [primesIn, Finset.mem_filter, Finset.mem_Ico] at hr
    exact ⟨hr.1.1, hr.1.2, hr.2⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hPc : ((primesIn Q).card : ℝ) ≤ Q := by
    have : (primesIn Q).card ≤ Q := by
      calc (primesIn Q).card ≤ (Finset.Ico Q (2 * Q)).card := Finset.card_filter_le _ _
        _ = Q := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  have hinjOn : ∀ x ∈ primesIn Q, ∀ y ∈ primesIn Q, x ^ 2 = y ^ 2 → x = y := by
    intro x _ y _ hxy
    exact Nat.pow_left_injective (by norm_num) hxy
  obtain ⟨Qs, hQs⟩ : ∃ Qs : Finset ℕ, Qs = (primesIn Q).image (fun r => r ^ 2) := ⟨_, rfl⟩
  have hQsge : ∀ q ∈ Qs, 1 ≤ q := by
    intro q hq
    rw [hQs, Finset.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    have hQr := (hpr r hr).1
    exact Nat.one_le_pow 2 r (by omega)
  -- pointwise cut and the cut over each block of squares
  have hcut : ∀ α : ℝ, ‖F α‖ ≤ t ^ (1 - p) * (∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * α)) +
      t⁻¹ ^ 3 * ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * α)‖ ^ 4 :=
    fun α => cut _ _ _ t p (norm_nonneg _) (norm_nonneg _) (hF α) (hMaj α) ht hp0 hp1
  have hper : ∀ r ∈ primesIn Q,
      ∑ h ∈ range (r ^ 2), ‖F ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ))‖ ≤
        t ^ (1 - p) * (∑ h ∈ range (r ^ 2), ∑ i ∈ I,
            c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))) +
        t⁻¹ ^ 3 * ∑ h ∈ range (r ^ 2),
            ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))‖ ^ 4 := by
    intro r _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun h _ => hcut _
  have hS : ∀ r ∈ primesIn Q,
      ((r : ℝ) ^ 2)⁻¹ * ∑ h ∈ range (r ^ 2), ‖F ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ))‖ ≤
        ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) * (∑ h ∈ range (r ^ 2), ∑ i ∈ I,
            c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))) +
          t⁻¹ ^ 3 * ∑ h ∈ range (r ^ 2),
            ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))‖ ^ 4) := by
    intro r hr
    have hr1 := hpr r hr
    have hQrR : (Q : ℝ) ≤ r := by exact_mod_cast hr1.1
    have hinv : ((r : ℝ) ^ 2)⁻¹ ≤ ((Q : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hQpos 2) (pow_le_pow_left₀ hQpos.le hQrR 2)
    have hsum0 : 0 ≤ ∑ h ∈ range (r ^ 2), ‖F ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ))‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ((r : ℝ) ^ 2)⁻¹ * ∑ h ∈ range (r ^ 2), ‖F ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ))‖
        ≤ ((Q : ℝ) ^ 2)⁻¹ * ∑ h ∈ range (r ^ 2), ‖F ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ))‖ :=
          mul_le_mul_of_nonneg_right hinv hsum0
      _ ≤ _ := mul_le_mul_of_nonneg_left (hper r hr) (by positivity)
  have hSB : sqBlock F Q ≤ ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) *
        (∑ r ∈ primesIn Q, ∑ h ∈ range (r ^ 2), ∑ i ∈ I,
          c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))) +
      t⁻¹ ^ 3 * ∑ r ∈ primesIn Q, ∑ h ∈ range (r ^ 2),
          ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))‖ ^ 4) := by
    unfold sqBlock
    calc ∑ r ∈ primesIn Q, ((r : ℝ) ^ 2)⁻¹ * ∑ h ∈ range (r ^ 2), ‖F ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ))‖
        ≤ ∑ r ∈ primesIn Q, ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) * (∑ h ∈ range (r ^ 2), ∑ i ∈ I,
            c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))) +
          t⁻¹ ^ 3 * ∑ h ∈ range (r ^ 2),
            ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))‖ ^ 4) :=
          Finset.sum_le_sum hS
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- first part: the diagonal, from A03
  have hdiv : ∀ w : ℤ, w ≠ 0 → |(w : ℝ)| ≤ A * x →
      ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td := by
    intro w hw hwle
    have hc' := hcond w hw hwle
    have hcard : (Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card =
        ((primesIn Q).filter (fun r : ℕ => ((r ^ 2 : ℕ) : ℤ) ∣ w)).card := by
      rw [hQs, Finset.filter_image, Finset.card_image_of_injective _ sq_inj]
    rw [hcard]
    exact hc'
  have hA03' := hA03 ι I c φ (A * x) Qs 0 Td hc hφ hQsge hTd hdiv
  have hPr : ∑ r ∈ primesIn Q, ∑ h ∈ range (r ^ 2), ∑ i ∈ I,
        c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ))) =
      ∑ q ∈ Qs, ∑ h ∈ range q, ∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + 0)) := by
    simp only [add_zero]
    rw [hQs, Finset.sum_image hinjOn]
  have hsumq : ∑ q ∈ Qs, (q : ℝ) ≤ 4 * (Q : ℝ) ^ 3 := by
    rw [hQs, Finset.sum_image hinjOn]
    calc ∑ r ∈ primesIn Q, ((r ^ 2 : ℕ) : ℝ) ≤ ∑ _r ∈ primesIn Q, 4 * (Q : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr2 : (r : ℝ) ≤ 2 * Q := by exact_mod_cast (hpr r hr).2.1.le
          have hr0 : (0 : ℝ) ≤ r := by positivity
          push_cast
          nlinarith
      _ = ((primesIn Q).card : ℝ) * (4 * (Q : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q * (4 * (Q : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hPc (by positivity)
      _ = 4 * (Q : ℝ) ^ 3 := by ring
  have hsup : ((Qs.sup id : ℕ) : ℝ) ≤ 4 * (Q : ℝ) ^ 2 := by
    have : Qs.sup id ≤ 4 * Q ^ 2 := by
      rw [hQs, Finset.sup_image]
      refine Finset.sup_le fun r hr => ?_
      have hr2 : r ≤ 2 * Q := (hpr r hr).2.1.le
      simp only [Function.comp_apply, id]
      calc r ^ 2 ≤ (2 * Q) ^ 2 := Nat.pow_le_pow_left hr2 2
        _ = 4 * Q ^ 2 := by ring
    exact_mod_cast this
  have hFirst : ∑ r ∈ primesIn Q, ∑ h ∈ range (r ^ 2), ∑ i ∈ I,
        c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ))) ≤
      4 * (Q : ℝ) ^ 3 * V + 4 * (Q : ℝ) ^ 2 * Td * A := by
    have h1 : (∑ q ∈ Qs, (q : ℝ)) * ∑ i ∈ I with φ i = 0, c i ≤ 4 * (Q : ℝ) ^ 3 * V :=
      mul_le_mul hsumq hV' (Finset.sum_nonneg fun i hi => hc i (Finset.mem_filter.1 hi).1)
        (by positivity)
    have h2 : ((Qs.sup id : ℕ) : ℝ) * Td * ∑ i ∈ I, c i ≤ 4 * (Q : ℝ) ^ 2 * Td * A :=
      mul_le_mul (mul_le_mul_of_nonneg_right hsup hTd) hA' (Finset.sum_nonneg fun i hi => hc i hi)
        (mul_nonneg (by positivity) hTd)
    rw [hPr]
    linarith [hA03', h1, h2]
  -- second part: the off-diagonal, from A02
  have hm0 : 0 ≤ KappaOmega2.mw4 X a := by unfold KappaOmega2.mw4; positivity
  have hEnn : 0 ≤ E := le_trans hm0 hE
  have hBr : ∀ r ∈ primesIn Q, ∑ h ∈ range (r ^ 2),
        ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))‖ ^ 4 ≤
      (4 * (Q : ℝ) ^ 2 + 4 * X) * E := by
    intro r hr
    obtain ⟨hQr, hr2', hrp⟩ := hpr r hr
    have hbr : ¬ r ∣ b := by
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hcop : Nat.Coprime (r ^ 2) b :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hrp).2 hbr)
    have hq1 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r (by omega)
    have hA := hA02 b e X (r ^ 2) 0 a hb hq1 hcop ha
    simp only [add_zero] at hA
    have hr2 : ((r ^ 2 : ℕ) : ℝ) ≤ 4 * (Q : ℝ) ^ 2 := by
      have hrR : (r : ℝ) ≤ 2 * Q := by exact_mod_cast hr2'.le
      have hr0 : (0 : ℝ) ≤ r := by positivity
      push_cast
      nlinarith
    have hle : ((r ^ 2 : ℕ) : ℝ) + 4 * X ≤ 4 * (Q : ℝ) ^ 2 + 4 * X := by linarith
    have hbound : (((r ^ 2 : ℕ) : ℝ) + 4 * X) * KappaOmega2.mw4 X a ≤
        (4 * (Q : ℝ) ^ 2 + 4 * X) * E :=
      mul_le_mul hle hE hm0 (by positivity)
    exact hA.trans hbound
  have hBsum : ∑ r ∈ primesIn Q, ∑ h ∈ range (r ^ 2),
        ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))‖ ^ 4 ≤
      Q * (4 * (Q : ℝ) ^ 2 + 4 * X) * E := by
    calc ∑ r ∈ primesIn Q, ∑ h ∈ range (r ^ 2),
          ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))‖ ^ 4
        ≤ ∑ _r ∈ primesIn Q, (4 * (Q : ℝ) ^ 2 + 4 * X) * E :=
          Finset.sum_le_sum fun r hr => hBr r hr
      _ = ((primesIn Q).card : ℝ) * ((4 * (Q : ℝ) ^ 2 + 4 * X) * E) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q * ((4 * (Q : ℝ) ^ 2 + 4 * X) * E) :=
          mul_le_mul_of_nonneg_right hPc (mul_nonneg (by positivity) hEnn)
      _ = Q * (4 * (Q : ℝ) ^ 2 + 4 * X) * E := by ring
  -- assemble
  calc sqBlock F Q
      ≤ ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) *
          (∑ r ∈ primesIn Q, ∑ h ∈ range (r ^ 2), ∑ i ∈ I,
            c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))) +
        t⁻¹ ^ 3 * ∑ r ∈ primesIn Q, ∑ h ∈ range (r ^ 2),
          ‖KappaOmega2.Gg X a ((b : ℝ) ^ e * ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ)))‖ ^ 4) := hSB
    _ ≤ ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) * (4 * (Q : ℝ) ^ 3 * V + 4 * (Q : ℝ) ^ 2 * Td * A) +
          t⁻¹ ^ 3 * (Q * (4 * (Q : ℝ) ^ 2 + 4 * X) * E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hFirst (Real.rpow_nonneg ht.le _))
          (mul_le_mul_of_nonneg_left hBsum (by positivity))
