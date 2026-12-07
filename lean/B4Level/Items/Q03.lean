import B4Level.Statements
import Omega3.Items.Q04
import Palprimes.TL1.Asymp

namespace B4Level.Q03
open B4Level Finset Palprimes

end B4Level.Q03

theorem B4Level.itemQ03 : B4Level.ItemQ03 := by
  intro hG01 hQ01 hQ02 hPars N H p V P hp0 hp1 hV hMaj Q j t hQ4 hj1 hjN hjQ ht
  have hg : Omega3.IsDigitWeight 4 g4 := hG01.1
  obtain ⟨hPmaj, hPavg⟩ := hMaj
  have hQ01' : ∀ N q : ℕ, 1 ≤ q →
      Omega3.AW 4 g4 N q ≤ (q : ℝ)⁻¹ * ∑ h ∈ Finset.range q, ‖Omega3.fg 4 g4 N ((h : ℝ) / q)‖ :=
    hQ01 hG01
  set J := Finset.Ico (N - j) N with hJdef
  have hJ : J ⊆ Finset.range (N + 1) := by
    intro k hk
    simp only [hJdef, Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  have hcut : ∀ α : ℝ, ‖Omega3.fg 4 g4 N α‖ ≤
      t ^ (1 - p) * P α + t⁻¹ ^ 3 * ‖Omega3.gJ 4 g4 N J α‖ ^ 4 := fun α =>
    Palprimes.cut_pointwise _ _ _ _ _ (norm_nonneg _)
      (Omega3.Q04_F_le_G 4 g4 hg N J hJ α) ht hp0 hp1.le (hPmaj α)
  have hpr : ∀ r ∈ B4Level.primesIn Q, Q ≤ r ∧ r < 2 * Q ∧ r.Prime := by
    intro r hr
    simp only [B4Level.primesIn, Finset.mem_filter, Finset.mem_Ico] at hr
    exact ⟨hr.1.1, hr.1.2, hr.2⟩
  have hper : ∀ r ∈ B4Level.primesIn Q, Omega3.AW 4 g4 N (r ^ 2) ≤
      ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) * ∑ h ∈ Finset.range (r ^ 2), P ((h : ℝ) / (r ^ 2 : ℕ) + 0) +
        t⁻¹ ^ 3 * ∑ h ∈ Finset.range (r ^ 2), ‖Omega3.gJ 4 g4 N J ((h : ℝ) / (r ^ 2 : ℕ) + 0)‖ ^ 4) := by
    intro r hr
    obtain ⟨hQr, _, _⟩ := hpr r hr
    have hr1 : 1 ≤ r ^ 2 := by
      have : 1 ≤ r := by omega
      exact Nat.one_le_pow 2 r (by omega)
    have h1 := hQ01' N (r ^ 2) hr1
    have hQrR : (Q : ℝ) ≤ r := by exact_mod_cast hQr
    have hQpos : (0 : ℝ) < (Q : ℝ) ^ 2 := by
      have : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
      positivity
    have hinv : ((r ^ 2 : ℕ) : ℝ)⁻¹ ≤ ((Q : ℝ) ^ 2)⁻¹ := by
      rw [Nat.cast_pow]
      exact inv_anti₀ hQpos (pow_le_pow_left₀ (by linarith) hQrR 2)
    have hsum0 : 0 ≤ ∑ h ∈ Finset.range (r ^ 2), ‖Omega3.fg 4 g4 N ((h : ℝ) / (r ^ 2 : ℕ))‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : ∑ h ∈ Finset.range (r ^ 2), ‖Omega3.fg 4 g4 N ((h : ℝ) / (r ^ 2 : ℕ))‖ ≤
        t ^ (1 - p) * ∑ h ∈ Finset.range (r ^ 2), P ((h : ℝ) / (r ^ 2 : ℕ) + 0) +
          t⁻¹ ^ 3 * ∑ h ∈ Finset.range (r ^ 2), ‖Omega3.gJ 4 g4 N J ((h : ℝ) / (r ^ 2 : ℕ) + 0)‖ ^ 4 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun h _ => ?_
      simpa only [add_zero] using hcut ((h : ℝ) / (r ^ 2 : ℕ))
    calc Omega3.AW 4 g4 N (r ^ 2)
        ≤ ((r ^ 2 : ℕ) : ℝ)⁻¹ * ∑ h ∈ Finset.range (r ^ 2), ‖Omega3.fg 4 g4 N ((h : ℝ) / (r ^ 2 : ℕ))‖ := h1
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * ∑ h ∈ Finset.range (r ^ 2), ‖Omega3.fg 4 g4 N ((h : ℝ) / (r ^ 2 : ℕ))‖ :=
          mul_le_mul_of_nonneg_right hinv hsum0
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  set Qs := (B4Level.primesIn Q).image (fun r => r ^ 2) with hQs
  have hQpos : ∀ q ∈ Qs, 1 ≤ q := by
    intro q hq
    rw [hQs, Finset.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    have hQr := (hpr r hr).1
    have : 1 ≤ r := by omega
    exact Nat.one_le_pow 2 r (by omega)
  set Td : ℝ := (Nat.log 2 (H * 4 ^ (2 * N + 1)) : ℝ) with hTddef
  have hTd0 : 0 ≤ Td := Nat.cast_nonneg _
  have hdiv : ∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 4 ^ (2 * N + 1) →
      ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td := by
    intro w hw hwle
    have hwle' : |w| ≤ ((H * 4 ^ (2 * N + 1) : ℕ) : ℤ) := by
      push_cast
      exact hwle
    have hcard := hQ02 (H * 4 ^ (2 * N + 1)) Q w hw hwle'
    rw [← hQs] at hcard
    rw [hTddef]
    exact_mod_cast hcard
  have hMajAvg := hPavg Qs 0 Td hQpos hTd0 hdiv
  have hinj : ∀ x ∈ B4Level.primesIn Q, ∀ y ∈ B4Level.primesIn Q, x ^ 2 = y ^ 2 → x = y := by
    intro x _ y _ hxy
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hxy
  have hPc : ((B4Level.primesIn Q).card : ℝ) ≤ Q := by
    have : (B4Level.primesIn Q).card ≤ Q := by
      calc (B4Level.primesIn Q).card ≤ (Finset.Ico Q (2 * Q)).card := Finset.card_filter_le _ _
        _ = Q := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  have hsumq : (∑ q ∈ Qs, (q : ℝ)) ≤ 4 * (Q : ℝ) ^ 3 := by
    rw [hQs, Finset.sum_image hinj]
    calc ∑ r ∈ B4Level.primesIn Q, ((r ^ 2 : ℕ) : ℝ)
        ≤ ∑ _r ∈ B4Level.primesIn Q, 4 * (Q : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr2 : (r : ℝ) ≤ 2 * Q := by exact_mod_cast (hpr r hr).2.1.le
          have hr0 : (0 : ℝ) ≤ r := by positivity
          rw [Nat.cast_pow]
          nlinarith
      _ = ((B4Level.primesIn Q).card : ℝ) * (4 * (Q : ℝ) ^ 2) := by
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
  have hFirst : ∑ r ∈ B4Level.primesIn Q, ∑ h ∈ Finset.range (r ^ 2), P ((h : ℝ) / (r ^ 2 : ℕ) + 0) ≤
      4 * (Q : ℝ) ^ 3 * V + 4 * (Q : ℝ) ^ 2 * Td := by
    have hEq : ∑ r ∈ B4Level.primesIn Q, ∑ h ∈ Finset.range (r ^ 2), P ((h : ℝ) / (r ^ 2 : ℕ) + 0) =
        ∑ q ∈ Qs, ∑ h ∈ Finset.range q, P ((h : ℝ) / q + 0) := by
      rw [hQs, Finset.sum_image hinj]
    rw [hEq]
    refine hMajAvg.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hsumq hV
    · exact mul_le_mul_of_nonneg_right hsup hTd0
  have hm0 : 0 ≤ Omega3.mw4 4 g4 := by unfold Omega3.mw4; positivity
  have hSecond : ∑ r ∈ B4Level.primesIn Q, ∑ h ∈ Finset.range (r ^ 2),
        ‖Omega3.gJ 4 g4 N J ((h : ℝ) / (r ^ 2 : ℕ) + 0)‖ ^ 4 ≤
      4 * (Q : ℝ) ^ 3 * Omega3.mw4 4 g4 ^ j := by
    calc ∑ r ∈ B4Level.primesIn Q, ∑ h ∈ Finset.range (r ^ 2),
          ‖Omega3.gJ 4 g4 N J ((h : ℝ) / (r ^ 2 : ℕ) + 0)‖ ^ 4
        = ∑ r ∈ B4Level.primesIn Q, (r : ℝ) ^ 2 * Omega3.mw4 4 g4 ^ j := by
          refine Finset.sum_congr rfl fun r hr => ?_
          obtain ⟨hQr, _, hrp⟩ := hpr r hr
          refine hPars 4 g4 N j r 0 (by norm_num) hj1 hjN hrp ?_ ?_
          · intro hdvd
            have := Nat.le_of_dvd (by norm_num) hdvd
            omega
          · calc 2 * 4 ^ (2 * j + 1) ≤ Q ^ 2 := hjQ
              _ ≤ r ^ 2 := Nat.pow_le_pow_left hQr 2
      _ ≤ ∑ _r ∈ B4Level.primesIn Q, 4 * (Q : ℝ) ^ 2 * Omega3.mw4 4 g4 ^ j := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr2 : (r : ℝ) ≤ 2 * Q := by exact_mod_cast (hpr r hr).2.1.le
          have hr0 : (0 : ℝ) ≤ r := by positivity
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hm0 _)
          nlinarith
      _ = ((B4Level.primesIn Q).card : ℝ) * (4 * (Q : ℝ) ^ 2 * Omega3.mw4 4 g4 ^ j) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q * (4 * (Q : ℝ) ^ 2 * Omega3.mw4 4 g4 ^ j) :=
          mul_le_mul_of_nonneg_right hPc (by positivity)
      _ = 4 * (Q : ℝ) ^ 3 * Omega3.mw4 4 g4 ^ j := by ring
  have ht1 : 0 ≤ t ^ (1 - p) := Real.rpow_nonneg ht.le _
  have ht3 : 0 ≤ t⁻¹ ^ 3 := by positivity
  calc ∑ r ∈ B4Level.primesIn Q, Omega3.AW 4 g4 N (r ^ 2)
      ≤ ∑ r ∈ B4Level.primesIn Q, ((Q : ℝ) ^ 2)⁻¹ *
          (t ^ (1 - p) * ∑ h ∈ Finset.range (r ^ 2), P ((h : ℝ) / (r ^ 2 : ℕ) + 0) +
            t⁻¹ ^ 3 * ∑ h ∈ Finset.range (r ^ 2), ‖Omega3.gJ 4 g4 N J ((h : ℝ) / (r ^ 2 : ℕ) + 0)‖ ^ 4) :=
        Finset.sum_le_sum hper
    _ = ((Q : ℝ) ^ 2)⁻¹ *
          (t ^ (1 - p) * (∑ r ∈ B4Level.primesIn Q, ∑ h ∈ Finset.range (r ^ 2), P ((h : ℝ) / (r ^ 2 : ℕ) + 0)) +
            t⁻¹ ^ 3 * (∑ r ∈ B4Level.primesIn Q, ∑ h ∈ Finset.range (r ^ 2),
              ‖Omega3.gJ 4 g4 N J ((h : ℝ) / (r ^ 2 : ℕ) + 0)‖ ^ 4)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hFirst ht1) (mul_le_mul_of_nonneg_left hSecond ht3)
