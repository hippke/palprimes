import B4Level.Statements
import Omega3.Items.L10
import Palprimes.TL1.Asymp

namespace B4Level.C01
open B4Level Finset Palprimes

end B4Level.C01

theorem B4Level.itemC01 : B4Level.ItemC01 := by
  intro hG01 h29 N H p V P hp0 hp1 hMaj D j β t Td hD hj hjN ht hV hTd hdiv
  have hg : Omega3.IsDigitWeight 4 g4 := hG01.1
  obtain ⟨hPmaj, hPavg⟩ := hMaj
  set Qs := (Finset.Ico D (2 * D)).filter (fun q => Nat.Coprime q 4) with hQs
  set J := Finset.Ico (N - j) N with hJdef
  have hJ : J ⊆ Finset.range (N + 1) := by
    intro k hk
    simp only [hJdef, Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  have hP0 : ∀ α : ℝ, 0 ≤ P α := fun α =>
    (Real.rpow_nonneg (norm_nonneg _) p).trans (hPmaj α)
  have hpt : ∀ α : ℝ, ‖Omega3.fg 4 g4 N α‖ ≤
      t ^ (1 - p) * P α + t⁻¹ ^ 3 * ‖Omega3.gJ 4 g4 N J α‖ ^ 4 := fun α =>
    Palprimes.cut_pointwise _ _ _ _ _ (norm_nonneg _)
      (Omega3.L10_F_le_G 4 g4 hg N J hJ α) ht hp0 hp1.le (hPmaj α)
  have hblock : Omega3.blockL1 4 g4 N D β ≤
      t ^ (1 - p) * (∑ q ∈ Qs, ∑ h ∈ Finset.range q, P ((h : ℝ) / q + β)) +
      t⁻¹ ^ 3 * (∑ d ∈ Qs, ∑ h ∈ Palprimes.redRes d,
        ‖Omega3.gJ 4 g4 N J ((h : ℝ) / d + β)‖ ^ 4) := by
    unfold Omega3.blockL1 Omega3.L1farey
    rw [← hQs]
    calc _ ≤ ∑ d ∈ Qs, ∑ h ∈ Palprimes.redRes d,
            (t ^ (1 - p) * P ((h : ℝ) / d + β) +
              t⁻¹ ^ 3 * ‖Omega3.gJ 4 g4 N J ((h : ℝ) / d + β)‖ ^ 4) :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun h _ => hpt _
      _ = t ^ (1 - p) * (∑ d ∈ Qs, ∑ h ∈ Palprimes.redRes d, P ((h : ℝ) / d + β)) +
          t⁻¹ ^ 3 * (∑ d ∈ Qs, ∑ h ∈ Palprimes.redRes d,
            ‖Omega3.gJ 4 g4 N J ((h : ℝ) / d + β)‖ ^ 4) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
          have h1 : (∑ d ∈ Qs, ∑ h ∈ Palprimes.redRes d, P ((h : ℝ) / d + β)) ≤
              ∑ d ∈ Qs, ∑ h ∈ Finset.range d, P ((h : ℝ) / d + β) :=
            Finset.sum_le_sum fun d _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hP0 _
          have htp : 0 ≤ t ^ (1 - p) := Real.rpow_nonneg ht.le _
          exact add_le_add (mul_le_mul_of_nonneg_left h1 htp) le_rfl
  have hQpos : ∀ q ∈ Qs, 1 ≤ q := by
    intro q hq
    simp only [hQs, Finset.mem_filter, Finset.mem_Ico] at hq
    omega
  have hQdiv : ∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 4 ^ (2 * N + 1) →
      ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td := by
    intro w hw hwle
    have hsub : Qs.filter (fun q : ℕ => (q : ℤ) ∣ w) ⊆
        (Finset.Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hcard : ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤
        (((Finset.Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hdiv w hw hwle)
  have hMajAvg := hPavg Qs β Td hQpos hTd hQdiv
  have hcardQ : (Qs.card : ℝ) ≤ D := by
    have : Qs.card ≤ D := by
      calc Qs.card ≤ (Finset.Ico D (2 * D)).card := Finset.card_filter_le _ _
        _ = D := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  have hsumq : (∑ q ∈ Qs, (q : ℝ)) ≤ 2 * (D : ℝ) ^ 2 := by
    calc (∑ q ∈ Qs, (q : ℝ)) ≤ ∑ _q ∈ Qs, (2 * (D : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [hQs, Finset.mem_filter, Finset.mem_Ico] at hq
          exact_mod_cast hq.1.2.le
      _ = (Qs.card : ℝ) * (2 * (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * (2 * (D : ℝ)) := mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ = 2 * (D : ℝ) ^ 2 := by ring
  have hsup : ((Qs.sup id : ℕ) : ℝ) ≤ 2 * D := by
    have : Qs.sup id ≤ 2 * D := Finset.sup_le fun q hq => by
      simp only [hQs, Finset.mem_filter, Finset.mem_Ico] at hq
      simp only [id]
      omega
    exact_mod_cast this
  have hFirst : ∑ q ∈ Qs, ∑ h ∈ Finset.range q, P ((h : ℝ) / q + β) ≤
      2 * (D : ℝ) ^ 2 * V + 2 * D * Td := by
    refine hMajAvg.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hsumq hV
    · exact mul_le_mul_of_nonneg_right hsup hTd
  have hL29 := h29 4 g4 N j D β (by norm_num) hg.1 hj hjN hD
  rw [← hJdef, ← hQs] at hL29
  have hL29' : (∑ d ∈ Qs, ∑ h ∈ Palprimes.redRes d,
        ‖Omega3.gJ 4 g4 N J ((h : ℝ) / d + β)‖ ^ 4) ≤
      6 * (4 * (D : ℝ) ^ 2 + 8 * (4 : ℝ) ^ (2 * j)) * Omega3.mw4 4 g4 ^ j := by
    refine hL29.trans_eq ?_
    push_cast
    ring
  have htp : 0 ≤ t ^ (1 - p) := Real.rpow_nonneg ht.le _
  have hti : 0 ≤ t⁻¹ ^ 3 := by positivity
  exact hblock.trans (add_le_add (mul_le_mul_of_nonneg_left hFirst htp)
    (mul_le_mul_of_nonneg_left hL29' hti))
