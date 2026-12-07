import KappaP.Statements

namespace KappaP.A04

end KappaP.A04

open Finset in
open KappaOmega2 (Gg mw4) in
theorem KappaP.itemA04 : KappaP.ItemA04 := by
  intro hA01 hA03 b X D F x p V A E β t Td hb hD hp0 hp1 ht hV hA hTd hCos hWin hdiv
  obtain ⟨ι, I, c, φ, hc, hPmaj, hVd, hAs, hφ⟩ := hCos
  obtain ⟨e, a, ha, hFG, hE⟩ := hWin
  have hT0 : ∀ α : ℝ, 0 ≤ ∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * α) := fun α =>
    (Real.rpow_nonneg (norm_nonneg _) p).trans (hPmaj α)
  have hpt : ∀ α : ℝ, ‖F α‖ ≤ t ^ (1 - p) * (∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * α)) +
      t⁻¹ ^ 3 * ‖Gg X a ((b : ℝ) ^ e * α)‖ ^ 4 := fun α =>
    Palprimes.cut_pointwise _ _ _ _ _ (norm_nonneg _) (hFG α) ht hp0 hp1.le (hPmaj α)
  have hS0 : 0 ≤ ∑ i ∈ I, c i := Finset.sum_nonneg fun i hi => hc i hi
  have hVd0 : 0 ≤ ∑ i ∈ I with φ i = 0, c i :=
    Finset.sum_nonneg fun i hi => hc i (Finset.mem_filter.mp hi).1
  have hQpos : ∀ q ∈ (Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b), 1 ≤ q := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hq
    omega
  have hQdiv : ∀ w : ℤ, w ≠ 0 → |(w : ℝ)| ≤ A * x →
      ((((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).filter
        (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td := by
    intro w hw hwle
    have hsub : ((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).filter (fun q : ℕ => (q : ℤ) ∣ w) ⊆
        (Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hcard : ((((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).filter
        (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤
        (((Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hdiv w hw hwle)
  have hA03r := hA03 ι I c φ (A * x) ((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)) β Td
    hc hφ hQpos hTd hQdiv
  have hsumq : (∑ q ∈ (Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b), (q : ℝ)) ≤ 2 * (D : ℝ) ^ 2 := by
    have hcardQ : (((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).card : ℝ) ≤ D := by
      have : ((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).card ≤ D := by
        calc _ ≤ (Ico D (2 * D)).card := Finset.card_filter_le _ _
          _ = D := by rw [Nat.card_Ico]; omega
      exact_mod_cast this
    calc (∑ q ∈ (Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b), (q : ℝ))
        ≤ ∑ _q ∈ (Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b), (2 * (D : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [Finset.mem_filter, Finset.mem_Ico] at hq
          exact_mod_cast hq.1.2.le
      _ = (((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).card : ℝ) * (2 * (D : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * (2 * (D : ℝ)) := mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ = 2 * (D : ℝ) ^ 2 := by ring
  have hsup : ((((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).sup id : ℕ) : ℝ) ≤ 2 * D := by
    have : ((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).sup id ≤ 2 * D :=
      Finset.sup_le fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hq
        simp only [id]
        omega
    exact_mod_cast this
  have hcp : ((((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).sup id : ℕ) : ℝ) * Td *
      (∑ i ∈ I, c i) ≤ 2 * (D : ℝ) * Td * A := by
    have h2 : ((((Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b)).sup id : ℕ) : ℝ) * Td ≤
        2 * (D : ℝ) * Td := mul_le_mul_of_nonneg_right hsup hTd
    exact mul_le_mul h2 hAs hS0 (mul_nonneg (by positivity) hTd)
  have hfin : ∑ q ∈ (Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b), ∑ h ∈ range q,
      ∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β)) ≤
      2 * (D : ℝ) ^ 2 * V + 2 * D * Td * A :=
    hA03r.trans (add_le_add (mul_le_mul hsumq hVd hVd0 (by positivity)) hcp)
  have hpow : 0 ≤ t ^ (1 - p) := Real.rpow_nonneg ht.le _
  have hti : 0 ≤ t⁻¹ ^ 3 := by positivity
  unfold KappaP.blockF
  calc ∑ d ∈ (Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b), ∑ h ∈ Palprimes.redRes d,
        ‖F ((h : ℝ) / d + β)‖
      ≤ ∑ d ∈ (Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b), ∑ h ∈ Palprimes.redRes d,
          (t ^ (1 - p) * (∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / d + β))) +
            t⁻¹ ^ 3 * ‖Gg X a ((b : ℝ) ^ e * ((h : ℝ) / d + β))‖ ^ 4) :=
        Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun h _ => hpt _
    _ = t ^ (1 - p) * (∑ d ∈ (Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b), ∑ h ∈ Palprimes.redRes d,
          ∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / d + β))) +
        t⁻¹ ^ 3 * (∑ d ∈ (Ico D (2 * D)).filter (fun d : ℕ => Nat.Coprime d b), ∑ h ∈ Palprimes.redRes d,
          ‖Gg X a ((b : ℝ) ^ e * ((h : ℝ) / d + β))‖ ^ 4) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ t ^ (1 - p) * (2 * (D : ℝ) ^ 2 * V + 2 * D * Td * A) +
        t⁻¹ ^ 3 * (16 * ((D : ℝ) ^ 2 + X) * E) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hpow) (mul_le_mul_of_nonneg_left ?_ hti)
        · refine (Finset.sum_le_sum fun d _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun h _ _ => hT0 _).trans hfin
        · exact (hA01 b e X D β a hb hD ha).trans (mul_le_mul_of_nonneg_left hE (by positivity))
