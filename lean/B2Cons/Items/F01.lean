import B2Cons.Statements

open Finset in
theorem B2Cons.itemF01 : B2Cons.ItemF01 := by
  intro κ hκ
  obtain ⟨C, hC⟩ := Palprimes.three_pow_omega_le_rpow κ hκ
  have hC0 : 0 ≤ C := by
    have := hC 1 le_rfl
    simp [ArithmeticFunction.cardDistinctFactors_one] at this
    linarith
  refine ⟨C, hC0, ?_⟩
  intro g D D1 E hg hE hblock
  set A := ((Icc 2 D).filter (fun q => Nat.Coprime q 6)).filter (fun q => D1 < q) with hA
  have memA : ∀ q, q ∈ A ↔ (2 ≤ q ∧ q ≤ D) ∧ Nat.Coprime q 6 ∧ D1 < q := by
    intro q
    rw [hA]
    simp only [mem_filter, mem_Icc]
    tauto
  have hmaps : ∀ q ∈ A, Nat.log 2 q ∈ range (Nat.log 2 D + 1) := by
    intro q hq
    obtain ⟨⟨hq2, hqD⟩, _, _⟩ := (memA q).1 hq
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right hqD
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hK : 0 ≤ C * (D : ℝ) ^ κ := mul_nonneg hC0 (by positivity)
  have fibre : ∀ i : ℕ, ∑ q ∈ A.filter (fun q => Nat.log 2 q = i),
      (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q * g q ≤ C * (D : ℝ) ^ κ * E := by
    intro i
    by_cases hne : (A.filter (fun q => Nat.log 2 q = i)).Nonempty
    · obtain ⟨q0, hq0⟩ := hne
      rw [mem_filter] at hq0
      obtain ⟨hq0A, hlog0⟩ := hq0
      obtain ⟨⟨hq02, hq0D⟩, _, hD1q0⟩ := (memA q0).1 hq0A
      have hpow : 2 ^ i ≤ q0 := by
        have := Nat.pow_log_le_self 2 (by omega : q0 ≠ 0)
        rwa [hlog0] at this
      have hlt : q0 < 2 ^ (i + 1) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q0
        rw [hlog0] at this
        exact this
      have hi1 : D1 < 2 ^ (i + 1) := by omega
      have hi2 : 2 ^ i ≤ D := by omega
      have hw : ∀ q ∈ A.filter (fun q => Nat.log 2 q = i),
          (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q ≤ C * (D : ℝ) ^ κ / 2 ^ i := by
        intro q hq
        rw [mem_filter] at hq
        obtain ⟨⟨hq2, hqD⟩, _, _⟩ := (memA q).1 hq.1
        have hlog := hq.2
        have hqi : (2 : ℝ) ^ i ≤ q := by
          have : 2 ^ i ≤ q := by
            have := Nat.pow_log_le_self 2 (by omega : q ≠ 0)
            rwa [hlog] at this
          exact_mod_cast this
        have hqpos : (0 : ℝ) < q := by
          have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
          linarith
        have h3 := hC q (by omega)
        have hqD' : (q : ℝ) ^ κ ≤ (D : ℝ) ^ κ :=
          Real.rpow_le_rpow hqpos.le (by exact_mod_cast hqD) hκ.le
        have hpos : (0 : ℝ) < 2 ^ i := by positivity
        calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q
            ≤ (C * (q : ℝ) ^ κ) / q := div_le_div_of_nonneg_right h3 hqpos.le
          _ ≤ C * (D : ℝ) ^ κ / 2 ^ i :=
            div_le_div₀ (mul_nonneg hC0 (by positivity)) (mul_le_mul_of_nonneg_left hqD' hC0) hpos hqi
      have hsub : A.filter (fun q => Nat.log 2 q = i) ⊆
          (Ico (2 ^ i) (2 ^ (i + 1))).filter (fun q => Nat.Coprime q 6) := by
        intro q hq
        rw [mem_filter] at hq
        obtain ⟨⟨hq2, hqD⟩, hcop, _⟩ := (memA q).1 hq.1
        have hlog := hq.2
        have h1 : 2 ^ i ≤ q := by
          have := Nat.pow_log_le_self 2 (by omega : q ≠ 0)
          rwa [hlog] at this
        have h2 : q < 2 ^ (i + 1) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
          rw [hlog] at this
          exact this
        rw [mem_filter, mem_Ico]
        exact ⟨⟨h1, h2⟩, hcop⟩
      calc ∑ q ∈ A.filter (fun q => Nat.log 2 q = i), (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q * g q
          ≤ ∑ q ∈ A.filter (fun q => Nat.log 2 q = i), (C * (D : ℝ) ^ κ / 2 ^ i) * g q :=
            Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_right (hw q hq) (hg q))
        _ = (C * (D : ℝ) ^ κ / 2 ^ i) * ∑ q ∈ A.filter (fun q => Nat.log 2 q = i), g q := by
            rw [Finset.mul_sum]
        _ ≤ (C * (D : ℝ) ^ κ / 2 ^ i) * ∑ q ∈ (Ico (2 ^ i) (2 ^ (i + 1))).filter (fun q => Nat.Coprime q 6), g q :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hg q))
              (div_nonneg hK (by positivity))
        _ ≤ (C * (D : ℝ) ^ κ / 2 ^ i) * (2 ^ i * E) :=
            mul_le_mul_of_nonneg_left (hblock i hi1 hi2) (div_nonneg hK (by positivity))
        _ = C * (D : ℝ) ^ κ * E := by
            field_simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      exact mul_nonneg hK hE
  calc _ ≤ ∑ _i ∈ range (Nat.log 2 D + 1), C * (D : ℝ) ^ κ * E :=
        Finset.sum_le_sum (fun i _ => fibre i)
    _ = C * ((Nat.log 2 D : ℝ) + 1) * (D : ℝ) ^ κ * E := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
