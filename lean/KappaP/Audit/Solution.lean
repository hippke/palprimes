import KappaP.Final

/-! Mathlib-only statements of T1, T2 and the counting forms, written by the auditor, proved from `KappaP.Final`. Definitions inlined. -/

/-- T1. -/
theorem audit_T1 (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (∀ i < 37 * (Nat.digits b n).length / 100,
        (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
      n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 2}.Infinite :=
  kappa_palindromes_37_50_omega_le_two b hb

/-- T1, counting form, with `Set.ncard` (no decidability instances in the statement). -/
theorem audit_T1_count (b : ℕ) (hb : 3 ≤ b) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ (37 * (2 * N + 1) / 100) * (b : ℝ) ^ (2 * N + 1 - 2 * (37 * (2 * N + 1) / 100)) /
        Real.log ((b : ℝ) ^ (2 * N + 1)) ≤
      ({n : ℕ | b ^ (2 * N) ≤ n ∧ n < b ^ (2 * N + 1) ∧
        (∀ i < 37 * (2 * N + 1) / 100, (Nat.digits b n).getD i 0 = (Nat.digits b n).getD (2 * N - i) 0) ∧
        Nat.Coprime n (b ^ 3 - b) ∧ ArithmeticFunction.cardFactors n ≤ 2 ∧
        ∀ p : ℕ, p.Prime → p ∣ n → ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 167) < (p : ℝ)}.ncard : ℝ) := by
  classical
  obtain ⟨c, hc, N₀, h⟩ := kappa_palindromes_37_50_omega_le_two_count b hb
  refine ⟨c, hc, N₀, fun N hN => ?_⟩
  have h1 := h N hN
  push_cast at h1
  refine h1.trans ?_
  norm_cast
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_lt_nat (b ^ (2 * N + 1))).subset fun n hn => hn.2.1)
  intro n hn
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hn
  have hL : (Nat.digits b n).length = 2 * N + 1 := by
    have u : (Nat.digits b n).length ≤ 2 * N + 1 := (Nat.digits_length_le_iff (by omega) n).2 h2
    have l : 2 * N < (Nat.digits b n).length := (Nat.lt_digits_length_iff (by omega) n).2 h1
    omega
  rw [hL] at h3
  refine ⟨h1, h2, fun i hi => by simpa using h3 i hi, h4, h5, fun p hp hd => ?_⟩
  have := h6 p (Nat.mem_primeFactors.2 ⟨hp, hd, by have := pow_pos (by omega : 0 < b) (2 * N); omega⟩)
  exact_mod_cast this

/-- T2. -/
theorem audit_T2 (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 2) ∧
      ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧ |(n : ℝ) - m| < (n : ℝ) ^ (13 / 100 : ℝ)}.Infinite :=
  near_palindromes_omega_le_two b hb

/-- T2, counting form: `f = ⌊13N/50⌋`. -/
theorem audit_T2_count (b : ℕ) (hb : 3 ≤ b) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ (N - 13 * N / 50) * (b : ℝ) ^ (2 * (13 * N / 50)) / Real.log ((b : ℝ) ^ (2 * N + 1)) ≤
      ({n : ℕ | b ^ (2 * N) ≤ n ∧ n < b ^ (2 * N + 1) ∧ ArithmeticFunction.cardFactors n ≤ 2 ∧
        (∀ p : ℕ, p.Prime → p ∣ n → ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 167) < (p : ℝ)) ∧
        ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧
          n / b ^ (13 * N / 50) = m / b ^ (13 * N / 50)}.ncard : ℝ) := by
  classical
  obtain ⟨c, hc, N₀, h⟩ := KappaP.many_nearPal_Omega_le_two b hb
  refine ⟨c, hc, N₀, fun N hN => ?_⟩
  have h1 := h N hN
  unfold KappaP.nN KappaP.fN KappaOmega2.xx at h1
  refine h1.trans ?_
  norm_cast
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_lt_nat (b ^ (2 * N + 1))).subset fun n hn => hn.2.1)
  intro n hn
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hn
  obtain ⟨⟨h1, h2⟩, h5, h6, m, hm, hnm⟩ := hn
  refine ⟨h1, h2, h5, fun p hp hd => ?_, m, hm, hnm⟩
  have := h6 p (Nat.mem_primeFactors.2 ⟨hp, hd, by have := pow_pos (by omega : 0 < b) (2 * N); omega⟩)
  exact_mod_cast this

/-- The published theorem with 7/10 (as in `kappa_palindromes_omega_le_two`), here from T1. -/
theorem audit_T1_implies_published (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (∀ i < 7 * (Nat.digits b n).length / 20,
        (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
      n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 2}.Infinite :=
  (audit_T1 b hb).mono (by
    rintro n ⟨h1, h2⟩
    exact ⟨fun i hi => h1 i (by omega), h2⟩)
