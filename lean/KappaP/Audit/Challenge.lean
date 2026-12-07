import Mathlib

/-! Mathlib-only statements of T1, T2 and the counting forms, written by the auditor. Challenge for `lake comparator`. Definitions inlined. -/

/-- T1. -/
theorem audit_T1 (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (∀ i < 37 * (Nat.digits b n).length / 100,
        (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
      n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 2}.Infinite := sorry

/-- T1, counting form, with `Set.ncard` (no decidability instances in the statement). -/
theorem audit_T1_count (b : ℕ) (hb : 3 ≤ b) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ (37 * (2 * N + 1) / 100) * (b : ℝ) ^ (2 * N + 1 - 2 * (37 * (2 * N + 1) / 100)) /
        Real.log ((b : ℝ) ^ (2 * N + 1)) ≤
      ({n : ℕ | b ^ (2 * N) ≤ n ∧ n < b ^ (2 * N + 1) ∧
        (∀ i < 37 * (2 * N + 1) / 100, (Nat.digits b n).getD i 0 = (Nat.digits b n).getD (2 * N - i) 0) ∧
        Nat.Coprime n (b ^ 3 - b) ∧ ArithmeticFunction.cardFactors n ≤ 2 ∧
        ∀ p : ℕ, p.Prime → p ∣ n → ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 167) < (p : ℝ)}.ncard : ℝ) := sorry

/-- T2. -/
theorem audit_T2 (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 2) ∧
      ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧ |(n : ℝ) - m| < (n : ℝ) ^ (13 / 100 : ℝ)}.Infinite := sorry

/-- T2, counting form: `f = ⌊13N/50⌋`. -/
theorem audit_T2_count (b : ℕ) (hb : 3 ≤ b) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ (N - 13 * N / 50) * (b : ℝ) ^ (2 * (13 * N / 50)) / Real.log ((b : ℝ) ^ (2 * N + 1)) ≤
      ({n : ℕ | b ^ (2 * N) ≤ n ∧ n < b ^ (2 * N + 1) ∧ ArithmeticFunction.cardFactors n ≤ 2 ∧
        (∀ p : ℕ, p.Prime → p ∣ n → ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 167) < (p : ℝ)) ∧
        ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧
          n / b ^ (13 * N / 50) = m / b ^ (13 * N / 50)}.ncard : ℝ) := sorry

/-- The published theorem with 7/10 (as in `kappa_palindromes_omega_le_two`), here from T1. -/
theorem audit_T1_implies_published (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (∀ i < 7 * (Nat.digits b n).length / 20,
        (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
      n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 2}.Infinite := sorry
