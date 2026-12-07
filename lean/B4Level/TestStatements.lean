import B4Level.Skeleton

/-! # Tests of the statements (no item is used) -/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B4Level.Tests

open B4Level
open B3Block (box)

/-- `palSet` by enumeration. `101₄ = 17`, `131₄ = 29`, `323₄ = 59`; `111₄ = 21`, `121₄ = 25`, `303₄ = 51`, `313₄ = 55`,
`333₄ = 63` are divisible by 3 or 5. -/
example : palSet 0 = {1} := by decide +kernel
example : palSet 1 = {17, 29, 59} := by decide +kernel
example : palSet 2 = {257, 289, 341, 373, 409, 461, 493, 509, 787, 803, 839, 871, 887, 907, 923, 991, 1007} := by decide +kernel

/-- The condition at 2: for `N ≥ 1` the last (= first) digit is odd. -/
example : ∀ n ∈ palSet 2, n % 4 = 1 ∨ n % 4 = 3 := by decide +kernel

/-- The middle digit may be even or odd, unlike in base 3: `17` has middle digit 0, `29` has 3, `59` has 2. -/
example : ((palSet 1).image fun n => n / 4 % 4) = {0, 3, 2} := by decide +kernel

/-- The total weight depends on `N`: `3/10`, then `3/10·(1/5 + 1/5) + 1/5·3/10 = 9/50`, ... (limit 4/15). -/
example : wA 0 1 = 3 / 10 := by
  have h : palSet 0 = {1} := by decide +kernel
  norm_num [wA, h, palWeight, g4]
theorem wA_one_one : wA 1 1 = 9 / 50 := by
  have h : palSet 1 = {17, 29, 59} := by decide +kernel
  norm_num [wA, h, palWeight, g4, Finset.prod_range_succ]
example : wA 1 29 = 3 / 50 := by
  have h : palSet 1 = {17, 29, 59} := by decide +kernel
  norm_num [wA, h, palWeight, g4, Finset.prod_range_succ]

/-- The point mass is a block of rate 0, so `BlockHyp` is satisfiable. -/
theorem blockHyp_zero (H K : ℕ) (p : ℝ) (hp : 0 ≤ p) : BlockHyp p H K 0 := by
  have h0 : (0 : Fin K → ℤ) ∈ box H K := by simp [B3Block.box]
  refine ⟨fun v => if v = 0 then 1 else 0, ⟨fun v => ?_, fun v hv => ?_, ?_, fun v => ?_⟩, fun y => ?_, by simp⟩
  · split_ifs <;> norm_num
  · have : v ≠ 0 := by rintro rfl; exact hv h0
    simp [this]
  · simp [h0]
  · simp
  · have e : ∑ v ∈ box H K, (if v = 0 then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * ∑ k, (v k : ℝ) * y k) = 1 := by
      rw [Finset.sum_eq_single 0] <;> simp +contextual [h0]
    rw [e]
    refine Finset.prod_le_one₀ (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) fun j _ => ?_
    refine Real.rpow_le_one (norm_nonneg _) ?_ hp
    unfold Omega3.Gg
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, Palprimes.norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num [Finset.sum_range_succ, g4]

/-- `K = 0` must be excluded (the rate would be meaningless): there the hypothesis holds for every rate. -/
theorem blockHyp_K0 (H : ℕ) (p ρ : ℝ) (hp : 0 ≤ p) : BlockHyp p H 0 ρ := by
  obtain ⟨μ, hμ, hm, h0⟩ := blockHyp_zero H 0 p hp
  exact ⟨μ, hμ, hm, by simpa using h0⟩

/-- The bound 12 in `NoCarry` is sharp: in the box 13 there is a relation, at `N = 4`. -/
example : ∑ k : Fin 4, (![-4, 13, 13, -4] : Fin 4 → ℤ) k * palC 4 k = 0 := by
  simp [palC, Fin.sum_univ_succ]

/-- The palindrome condition is Mathlib's `List.Palindrome` and the project's `IsPalindrome`. -/
example (n : ℕ) : (Nat.digits 4 n).reverse = Nat.digits 4 n ↔ (Nat.digits 4 n).Palindrome :=
  ⟨List.Palindrome.of_reverse_eq, List.Palindrome.reverse_eq⟩
example (n : ℕ) : (Nat.digits 4 n).reverse = Nat.digits 4 n ↔ Palprimes.IsPalindrome 4 n := Iff.rfl

/-- `palSet` is the project's `piStar 4 N`. -/
theorem palSet_eq (N : ℕ) : palSet N = Palprimes.piStar 4 N := rfl

/-- `n / 4^k % 4` is the digit of Mathlib's `Nat.digits`. -/
example (n k : ℕ) : n / 4 ^ k % 4 = (Nat.digits 4 n).getD k 0 := (Nat.getD_digits n k (by norm_num)).symm

/-- The final set is not empty: 17 = 101₄. -/
example : (Nat.digits 4 17).reverse = Nat.digits 4 17 ∧ Nat.IsAtMostAlmostPrime 3 17 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [ArithmeticFunction.cardFactors_apply_prime (by norm_num)]; norm_num

/-- The exponents of the sieve, and that the block's rate covers them. -/
example : Omega3.thS * Omega3.mm = 1 / 250 ∧ Omega3.thS * Omega3.UU = 83 / 250 ∧ 2 * Omega3.thS < 687 / 1000 := by
  norm_num [Omega3.thS, Omega3.mm, Omega3.UU]

/-- The fourth moment of the weights is 939/5000 = 0.1878 (G01 needs at most `4^(-6/5) = 0.1895`). -/
example : Omega3.mw4 4 g4 = 939 / 5000 := by
  norm_num [Omega3.mw4, g4, Finset.sum_range_succ]

end B4Level.Tests
