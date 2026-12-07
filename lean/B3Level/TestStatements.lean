import B3Level.Skeleton

/-! # Tests of the statements (no item is used) -/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B3Level.Tests

open B3Block B3Level

/-- `palSet` by enumeration: 111, 212 (odd middle digit 1, outer digit not 0): `n = 13, 23`; and for 5 digits six numbers. -/
example : palSet 0 = {1} := by decide +kernel
example : palSet 1 = {13, 23} := by decide +kernel
example : palSet 2 = {91, 121, 151, 173, 203, 233} := by decide +kernel

/-- The weights: `111₃ = 13` has outer digit 1 and middle digit 1, `212₃ = 23` has outer digit 2 and middle digit 1. -/
example : palWeight 1 13 = 2 / 5 * (2 / 5) := by norm_num [palWeight, g3, Finset.prod_range_succ]
example : palWeight 1 23 = 3 / 10 * (2 / 5) := by norm_num [palWeight, g3, Finset.prod_range_succ]

/-- `X = 7/25` for `N = 1` (D02 at `N = 1`, through the elementary definition), and `A_13`. -/
theorem wA_one_one : wA 1 1 = 7 / 25 := by
  have h : palSet 1 = {13, 23} := by decide +kernel
  norm_num [wA, h, palWeight, g3, Finset.prod_range_succ]
example : wA 1 13 = 4 / 25 := by
  have h : palSet 1 = {13, 23} := by decide +kernel
  norm_num [wA, h, palWeight, g3, Finset.prod_range_succ]

/-- At `N = 0` the total weight is `2/5`, not `7/25`: the condition `1 ≤ N` in D02 is needed (and D01 fails as well). -/
example : wA 0 1 = 2 / 5 := by
  have h : palSet 0 = {1} := by decide +kernel
  norm_num [wA, h, palWeight, g3]

/-- `BlockHyp` is satisfiable for every `H, K` at rate 0: the point mass. -/
theorem blockHyp_zero (H K : ℕ) : BlockHyp H K 0 := by
  have h0 : (0 : Fin K → ℤ) ∈ B3Block.box H K := by simp [B3Block.box]
  refine ⟨fun v => if v = 0 then 1 else 0, ⟨fun v => ?_, fun v hv => ?_, ?_, fun v => ?_, fun x => ?_⟩, fun N M _ => ?_⟩
  · split_ifs <;> norm_num
  · have : v ≠ 0 := by rintro rfl; exact hv h0
    simp [this]
  · simp [h0]
  · simp
  · have e : ∑ v ∈ box H K, (if v = 0 then (1 : ℝ) else 0) * Real.cos (∑ j, (v j : ℝ) * x j) = 1 := by
      rw [Finset.sum_eq_single 0] <;> simp +contextual [h0]
    rw [e]
    refine Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => ?_
    unfold digitF
    rw [abs_le]
    constructor <;> nlinarith [Real.neg_one_le_cos (x j), Real.cos_le_one (x j)]
  · simp only [neg_zero, zero_mul, Real.rpow_zero]
    unfold carryNu
    calc _ ≤ ∑ u ∈ (Fintype.piFinset fun _ : Fin M => box H K), ∏ m, (if u m = 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun u _ _ => Finset.prod_nonneg fun m _ => by split_ifs <;> norm_num)
      _ = ∏ _m : Fin M, ∑ v ∈ box H K, (if v = 0 then (1 : ℝ) else 0) :=
          (Finset.prod_univ_sum (fun _ : Fin M => box H K) (fun _ v => if v = 0 then (1 : ℝ) else 0)).symm
      _ ≤ 1 := by simp [h0]

/-- `K = 0` must be excluded: there the hypothesis holds for every rate. -/
theorem blockHyp_K0 (H : ℕ) (ρ : ℝ) : BlockHyp H 0 ρ := by
  obtain ⟨μ, hμ, h⟩ := blockHyp_zero H 0
  refine ⟨μ, hμ, fun N M hM => ?_⟩
  simpa using h N M hM

/-- The hypothesis is monotone in the rate (so the targets ask for the infimum of what they need). -/
theorem blockHyp_mono (H K : ℕ) (ρ ρ' : ℝ) (h : ρ' ≤ ρ) (hB : BlockHyp H K ρ) : BlockHyp H K ρ' := by
  obtain ⟨μ, hμ, hν⟩ := hB
  refine ⟨μ, hμ, fun N M hM => (hν N M hM).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  have : (0 : ℝ) ≤ (K : ℝ) * (M : ℝ) := by positivity
  nlinarith

/-- The form of `B3Block.main` is `BlockHyp 8 K 0.6739` for every admissible `K`, syntactically. -/
example (K : ℕ) (h : ∃ μ : (Fin K → ℤ) → ℝ, IsBlock digitF 8 K μ ∧
    ∀ N M : ℕ, M * K ≤ N → carryNu 8 K μ N M ≤ (3 : ℝ) ^ (-(6739 / 10000 : ℝ) * ((K : ℝ) * (M : ℝ)))) :
    BlockHyp 8 K (6739 / 10000) := h

/-- The palindrome condition is Mathlib's `List.Palindrome` and the project's `IsPalindrome`. -/
example (n : ℕ) : (Nat.digits 3 n).reverse = Nat.digits 3 n ↔ (Nat.digits 3 n).Palindrome :=
  ⟨List.Palindrome.of_reverse_eq, List.Palindrome.reverse_eq⟩
example (n : ℕ) : (Nat.digits 3 n).reverse = Nat.digits 3 n ↔ Palprimes.IsPalindrome 3 n := Iff.rfl

/-- `palSet` is the project's `piStar 3 N`. -/
theorem palSet_eq (N : ℕ) : palSet N = Palprimes.piStar 3 N := by
  unfold palSet Palprimes.piStar
  refine Finset.filter_congr fun n _ => and_congr Iff.rfl (coprime24 n).symm

/-- `n / 3^k % 3` is the digit of Mathlib's `Nat.digits`. -/
example (n k : ℕ) : n / 3 ^ k % 3 = (Nat.digits 3 n).getD k 0 := (Nat.getD_digits n k (by norm_num)).symm

/-- `Ω ≤ 3` with 13 = 111₃ (the conclusion is about a set that is not empty). -/
example : (Nat.digits 3 13).reverse = Nat.digits 3 13 ∧ Nat.IsAtMostAlmostPrime 3 13 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [ArithmeticFunction.cardFactors_apply_prime (by norm_num)]; norm_num

/-- The exponents of the sieve: `y = x^(17/50)`, squares of primes in `(y^(1/85), y^(83/85)] = (x^(1/250), x^(83/250)]`. -/
example : Omega3.thS * Omega3.mm = 1 / 250 ∧ Omega3.thS * Omega3.UU = 83 / 250 := by
  norm_num [Omega3.thS, Omega3.mm, Omega3.UU]

/-- The fourth moment of the weights is 247/1000 (G01 needs at most `3^(-5/4) = 0.2533`). -/
example : Omega3.mw4 3 g3 = 247 / 1000 := by
  norm_num [Omega3.mw4, g3, Finset.sum_range_succ]

end B3Level.Tests
