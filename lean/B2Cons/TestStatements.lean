import B2Cons.Skeleton

/-! # Small tests of the definitions and of the target statements (no item is used) -/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.Omega

namespace B2Cons

open B2Level (xN palSet)

/-! ## Palindromes and almost palindromes -/

example : (range 34).filter BinPal = {0, 1, 3, 5, 7, 9, 15, 17, 21, 27, 31, 33} := by decide +kernel

/-- The palindromes with 5 bits: 10001, 10101, 11011, 11111; there are `2^N` of them with `2N+1` bits. -/
example : (Ico (2 ^ 4) (2 ^ 5)).filter BinPal = {17, 21, 27, 31} := by decide +kernel
example : ∀ N ∈ range 5, ((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter BinPal).card = 2 ^ N := by decide +kernel

/-- 10010 = 18 agrees with the palindrome 10001 = 17 except in the lowest 2 bits; 10100 = 20 agrees with 10101. -/
example : PalExcept 2 18 := ⟨17, by decide, by decide⟩
example : PalExcept 1 20 := ⟨21, by decide, by decide⟩

/-- `f = 0` is the palindrome property itself. -/
example (n : ℕ) : PalExcept 0 n ↔ BinPal n := by
  unfold PalExcept
  simp only [pow_zero, Nat.div_one]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨n, h, rfl⟩⟩

/-- `PalExcept` is not vacuous: 10110 = 22 is not a palindrome up to its lowest bit. -/
example : ¬ PalExcept 1 22 := by
  rintro ⟨m, hm, h⟩
  have h1 : m = 22 ∨ m = 23 := by omega
  rcases h1 with rfl | rfl <;> revert hm <;> decide

/-- With fewer than 50 bits the number of free bits is 0. -/
example : ∀ n < 1000, (Nat.digits 2 n).length / 50 = 0 := by decide +kernel

/-! ## The weighted almost palindromes: `n = m = 1`, 9 bits -/

example : (univ : Finset (Idx 1 1)).card = 64 := by decide +kernel
example : (univ.image (apVal 1 1)).card = 36 := by decide +kernel
example : ∀ t : Idx 1 1, 2 ^ 8 ≤ apVal 1 1 t ∧ apVal 1 1 t < 2 ^ 9 ∧ ¬ 2 ∣ apVal 1 1 t := by decide +kernel
example : ∀ t : Idx 1 1, ∃ w ∈ (Ico (2 ^ 8) (2 ^ 9)).filter BinPal, apVal 1 1 t / 2 ^ 3 = w / 2 ^ 3 := by decide +kernel
example : ∀ t : Idx 1 1, (univ.filter fun t' : Idx 1 1 => apVal 1 1 t' = apVal 1 1 t).card ≤ 4 := by decide +kernel
example : cnt (apVal 1 1) 1 = 42 := by decide +kernel

/-! ## The dichotomy -/

/-- A prime satisfies it; so does a product of three primes. -/
example : Dich 2 := Or.inl (by decide +kernel)
example : Dich 30 := Or.inl (by decide +kernel)

/-- Negative control: `8 p` with a prime `p > 8` has four prime factors, and `p` is above `(8p)^0.384`. -/
example (p : ℕ) (hp : p.Prime) (h2 : 8 < p) : ¬ Dich (8 * p) := by
  have hΩ : Ω (8 * p) = 4 := by
    rw [ArithmeticFunction.cardFactors_mul (by norm_num) hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp,
      show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
  rintro (⟨-, h⟩ | ⟨-, h, -⟩)
  · rw [hΩ] at h; omega
  · have h1 := h p (Nat.mem_primeFactors.2 ⟨hp, Dvd.intro_left 8 rfl, by have := hp.pos; omega⟩)
    have hp8 : (8 : ℝ) < p := by exact_mod_cast h2
    have h3 : ((8 * p : ℕ) : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by
      push_cast; rw [Real.rpow_two]; nlinarith
    have h4 : ((8 * p : ℕ) : ℝ) ^ (48 / 125 : ℝ) ≤ ((p : ℝ) ^ (2 : ℝ)) ^ (48 / 125 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by norm_num)
    rw [← Real.rpow_mul (by linarith)] at h4
    have h5 : (p : ℝ) ^ ((2 : ℝ) * (48 / 125)) ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h5
    linarith

/-- The targets imply the old theorem `Ω ≤ 4` in base 2. -/
example (h : DichotomyB2) : {n : ℕ | Palprimes.IsPalindrome 2 n ∧ Nat.IsAtMostAlmostPrime 4 n}.Infinite := by
  refine h.mono ?_
  rintro n ⟨h1, h2 | ⟨⟨h2, h3⟩, -⟩⟩
  · exact ⟨h1, h2.1, h2.2.trans (by norm_num)⟩
  · exact ⟨h1, h2, h3.le⟩

/-- `Omega4LargeFactorsB2` contains `Palprimes.MT.infinite_palindromes_Omega_le_four_large_factors` at `b = 2`. -/
example (h : Omega4LargeFactorsB2) : {n : ℕ | Palprimes.IsPalindrome 2 n ∧ Nat.IsAtMostAlmostPrime 4 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((163 : ℝ) / 5000) < (p : ℝ)}.Infinite := by
  refine h.mono ?_
  rintro n ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun p hp => lt_of_le_of_lt ?_ (h3 p hp)⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2.1
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

/-- A prime near a palindrome is allowed in `NearPalB2` (`n = m` too, if `Ω(m) ≤ 3`), and `2 m^(1/50)` is the whole tolerance. -/
example : |((19 : ℕ) : ℝ) - (17 : ℕ)| < 2 * ((17 : ℕ) : ℝ) ^ (1 / 50 : ℝ) := by
  have : (1 : ℝ) < ((17 : ℕ) : ℝ) ^ (1 / 50 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  rw [abs_lt]; push_cast at this ⊢
  constructor <;> linarith

/-! ## Items -/

example : fej 0 (1 / 3) = 1 := fej_zero _
example (n : ℕ) (α : ℝ) : GG n 0 α = Palprimes.Fprod 2 n (2 ^ 2 * α) := GG_zero n α
example : primesIn 8 = {11, 13} := by decide +kernel
example : coreN 2000 = 1920 ∧ freeM 2000 = 78 := by decide +kernel

end B2Cons

