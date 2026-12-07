import B2Cons.Items.E01
import B2Cons.Items.E02
import B2Cons.Items.E03
import B2Cons.Items.E04
import B2Cons.Items.S01
import B2Cons.Items.S02
import B2Cons.Items.S03
import B2Cons.Items.R01
import B2Cons.Items.R02
import B2Cons.Items.R03
import B2Cons.Items.R04
import B2Cons.Items.P01
import B2Cons.Items.P02
import B2Cons.Items.P03
import B2Cons.Items.P04
import B2Cons.Items.F01
import B2Cons.Items.F02
import B2Cons.Items.F03
import B2Cons.Items.N01
import B2Cons.Items.N02
import B2Cons.Items.N03
import B2Cons.Items.N04
import B2Cons.Items.U01
import B2Cons.Items.W01
import B2Cons.Items.W02
import B2Cons.Items.W03
import B2Cons.Items.W04
import B2Cons.Items.W05
import B2Cons.Items.W06
import B2Cons.Items.W07
import B2Cons.Skeleton

/-! # The theorems (all items are imported) -/

namespace B2Cons

theorem allItems : AllItems :=
  ⟨itemE01, itemE02, itemE03, itemE04, itemS01, itemS02, itemS03, itemR01, itemR02, itemR03, itemR04, itemP01, itemP02, itemP03, itemP04,
   itemF01, itemF02, itemF03, itemN01, itemN02, itemN03, itemN04, itemU01, itemW01, itemW02, itemW03, itemW04, itemW05, itemW06, itemW07⟩

theorem targets : Targets := skeleton allItems

/-- **Squares of primes** up to `x^0.314` in the binary palindromes. -/
theorem main_squares : SquaresB2 := targets.squares

/-- **The divisor form** of the dichotomy. -/
theorem main_divisors : DivisorsB2 := targets.divisors

/-- **The dichotomy, counting form.** -/
theorem main_dichotomy_count : DichotomyCountB2 := targets.dichCount

/-- **The dichotomy**: infinitely many binary palindromes have at most three prime factors, or exactly four, all below `n^0.384`,
any two of them with product above `n^0.31`. -/
theorem main_dichotomy :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧
      (Nat.IsAtMostAlmostPrime 3 n ∨
        (Nat.IsAlmostPrime 4 n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) < (n : ℝ) ^ (48 / 125 : ℝ)) ∧
          ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 2 d → (n : ℝ) ^ (31 / 100 : ℝ) < (d : ℝ)))}.Infinite := targets.dich

/-- **The second dichotomy, counting form.** -/
theorem main_dichotomy2_count : Dichotomy2CountB2 := targets.dich2Count

/-- **The second dichotomy**: all prime factors above `n^0.0785`, and at most three of them, or exactly four and among any three
one above `n^0.28`. -/
theorem main_dichotomy2 : Dichotomy2B2 := targets.dich2

/-- **`Ω ≤ 4` with large prime factors, counting form.** -/
theorem main_omega4_count : Omega4CountB2 := targets.omega4Count

/-- **`Ω ≤ 4` with every prime factor above `n^(1/8)`.** -/
theorem main_omega4 :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.IsAtMostAlmostPrime 4 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ (1 / 8 : ℝ) < (p : ℝ)}.Infinite := targets.omega4

/-- **Almost palindromes, counting form.** -/
theorem main_almost_count : AlmostPalCountB2 := targets.almostCount

/-- **Almost palindromes**: infinitely many `n` with at most three prime factors whose binary expansion is a palindrome except for
the lowest 2 % of the bits. -/
theorem main_almost :
    {n : ℕ | Nat.IsAtMostAlmostPrime 3 n ∧ ∃ m : ℕ, (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
      n / 2 ^ ((Nat.digits 2 n).length / 50) = m / 2 ^ ((Nat.digits 2 n).length / 50)}.Infinite := targets.almost

/-- **`Ω ≤ 3` next to a positive proportion of the palindromes.** -/
theorem main_near : NearPalB2 := targets.near

end B2Cons
