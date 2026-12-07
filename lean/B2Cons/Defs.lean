import B2Level.Statements
import Omega3.Statements
import Palprimes.E1.Main

/-!
# Definitions (frozen)

Section 1: the target statements, in elementary terms. Section 2: the notions used inside the proof.
`B2Level.xN N = 2^(2N+1)` and `B2Level.palSet N` (the binary palindromes with exactly `2N+1` digits coprime to 6) are those of
the library `B2Level`.
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.Omega

namespace B2Cons

open B2Level (xN palSet)

/-! ## 1. The targets -/

/-- `n` is a palindrome in base 2 (leading digit nonzero, as always with `Nat.digits`). -/
def BinPal (n : ℕ) : Prop := (Nat.digits 2 n).reverse = Nat.digits 2 n

instance : DecidablePred BinPal := fun n => by unfold BinPal; infer_instance

/-- The dichotomy: at most three prime factors, or exactly four (with multiplicity), all below `n^0.384`, and the product of any
two of them above `n^0.31`. -/
def Dich (n : ℕ) : Prop :=
  Nat.IsAtMostAlmostPrime 3 n ∨
    (Nat.IsAlmostPrime 4 n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) < (n : ℝ) ^ (48 / 125 : ℝ)) ∧
      ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 2 d → (n : ℝ) ^ (31 / 100 : ℝ) < (d : ℝ))

/-- **Squares.** The squares of the primes in `(x^c₀, x^0.314]` divide only `2^N x^(-η)` binary palindromes, counted over `p`. -/
def SquaresB2 : Prop :=
  ∀ c₀ : ℝ, 0 < c₀ → ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ p ∈ (Icc 1 ⌊xN N ^ (157 / 500 : ℝ)⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ c₀ < (p : ℝ)),
        (((palSet N).filter fun n => p ^ 2 ∣ n).card : ℝ) ≤ (2 : ℝ) ^ N * xN N ^ (-η)

open Classical in
/-- **Divisor form** (the strongest form): for large `N`, at least `c 2^N / N` binary palindromes with `2N+1` digits have every
divisor `d > 1` larger than `x^(0.314 (83 Ω(d) - 82)/85)`. -/
def DivisorsB2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ N / N ≤ (((palSet N).filter fun n =>
      ∀ d : ℕ, d ∣ n → 1 < d → xN N ^ (157 / 500 * ((83 * (Ω d : ℝ) - 82) / 85)) < (d : ℝ)).card : ℝ)

open Classical in
/-- **The dichotomy, counting form.** -/
def DichotomyCountB2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ N / N ≤ (((palSet N).filter fun n => Dich n ∧ ∀ p ∈ n.primeFactors, xN N ^ (1 / 300 : ℝ) < (p : ℝ)).card : ℝ)

/-- **The dichotomy.** -/
def DichotomyB2 : Prop :=
  {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧
    (Nat.IsAtMostAlmostPrime 3 n ∨
      (Nat.IsAlmostPrime 4 n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) < (n : ℝ) ^ (48 / 125 : ℝ)) ∧
        ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 2 d → (n : ℝ) ^ (31 / 100 : ℝ) < (d : ℝ)))}.Infinite

/-- `n` is a binary palindrome except for its lowest `f` bits: some palindrome `m` agrees with `n` in all other bits. -/
def PalExcept (f n : ℕ) : Prop := ∃ m : ℕ, BinPal m ∧ n / 2 ^ f = m / 2 ^ f

open Classical in
/-- **Almost palindromes, counting form**, `f = ⌊(2N+1)/50⌋` free low bits: at least `c 2^(N+f)/N` integers with `2N+1` bits. -/
def AlmostPalCountB2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ (N + (2 * N + 1) / 50) / N ≤
      (((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter fun n => Nat.IsAtMostAlmostPrime 3 n ∧
        (∀ p ∈ n.primeFactors, xN N ^ (1 / 250 : ℝ) < (p : ℝ)) ∧ PalExcept ((2 * N + 1) / 50) n).card : ℝ)

/-- **Almost palindromes**: infinitely many `n` with at most three prime factors that are binary palindromes except for the
lowest 2 % of their bits. -/
def AlmostPalB2 : Prop :=
  {n : ℕ | Nat.IsAtMostAlmostPrime 3 n ∧ ∃ m : ℕ, (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
    n / 2 ^ ((Nat.digits 2 n).length / 50) = m / 2 ^ ((Nat.digits 2 n).length / 50)}.Infinite

open Classical in
/-- **Ω ≤ 3 next to a palindrome**: a positive proportion of the `2^N` binary palindromes `m` with `2N+1` bits have an `n` with
at most three prime factors and `|n - m| < 2 m^(1/50)`. -/
def NearPalB2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    δ * (2 : ℝ) ^ N ≤ (((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter fun m => BinPal m ∧
      ∃ n : ℕ, Nat.IsAtMostAlmostPrime 3 n ∧ |(n : ℝ) - m| < 2 * (m : ℝ) ^ (1 / 50 : ℝ)).card : ℝ)

open Classical in
/-- **Ω ≤ 4 with large prime factors, counting form**: every prime factor at least `x^(1/8)`. -/
def Omega4CountB2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ N / N ≤ (((palSet N).filter fun n => Nat.IsAtMostAlmostPrime 4 n ∧
      ∀ p ∈ n.primeFactors, xN N ^ (1 / 8 : ℝ) ≤ (p : ℝ)).card : ℝ)

/-- **Ω ≤ 4 with large prime factors**: every prime factor above `n^(1/8)`. -/
def Omega4LargeFactorsB2 : Prop :=
  {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.IsAtMostAlmostPrime 4 n ∧
    ∀ p ∈ n.primeFactors, (n : ℝ) ^ (1 / 8 : ℝ) < (p : ℝ)}.Infinite

/-- The second dichotomy: at most three prime factors, or exactly four (with multiplicity), and among any three of them one is
above `n^0.28`. -/
def Dich2 (n : ℕ) : Prop :=
  Nat.IsAtMostAlmostPrime 3 n ∨
    (Nat.IsAlmostPrime 4 n ∧ ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 3 d → ∃ p ∈ d.primeFactors, (n : ℝ) ^ (7 / 25 : ℝ) < (p : ℝ))

open Classical in
/-- **The dichotomy with a large least prime factor, counting form** (`0.0785 = 0.314/4`). -/
def Dichotomy2CountB2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ N / N ≤ (((palSet N).filter fun n => Dich2 n ∧ ∀ p ∈ n.primeFactors, xN N ^ (157 / 2000 : ℝ) ≤ (p : ℝ)).card : ℝ)

/-- **The dichotomy with a large least prime factor**: every prime factor above `n^0.0785`. -/
def Dichotomy2B2 : Prop :=
  {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ (∀ p ∈ n.primeFactors, (n : ℝ) ^ (157 / 2000 : ℝ) < (p : ℝ)) ∧
    (Nat.IsAtMostAlmostPrime 3 n ∨
      (Nat.IsAlmostPrime 4 n ∧
        ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 3 d → ∃ p ∈ d.primeFactors, (n : ℝ) ^ (7 / 25 : ℝ) < (p : ℝ)))}.Infinite

/-! ## 2. Notions used inside the proof

A *weighted almost palindrome* has a symmetric core of `2n+1` bits and `m+2` bits on each side, so `2N+1` bits with `N = n+m+2`.
The low end is `1 + 2(a+b)`, the high end `2^(m+1) + a' + b'`, with `a, b, a', b' < 2^m`: the sums make the weight of an end the
Fejér (triangular) weight, whose transform is nonnegative. -/

/-- The index set: core digits (leading zeros allowed), `(a, b)`, `(a', b')`. -/
abbrev Idx (n m : ℕ) : Type := Palprimes.DigVec 2 n × (Fin (2 ^ m) × Fin (2 ^ m)) × (Fin (2 ^ m) × Fin (2 ^ m))

/-- The integer `1 + 2(a+b) + 2^(m+2)·core + 2^(2n+m+3)·(2^(m+1) + a' + b')`. -/
def apVal (n m : ℕ) (t : Idx n m) : ℕ :=
  1 + 2 * ((t.2.1.1 : ℕ) + (t.2.1.2 : ℕ)) + 2 ^ (m + 2) * Palprimes.palVal 2 n t.1 +
    2 ^ (2 * n + m + 3) * (2 ^ (m + 1) + ((t.2.2.1 : ℕ) + (t.2.2.2 : ℕ)))

/-- The number of indices whose value is divisible by `q` and not by 3. -/
def cnt {ι : Type} [Fintype ι] (v : ι → ℕ) (q : ℕ) : ℕ := (univ.filter fun t => q ∣ v t ∧ ¬ 3 ∣ v t).card

/-- The exponential sum `∑_t e(v(t) α)`. -/
noncomputable def expS {ι : Type} [Fintype ι] (v : ι → ℕ) (α : ℝ) : ℂ := ∑ t, Palprimes.ee ((v t : ℝ) * α)

/-- The normalised Fejér kernel `|∑_{a < 2^m} e(a y)|² / 4^m`, as a product. -/
noncomputable def fej (m : ℕ) (y : ℝ) : ℝ := ∏ i ∈ range m, Real.cos (Real.pi * (2 ^ i * y)) ^ 2

/-- The normalised transform: low end, high end, core. -/
noncomputable def GG (n m : ℕ) (α : ℝ) : ℝ :=
  fej m (2 * α) * fej m (2 ^ (2 * n + m + 3) * α) * Palprimes.Fprod 2 n (2 ^ (m + 2) * α)

/-- The frequencies of `GG` after expanding the ends: `σ = ((a, b), (a', b'))`, core frequency `W(u)`. -/
def freq (n m k : ℕ) (σ : (ℕ × ℕ) × (ℕ × ℕ)) (u : Fin k → ℤ) : ℤ :=
  2 * ((σ.1.1 : ℤ) - (σ.1.2 : ℤ)) + 2 ^ (m + 2) * B2Level.Wn n k u + 2 ^ (2 * n + m + 3) * ((σ.2.1 : ℤ) - (σ.2.2 : ℤ))

/-- The index set of `σ`. -/
def sig4 (m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (range (2 ^ m) ×ˢ range (2 ^ m)) ×ˢ (range (2 ^ m) ×ˢ range (2 ^ m))

/-- The primes in `[Q, 2Q)`. -/
def primesIn (Q : ℕ) : Finset ℕ := (Ico Q (2 * Q)).filter Nat.Prime

/-- The remainder sum of the linear sieve: the `q ≤ D` coprime to 6 with all prime factors below `w`. -/
noncomputable def rr (S : Finset ℕ) (X D w : ℝ) : ℝ :=
  open Classical in
  ∑ q ∈ (Icc 1 ⌊D⌋₊).filter (fun q => Nat.Coprime q 6 ∧ ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < w),
    |((S.filter fun n => q ∣ n).card : ℝ) - X / q|

/-- The elements of `S` without prime factors below `w`. -/
noncomputable def rough (S : Finset ℕ) (w : ℝ) : Finset ℕ :=
  open Classical in S.filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → w ≤ (p : ℝ)

/-- Rosser's sums `S^+` (`σ = true`) and `S^-` (`σ = false`) of level `D` over the primes below `w` (density `1/p`, `p ∤ 6`). -/
noncomputable def ros (σ : Bool) (D w : ℝ) : ℝ :=
  Palprimes.Greaves.Sg (Palprimes.MT.gB 2) σ D (Palprimes.Greaves.toDec (Palprimes.Greaves.primesBelow w))

/-- The primes in `[z, u)`. -/
noncomputable def primesZU (z u : ℝ) : Finset ℕ :=
  open Classical in (Palprimes.Greaves.primesBelow u).filter fun p : ℕ => z ≤ (p : ℝ)

/-- The length of the core for `f = ⌊(2N+1)/50⌋`. -/
def coreN (N : ℕ) : ℕ := N - (2 * N + 1) / 50

/-- The parameter `m = f - 2`. -/
def freeM (N : ℕ) : ℕ := (2 * N + 1) / 50 - 2

end B2Cons
