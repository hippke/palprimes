import B2Cons.Defs

/-!
# The frozen statements: one `def ItemX : Prop` per item

Item `X` is proved in `B2Cons/Items/X.lean` as `theorem B2Cons.itemX : B2Cons.ItemX`. Nothing here is assumed. Where an item needs
another item (or an item of `B2Level`, `Omega3`, all proved), that statement occurs as an explicit hypothesis and the skeleton
supplies it. The targets are in `Defs.lean`.
-/

set_option linter.style.longLine false

open Finset

namespace B2Cons

open B2Level (xN palSet kap0 Wn ang nuW)

/-! ## E. Exponential sums -/

/-- E01. The exponential sum of the weighted almost palindromes. -/
def ItemE01 : Prop :=
  ∀ (n m : ℕ) (α : ℝ), 1 ≤ n → ‖expS (apVal n m) α‖ ≤ (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ m) ^ 4 * GG n m α

/-- E02. The remainder `A_q - A_1/q` for a family of integers, counted under the condition `3 ∤ v(t)`. -/
def ItemE02 : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → ℕ) (q : ℕ), 1 ≤ q → Nat.Coprime q 3 →
    |(cnt v q : ℝ) - (cnt v 1 : ℝ) / q| ≤
      (q : ℝ)⁻¹ * ∑ r ∈ ({1, 3} : Finset ℕ), ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 q, ‖expS v ((h1 : ℝ) / r + (h2 : ℝ) / q)‖

/-- E03. Upper bound for the number of multiples of `q`. -/
def ItemE03 : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → ℕ) (q : ℕ), 1 ≤ q →
    ((univ.filter fun t => q ∣ v t).card : ℝ) ≤ (q : ℝ)⁻¹ * ∑ h ∈ range q, ‖expS v ((h : ℝ) / q)‖

/-- E04. The same for binary palindromes. -/
def ItemE04 : Prop :=
  ∀ N q : ℕ, 1 ≤ N → 1 ≤ q →
    (((palSet N).filter fun n => q ∣ n).card : ℝ) ≤
      (2 : ℝ) ^ (N + 1) * ((q : ℝ)⁻¹ * ∑ h ∈ range q, Palprimes.Fprod 2 N ((h : ℝ) / q))

/-! ## S. The set of almost palindromes -/

/-- S01. The values have `2N+1` bits (`N = n+m+2`), are odd, and are palindromes except for the lowest `m+2` bits. -/
def ItemS01 : Prop :=
  ∀ (n m : ℕ) (t : Idx n m),
    2 ^ (2 * (n + m + 2)) ≤ apVal n m t ∧ apVal n m t < 2 ^ (2 * (n + m + 2) + 1) ∧ ¬ 2 ∣ apVal n m t ∧
      ∃ w : ℕ, BinPal w ∧ 2 ^ (2 * (n + m + 2)) ≤ w ∧ w < 2 ^ (2 * (n + m + 2) + 1) ∧
        apVal n m t / 2 ^ (m + 2) = w / 2 ^ (m + 2)

/-- S02. Every value is taken at most `4^m` times. -/
def ItemS02 : Prop := ∀ n m x : ℕ, (univ.filter fun t : Idx n m => apVal n m t = x).card ≤ (2 ^ m) ^ 2

/-- S03. At least half of the indices have a value not divisible by 3. -/
def ItemS03 : Prop := ∀ n m : ℕ, 1 ≤ m → 2 ^ (n + 1) * (2 ^ m) ^ 4 ≤ 2 * cnt (apVal n m) 1

/-! ## R. Small points: the transform of the law "ends times core" -/

/-- R01. The frequencies of the two ends and of the core do not interact (r2c Lemma 1): the core leaves its 6 outermost
positions unused. -/
def ItemR01 : Prop :=
  ∀ (n m k : ℕ) (u : Fin k → ℤ) (s s' : ℤ), k + 6 ≤ n → u ∈ B3Block.box 10 k → |s| < 2 ^ m → |s'| < 2 ^ m →
    2 * s + 2 ^ (m + 2) * Wn n k u + 2 ^ (2 * n + m + 3) * s' = 0 → s = 0 ∧ s' = 0 ∧ Wn n k u = 0

/-- R02. The Fejér kernel as a double cosine sum. -/
def ItemR02 : Prop :=
  ∀ (m : ℕ) (y : ℝ), fej m y =
    ((4 : ℝ) ^ m)⁻¹ * ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y)

/-- R04. The product of the two ends and of a transform, as one cosine sum. -/
def ItemR04 : Prop :=
  ItemR02 → ∀ (n m k : ℕ) (μ : (Fin k → ℤ) → ℝ) (T : (Fin k → ℝ) → ℝ), B3Block.IsPair 10 k μ T → ∀ α : ℝ,
    fej m (2 * α) * fej m (2 ^ (2 * n + m + 3) * α) * T (ang n k (2 ^ (m + 2) * α)) =
      ((16 : ℝ) ^ m)⁻¹ * ∑ σ ∈ sig4 m, ∑ u ∈ B3Block.box 10 k, μ u * Real.cos (2 * Real.pi * (freq n m k σ u : ℝ) * α)

/-- R03. The sum over all fractions with denominators in a set (twin of `B2Level.ItemF03`): the diagonal gains `2^(-m)` at each
end. -/
def ItemR03 : Prop :=
  B2Level.ItemF01 → B2Level.ItemF02 → ItemR01 → ItemR02 → ItemR04 →
    ∀ (n m k : ℕ) (μ : (Fin k → ℤ) → ℝ) (T : (Fin k → ℝ) → ℝ), k + 6 ≤ n → B3Block.IsPair 10 k μ T →
    ∀ (Qs : Finset ℕ) (β Td : ℝ), (∀ q ∈ Qs, 1 ≤ q) → 0 ≤ Td →
    (∀ w : ℤ, w ≠ 0 → |w| ≤ 10 * 2 ^ (2 * (n + m + 2) + 1) → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    ∑ q ∈ Qs, ∑ h ∈ range q, fej m (2 * ((h : ℝ) / q + β)) * fej m (2 ^ (2 * n + m + 3) * ((h : ℝ) / q + β)) *
        T (ang n k (2 ^ (m + 2) * ((h : ℝ) / q + β))) ≤
      (∑ q ∈ Qs, (q : ℝ)) * (((2 : ℝ) ^ m)⁻¹ ^ 2 * nuW 10 n k μ) + ((Qs.sup id : ℕ) : ℝ) * Td

/-! ## P. Large points, and passing between lengths -/

/-- P01. Multiplication by a power of 2 permutes the fractions with odd denominator `q`. -/
def ItemP01 : Prop :=
  ∀ (q f : ℕ) (β : ℝ) (G : ℝ → ℝ), 1 ≤ q → Nat.Coprime q 2 → (∀ x, G (x + 1) = G x) →
    ∑ h ∈ Palprimes.redRes q, G (2 ^ f * ((h : ℝ) / q + β)) = ∑ h ∈ Palprimes.redRes q, G ((h : ℝ) / q + 2 ^ f * β) ∧
    ∑ h ∈ range q, G (2 ^ f * ((h : ℝ) / q + β)) = ∑ h ∈ range q, G ((h : ℝ) / q + 2 ^ f * β)

/-- P02. Parseval modulo `p²` for the `j` innermost positions (`Omega3` item Q03 with the weights `1/2, 1/2`). -/
def ItemP02 : Prop :=
  Omega3.ItemQ03 → ∀ (n j p : ℕ) (β : ℝ), 1 ≤ j → j < n → p.Prime → p ≠ 2 → 2 ^ (2 * j + 2) ≤ p ^ 2 →
    ∑ h ∈ range (p ^ 2), Palprimes.piK 2 n (Ico (n - j) n) ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ) + β) ^ 2 =
      (p : ℝ) ^ 2 * (3 / 8 : ℝ) ^ j

/-- P03. Period 1. -/
def ItemP03 : Prop :=
  ∀ (N : ℕ) (K : Finset ℕ) (α : ℝ), Palprimes.Fprod 2 N (α + 1) = Palprimes.Fprod 2 N α ∧
    Palprimes.piK 2 N K (α + 1) = Palprimes.piK 2 N K α

/-- P04. The innermost positions of a palindrome form a shorter palindrome. -/
def ItemP04 : Prop :=
  ∀ (n n' : ℕ) (α : ℝ), n' ≤ n → Palprimes.Fprod 2 n α ≤ Palprimes.Fprod 2 n' (2 ^ (n - n') * α)

/-! ## F. From dyadic blocks of moduli to the level -/

/-- F01. The Farey total above `D₁` with weights `3^ω/q`, from bounds for dyadic blocks. -/
def ItemF01 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℕ → ℝ) (D D1 : ℕ) (E : ℝ), (∀ q, 0 ≤ g q) → 0 ≤ E →
    (∀ i : ℕ, D1 < 2 ^ (i + 1) → 2 ^ i ≤ D →
      ∑ q ∈ (Ico (2 ^ i) (2 ^ (i + 1))).filter (fun q => Nat.Coprime q 6), g q ≤ 2 ^ i * E) →
    ∑ q ∈ ((Icc 2 D).filter (fun q => Nat.Coprime q 6)).filter (fun q => D1 < q),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q * g q ≤
      C * ((Nat.log 2 D : ℝ) + 1) * (D : ℝ) ^ κ * E

/-- F02. The Farey total of the palindromes up to `x^0.24` saves every power of `log x`. -/
def ItemF02 : Prop :=
  ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : ℕ, (D : ℝ) ≤ ((2 : ℝ) ^ (2 * n + 1)) ^ (6 / 25 : ℝ) → ∀ k : ℤ,
    ∑ q ∈ (Icc 2 D).filter (fun q => Nat.Coprime q 6),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h ∈ Palprimes.redRes q, Palprimes.Fprod 2 n ((h : ℝ) / q + (k : ℝ) / 6) ≤ 1 / ((n : ℝ) + 1) ^ A

/-- F03. All losses of the level together. -/
def ItemF03 : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    8 * (1 + Real.log (xN N)) ^ 3 * (1 / ((coreN N : ℝ) + 1) ^ 7 +
        C * (2 * (N : ℝ) + 2) * xN N ^ (kap0 / 8) * ((2 : ℝ) ^ coreN N) ^ (-kap0)) ≤
      1 / Real.log (xN N) ^ 2

/-! ## N. Dyadic sums and arithmetic of the parameters -/

/-- N01. A sum over primes from dyadic blocks. -/
def ItemN01 : Prop :=
  ∀ (F : ℕ → ℝ) (P0 P1 E : ℝ), (∀ p, 0 ≤ F p) → 0 ≤ E →
    (∀ i : ℕ, P0 < 2 ^ (i + 1) → (2 : ℝ) ^ i ≤ P1 → ∑ p ∈ primesIn (2 ^ i), F p ≤ E) →
    ∑ p ∈ (Icc 1 ⌊P1⌋₊).filter (fun p : ℕ => p.Prime ∧ P0 < (p : ℝ)), F p ≤ ((Nat.log 2 ⌊P1⌋₊ : ℝ) + 1) * E

/-- N02. The exponents of the almost palindromes: `x^0.34` is below `4^m x_core^0.314` and below `2^(4n/5)`. -/
def ItemN02 : Prop :=
  ∀ N : ℕ, 2000 ≤ N →
    xN N ^ (17 / 50 : ℝ) ≤ ((2 : ℝ) ^ freeM N) ^ 2 * ((2 : ℝ) ^ (2 * coreN N + 1)) ^ (157 / 500 : ℝ) ∧
    xN N ^ (17 / 50 : ℝ) ≤ ((2 : ℝ) ^ coreN N) ^ (4 / 5 : ℝ) ∧
    ((2 : ℝ) ^ coreN N) ^ (47 / 100 : ℝ) * 2 ≤ ((2 : ℝ) ^ (2 * coreN N + 1)) ^ (6 / 25 : ℝ)

/-- N03. Squares of primes, palindromes: the saving. -/
def ItemN03 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 * ((N : ℝ) + 1) * ((2 : ℝ) ^ N) ^ (-κ) ≤ xN N ^ (-(κ / 8))

/-- N04. Squares of primes, almost palindromes: the saving. -/
def ItemN04 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    2 * ((coreN N : ℝ) + 1) * ((2 : ℝ) ^ coreN N) ^ (-κ) ≤ 1 / Real.log (xN N) ^ 2

/-! ## U. An upper bound sieve -/

open Classical in
/-- U01. Upper bound sieve in an interval: at most `C 2^f/f` of `2^f` consecutive integers have all prime factors above
`2^(f/5)`. -/
def ItemU01 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f a : ℕ, 1 ≤ f →
    (((Ico a (a + 2 ^ f)).filter fun x => ∀ p : ℕ, p.Prime → p ∣ x → (2 : ℝ) ^ ((f : ℝ) / 5) < (p : ℝ)).card : ℝ) ≤
      C * (2 : ℝ) ^ f / f

/-! ## W. The weighted linear sieve with Rosser's sums (Palprimes: `RosserAsymp`) -/

open Palprimes.MT (gB VB)

/-- W01. Rosser's sieve for a finite set of integers coprime to 6. -/
def ItemW01 : Prop :=
  ∀ (S : Finset ℕ) (X D w : ℝ), (∀ n ∈ S, n ≠ 0 ∧ Nat.Coprime n 6) → 1 ≤ D →
    (w ≤ D → X * ros false D w - rr S X D w ≤ ((rough S w).card : ℝ)) ∧
    ((rough S w).card : ℝ) ≤ X * ros true D w + rr S X D w

open Classical in
/-- W02. Rosser's sieve with weights `γ_p` attached to the primes in `[z, u)`. -/
def ItemW02 : Prop :=
  ItemW01 → ∀ (S : Finset ℕ) (X y z u : ℝ) (γ : ℕ → ℝ), (∀ n ∈ S, n ≠ 0 ∧ Nat.Coprime n 6) → 0 ≤ X → 1 < z → z ≤ y → u ≤ y →
    (∀ p ∈ primesZU z u, 0 ≤ γ p ∧ γ p ≤ 1) →
    X * (ros false y z - ∑ p ∈ primesZU z u, γ p * gB 2 p * ros true (y / p) (min z (y / p))) -
        2 * ∑ q ∈ (Icc 1 ⌊y⌋₊).filter (fun q => Nat.Coprime q 6), |((S.filter fun n => q ∣ n).card : ℝ) - X / q| ≤
      ∑ n ∈ rough S z, (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < u), γ p)

/-- W03. The sums in W02, in terms of `VB 2 y = ∏_{p < y, p ∤ 6} (1 - 1/p)`, `E = 2 e^γ`. -/
def ItemW03 : Prop :=
  ∀ s₀ v ε : ℝ, 2 < s₀ → s₀ ≤ 4 → 1 / s₀ < v → v < 1 → 0 < ε → ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ y ≥ y₀,
    (2 * Real.exp Real.eulerMascheroniConstant * Real.log (s₀ - 1) - ε) * VB 2 y ≤ ros false y (y ^ (1 / s₀)) ∧
    ∀ p : ℕ, y ^ (1 / s₀) ≤ (p : ℝ) → (p : ℝ) < y ^ v →
      ros true (y / p) (min (y ^ (1 / s₀)) (y / p)) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / (1 - Real.log p / Real.log y) + ε) * VB 2 y

/-- W07. Mertens: `∑ 1/p` over the primes in `[y^a, y^v)` tends to `log (v/a)`. -/
def ItemW07 : Prop :=
  ∀ a v ρ : ℝ, 0 < a → a < v → v < 1 → 0 < ρ → ∃ y₀ : ℝ, ∀ y ≥ y₀,
    |∑ p ∈ primesZU (y ^ a) (y ^ v), gB 2 p - Real.log (v / a)| ≤ ρ

/-- W04. A sum over primes tends to an integral. -/
def ItemW04 : Prop :=
  ItemW07 → ∀ (a v ρ : ℝ) (f : ℝ → ℝ), 0 < a → a < v → v < 1 → 0 < ρ → ContinuousOn f (Set.Icc a v) → ∃ y₀ : ℝ, ∀ y ≥ y₀,
    ∑ p ∈ primesZU (y ^ a) (y ^ v), gB 2 p * f (Real.log p / Real.log y) ≤ (∫ t in a..v, f t / t) + ρ

/-- W05. The integral of the weights. -/
def ItemW05 : Prop :=
  ∀ s₀ v A B : ℝ, 2 < s₀ → 1 / s₀ < v → v < 1 →
    ∫ t in (1 / s₀)..v, (A - B * t) / (1 - t) / t =
      A * (Real.log (v / (1 - v)) + Real.log (s₀ - 1)) - B * Real.log ((1 - 1 / s₀) / (1 - v))

/-- W06. The numerical condition for `Ω ≤ 4` with prime factors `≥ x^(1/8)`: `0.40901 < 0.41343`. -/
def ItemW06 : Prop :=
  (3297 / 3985 : ℝ) * (Real.log ((21 / 25) / (1 - 21 / 25)) + Real.log (314 / 125 - 1)) -
      785 / 797 * Real.log ((1 - 1 / (314 / 125)) / (1 - 21 / 25)) < Real.log (314 / 125 - 1)

/-! ## All items -/

/-- The conjunction of all items. -/
structure AllItems : Prop where
  E01 : ItemE01
  E02 : ItemE02
  E03 : ItemE03
  E04 : ItemE04
  S01 : ItemS01
  S02 : ItemS02
  S03 : ItemS03
  R01 : ItemR01
  R02 : ItemR02
  R03 : ItemR03
  R04 : ItemR04
  P01 : ItemP01
  P02 : ItemP02
  P03 : ItemP03
  P04 : ItemP04
  F01 : ItemF01
  F02 : ItemF02
  F03 : ItemF03
  N01 : ItemN01
  N02 : ItemN02
  N03 : ItemN03
  N04 : ItemN04
  U01 : ItemU01
  W01 : ItemW01
  W02 : ItemW02
  W03 : ItemW03
  W04 : ItemW04
  W05 : ItemW05
  W06 : ItemW06
  W07 : ItemW07

end B2Cons
