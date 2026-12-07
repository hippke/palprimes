import B3Block.Defs
import Omega3.Statements
import B3Level.Sieve.S0232

/-!
# Definitions (frozen)

Section 1: everything the target statements mention, in elementary terms. Section 2: the targets. Section 3: notions used
only inside the proof. Sources: TR = `b3_o3_night_2026-12-05/it02c_transfer_h7/TRANSFER.txt`, RA =
`b3_block_2026-12-06/r9a_audit_theoremA/REFEREE.txt`, RB = `b3_block_2026-12-06/r9b_audit_squares_sieve/REFEREE.txt`.
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B3Level

open B3Block

/-! ## 1. The hypothesis and the weighted palindromes -/

/-- There is a block of degree `H` and length `K` whose carry quantity decays with rate at least `ρ` per digit:
`ν(M) ≤ 3^(-ρ K M)` for all `M K ≤ N`. `B3Block.main` gives it for `H = 8`, `ρ = 0.6739`. Only used for `1 ≤ K`. -/
def BlockHyp (H K : ℕ) (ρ : ℝ) : Prop :=
  ∃ μ : (Fin K → ℤ) → ℝ, IsBlock digitF H K μ ∧
    ∀ N M : ℕ, M * K ≤ N → carryNu H K μ N M ≤ (3 : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ)))

/-- The digit weights `(3/10, 2/5, 3/10)`. -/
noncomputable def g3 (a : ℕ) : ℝ := if a = 0 then 3 / 10 else if a = 1 then 2 / 5 else if a = 2 then 3 / 10 else 0

/-- `x = 3^(2N+1)`. -/
noncomputable def xN (N : ℕ) : ℝ := (3 : ℝ) ^ (2 * N + 1)

/-- The base-3 palindromes with exactly `2N+1` digits that are coprime to 6. -/
def palSet (N : ℕ) : Finset ℕ :=
  (Ico (3 ^ (2 * N)) (3 ^ (2 * N + 1))).filter fun n => (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.Coprime n 6

/-- The weight of a palindrome with `2N+1` digits: the product of `g3` over its digits `0..N` (half of the number and
the middle digit); `n / 3^k % 3` is digit `k` of `n`. -/
noncomputable def palWeight (N n : ℕ) : ℝ := ∏ k ∈ range (N + 1), g3 (n / 3 ^ k % 3)

/-- `A_q`: total weight of the palindromes divisible by `q`. -/
noncomputable def wA (N q : ℕ) : ℝ := ∑ n ∈ palSet N, if q ∣ n then palWeight N n else 0

/-- Level of distribution `θ` with `3^ω` weights (TR (W1_w), RA (A2)): all moduli `q ≤ x^θ` coprime to 6, squarefree or
not. The total weight `X = A_1` is exactly `7/25` for `N ≥ 1`. -/
def LevelAt (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ q ∈ (Icc 1 ⌊xN N ^ θ⌋₊).filter (fun q => Nat.Coprime q 6), (3 : ℝ) ^ ω q * |wA N q - 7 / 25 / q| ≤
      Real.exp (-c * Real.sqrt (Real.log (xN N)))

/-- Squares of primes in `(x^c₀, x^c₁]`: power saving. -/
def SquaresAt (c₀ c₁ : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ p ∈ (Icc 1 ⌊xN N ^ c₁⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ c₀ < (p : ℝ)), wA N (p ^ 2) ≤ xN N ^ (-η)

/-! ## 2. Targets -/

/-- **Theorem A** (block gives level), for a block of any degree. -/
def LevelTheorem : Prop :=
  ∀ (H K : ℕ) (ρ θ : ℝ), 1 ≤ K → BlockHyp H K ρ → 0 < θ → θ < 1 / 2 → 2 * θ < ρ → LevelAt θ

/-- **Squares of primes** (RB 1.3). -/
def SquaresTheorem : Prop :=
  ∀ (H K : ℕ) (ρ c₀ c₁ : ℝ), 1 ≤ K → BlockHyp H K ρ → 0 < c₀ → c₀ < c₁ → c₁ < 1 / 2 → 2 * c₁ < ρ → SquaresAt c₀ c₁

/-- The level in the exact shape of the Lean sieve (item 0232, `levelSumB`, base 3): squarefree `d ≤ x^θ` coprime to
`24 = 3³ - 3`, remainders `A_d - X/d` with `X = 7/25`. -/
def LevelSieveTheorem : Prop :=
  ∀ (H K : ℕ) (ρ θ : ℝ), 1 ≤ K → BlockHyp H K ρ → 0 < θ → θ < 1 / 2 → 2 * θ < ρ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      L0232.levelSumB 3 (palSet N) (palWeight N) (7 / 25) ⌊xN N ^ θ⌋₊ ≤ Real.exp (-c * Real.sqrt (Real.log (xN N)))

/-- **Ω ≤ 3 from a block with rate above 0.68**, counting form: at least `c (5/2)^N / N` base-3 palindromes with `2N+1`
digits have `Ω ≤ 3` and all prime factors above `x^(1/250)`. -/
def Omega3CountFromBlock : Prop :=
  ∀ (H K : ℕ) (ρ : ℝ), 1 ≤ K → 17 / 25 < ρ → BlockHyp H K ρ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (5 / 2 : ℝ) ^ N / N ≤
        (((palSet N).filter fun n => Ω n ≤ 3 ∧ ∀ p ∈ n.primeFactors, xN N ^ (1 / 250 : ℝ) < (p : ℝ)).card : ℝ)

/-- **Ω ≤ 3 from a block with rate above 0.68**: infinitely many base-3 palindromes with at most three prime factors. -/
def Omega3FromBlock : Prop :=
  ∀ (H K : ℕ) (ρ : ℝ), 1 ≤ K → 17 / 25 < ρ → BlockHyp H K ρ →
    {n : ℕ | (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite

/-- **Level from the degree-8 block**: every `θ < 0.33695`, and the squares of primes up to `x^0.33695`. -/
def Level8 : Prop :=
  (∀ θ : ℝ, 0 < θ → θ < 33695 / 100000 → LevelAt θ) ∧
    ∀ c₀ c₁ : ℝ, 0 < c₀ → c₀ < c₁ → c₁ < 33695 / 100000 → SquaresAt c₀ c₁

/-- The hypotheses of the (non-Lean) sieve C-2462 at `θ = 0.3369`, for the weighted palindromes (RB 2.1): support,
integrality after multiplication by `10^(N+1)`, exact size `X = 7/25`, remainder sum over all squarefree `d ≤ x^θ` with
density 1 off `{2,3}` and 0 at 2 and 3, and the squares of primes in `(x^(θ T_c), x^(θ U)]` with `T_c = 7/1000`,
`θ U = (2 - θ)/5`. -/
def Sieve8Input : Prop :=
  ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (∀ n ∈ palSet N, 1 ≤ n ∧ (n : ℝ) < xN N ∧ Nat.Coprime n 6 ∧ 0 ≤ palWeight N n ∧
      ∃ m : ℕ, (10 : ℝ) ^ (N + 1) * palWeight N n = m) ∧
    wA N 1 = 7 / 25 ∧
    ∑ d ∈ (Icc 1 ⌊xN N ^ (3369 / 10000 : ℝ)⌋₊).filter Squarefree,
        (3 : ℝ) ^ ω d * |wA N d - 7 / 25 * (if Nat.Coprime d 6 then 1 else 0) / d| ≤
      Real.exp (-c * Real.sqrt (Real.log (xN N))) ∧
    ∑ p ∈ (Icc 1 ⌊xN N ^ ((2 - 3369 / 10000) / 5 : ℝ)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ xN N ^ (3369 / 10000 * (7 / 1000) : ℝ) < (p : ℝ)), wA N (p ^ 2) ≤ xN N ^ (-η)

/-! ## 3. Notions used only inside the proof -/

/-- A symmetric probability law on `[-H,H]^K` (the fields of `IsBlock` without `major`). -/
structure IsLaw (H K : ℕ) (μ : (Fin K → ℤ) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ μ v
  supp : ∀ v, v ∉ box H K → μ v = 0
  mass : ∑ v ∈ box H K, μ v = 1
  symm : ∀ v, μ (-v) = μ v

/-- The law mixed with the point mass: `p μ + (1-p) δ₀`. Its transform is `(1-p) + p T ≥ T^p` (Bernoulli). -/
noncomputable def flat {K : ℕ} (p : ℝ) (μ : (Fin K → ℤ) → ℝ) (v : Fin K → ℤ) : ℝ :=
  p * μ v + if v = 0 then 1 - p else 0

/-- `Π_N(α) = ∏_m T(c_{P_m} α)`, written out: `∑_u ∏_m μ(u^(m)) cos(2π W(u) α)`. -/
noncomputable def blockP (H K : ℕ) (μ : (Fin K → ℤ) → ℝ) (N M : ℕ) (α : ℝ) : ℝ :=
  ∑ u ∈ (Fintype.piFinset fun _ : Fin M => box H K),
    (∏ m, μ (u m)) * Real.cos (2 * Real.pi * (carryW K N M u : ℝ) * α)

/-- At length `N`, `P` majorises `|f|^p` and its average over the fractions with denominators in `Qs` is bounded by
diagonal `V` plus off-diagonal `Td` (any bound for the number of `q ∈ Qs` dividing a nonzero `|w| ≤ H x`). -/
def MajAt (N H : ℕ) (p V : ℝ) (P : ℝ → ℝ) : Prop :=
  (∀ α : ℝ, ‖Omega3.fg 3 g3 N α‖ ^ p ≤ P α) ∧
  ∀ (Qs : Finset ℕ) (β Td : ℝ), (∀ q ∈ Qs, 1 ≤ q) → 0 ≤ Td →
    (∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 3 ^ (2 * N + 1) → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    ∑ q ∈ Qs, ∑ h ∈ range q, P ((h : ℝ) / q + β) ≤ (∑ q ∈ Qs, (q : ℝ)) * V + ((Qs.sup id : ℕ) : ℝ) * Td

/-- `MajAt` for every `N`, with diagonal `C 3^(-ψ N)`. This is all that the rest of the proof knows about the block. -/
def MajStmt (H : ℕ) (p ψ C : ℝ) : Prop := ∀ N : ℕ, ∃ P : ℝ → ℝ, MajAt N H p (C * (3 : ℝ) ^ (-ψ * (N : ℝ))) P

/-- The remainder sum over all moduli `q ≤ D` coprime to 24, in the notation of Omega3. -/
noncomputable def levelAll (N D : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q (Palprimes.bigB 3)), (3 : ℝ) ^ ω q * |Omega3.RW 3 g3 N q|

/-- The primes in `[Q, 2Q)`. -/
def primesIn (Q : ℕ) : Finset ℕ := (Ico Q (2 * Q)).filter Nat.Prime

end B3Level
