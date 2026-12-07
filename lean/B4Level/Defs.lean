import B3Block.Defs
import Omega3.Statements
import B3Level.Sieve.S0232

/-!
# Definitions (frozen)

Section 1: what the target statements mention. Section 2: the targets. Section 3: notions used only inside the proof.
Sources: T09 = `archive/main/neon_tasks/t09_b4_signed_majorants/proof.md`, R238 = `archive/main/r238_weighted_chain/proof.md`,
R10 = `b3_block_2026-12-06/r10b_base4_typeclass/REPORT.txt`, R11 = `b3_block_2026-12-06/r11a_referee_base4/REFEREE.txt`.

This package does not import `B4Block`. The block enters through `BlockStmt` below, which `B4Level/Bridge.lean` derives from
`B4Block.MainB4p` and `B4Block.NoCarryB4`.
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B4Level

open B3Block (box)

/-! ## 1. The block and the weighted palindromes -/

/-- The digit weights `(1/5, 3/10, 3/10, 1/5)` of `B4Block.gW`, as a function on `ℕ`. -/
noncomputable def g4 (a : ℕ) : ℝ :=
  if a = 0 then 1 / 5 else if a = 1 then 3 / 10 else if a = 2 then 3 / 10 else if a = 3 then 1 / 5 else 0

/-- A symmetric probability law on `[-H,H]^K` (the fields of `B4Block.IsBlock4` without `major`). -/
structure IsLaw (H K : ℕ) (μ : (Fin K → ℤ) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ μ v
  supp : ∀ v, v ∉ box H K → μ v = 0
  mass : ∑ v ∈ box H K, μ v = 1
  symm : ∀ v, μ (-v) = μ v

/-- There is a base-4 block of exponent `p`, degree `H`, length `K` and zero-mass at most `4^(-ρ K)`
(`B4Block.IsBlock4 p H K μ` and the bound of `μ 0`). `B4Block.MainB4p` gives it for `p = 0.999`, `H = 6`, `ρ = 0.687`. -/
def BlockHyp (p : ℝ) (H K : ℕ) (ρ : ℝ) : Prop :=
  ∃ μ : (Fin K → ℤ) → ℝ, IsLaw H K μ ∧
    (∀ y : Fin K → ℝ, ∏ k, ‖Omega3.Gg 4 g4 (y k)‖ ^ p ≤
      ∑ v ∈ box H K, μ v * Real.cos (2 * Real.pi * ∑ k, (v k : ℝ) * y k)) ∧
    μ 0 ≤ (4 : ℝ) ^ (-ρ * (K : ℝ))

/-- No carry relations for coefficients bounded by 12 (`B4Block.NoCarryB4`, verbatim). -/
def NoCarry : Prop :=
  ∀ (N : ℕ) (u : Fin N → ℤ) (w : ℤ), (∀ k, |u k| ≤ 12) → |w| ≤ 12 →
    ∑ k : Fin N, u k * (4 ^ (k : ℕ) + 4 ^ (2 * N - (k : ℕ))) + w * 4 ^ N = 0 → u = 0 ∧ w = 0

/-- All that the package needs from `B4Block`. -/
def BlockStmt : Prop := NoCarry ∧ ∃ K : ℕ, 1 ≤ K ∧ BlockHyp (999 / 1000) 6 K (687 / 1000)

/-- `x = 4^(2N+1)`. -/
noncomputable def xN (N : ℕ) : ℝ := (4 : ℝ) ^ (2 * N + 1)

/-- The base-4 palindromes with exactly `2N+1` digits that are coprime to `60 = 4³ - 4`. -/
def palSet (N : ℕ) : Finset ℕ :=
  (Ico (4 ^ (2 * N)) (4 ^ (2 * N + 1))).filter fun n => (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.Coprime n 60

/-- The weight of a palindrome with `2N+1` digits: the product of `g4` over its digits `0..N` (half of the number and
the middle digit); `n / 4^k % 4` is digit `k` of `n`. -/
noncomputable def palWeight (N n : ℕ) : ℝ := ∏ k ∈ range (N + 1), g4 (n / 4 ^ k % 4)

/-- `A_q`: total weight of the palindromes divisible by `q`. `X = wA N 1` is the total weight; it depends on `N` and tends
to `4/15`. -/
noncomputable def wA (N q : ℕ) : ℝ := ∑ n ∈ palSet N, if q ∣ n then palWeight N n else 0

/-- Level of distribution `θ` with `3^ω` weights (T09 2.2 (2)): all moduli `q ≤ x^θ` coprime to 60, squarefree or not. -/
def LevelAt (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ q ∈ (Icc 1 ⌊xN N ^ θ⌋₊).filter (fun q => Nat.Coprime q 60), (3 : ℝ) ^ ω q * |wA N q - wA N 1 / q| ≤
      Real.exp (-c * Real.sqrt (Real.log (xN N)))

/-- Squares of primes in `(x^c₀, x^c₁]`: power saving. -/
def SquaresAt (c₀ c₁ : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ p ∈ (Icc 1 ⌊xN N ^ c₁⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ c₀ < (p : ℝ)), wA N (p ^ 2) ≤ xN N ^ (-η)

/-! ## 2. Targets -/

/-- **Block gives level** (T09 Theorem 2.2 for a nonnegative block, `lA = 0`), general parameters. -/
def LevelTheorem : Prop :=
  NoCarry → ∀ (H K : ℕ) (p ρ θ : ℝ), H ≤ 12 → 1 ≤ K → 0 < p → p < 1 → BlockHyp p H K ρ →
    0 < θ → θ < 1 / 2 → 2 * θ < ρ → LevelAt θ

/-- **Block gives squares of primes** (R10 6.2, R11 5), general parameters. -/
def SquaresTheorem : Prop :=
  NoCarry → ∀ (H K : ℕ) (p ρ c₀ c₁ : ℝ), H ≤ 12 → 1 ≤ K → 0 < p → p < 1 → BlockHyp p H K ρ →
    0 < c₀ → c₀ < c₁ → c₁ < 1 / 2 → 2 * c₁ < ρ → SquaresAt c₀ c₁

/-- **The level in base 4**: every `θ < 0.3435`; the sieve needs `17/50`. -/
def LevelB4 : Prop := ∀ θ : ℝ, 0 < θ → θ < 687 / 2000 → LevelAt θ

/-- The level at `17/50` in the exact shape of the Lean sieve (`L0232.levelSumB`, base 4): squarefree `d ≤ x^(17/50)`
coprime to `60`, remainders `A_d - X/d`; and the total weight `X` is bounded below. -/
def LevelSieveB4 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    L0232.levelSumB 4 (palSet N) (palWeight N) (wA N 1) ⌊xN N ^ (17 / 50 : ℝ)⌋₊ ≤
      Real.exp (-c * Real.sqrt (Real.log (xN N)))) ∧
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c ≤ wA N 1

/-- **Squares of primes in base 4**; the sieve needs `(x^(1/250), x^(83/250)]`. -/
def SquaresB4 : Prop := ∀ c₀ c₁ : ℝ, 0 < c₀ → c₀ < c₁ → c₁ < 687 / 2000 → SquaresAt c₀ c₁

/-- **Ω ≤ 3 in base 4, counting form**: at least `c (10/3)^N / N` base-4 palindromes with `2N+1` digits have `Ω ≤ 3` and all
prime factors above `x^(1/250)`. -/
def CountB4 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (10 / 3 : ℝ) ^ N / N ≤
      (((palSet N).filter fun n => Ω n ≤ 3 ∧ ∀ p ∈ n.primeFactors, xN N ^ (1 / 250 : ℝ) < (p : ℝ)).card : ℝ)

/-- **Ω ≤ 3 in base 4**: infinitely many base-4 palindromes with at most three prime factors. -/
def Omega3B4 : Prop := {n : ℕ | (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite

/-! ## 3. Notions used only inside the proof -/

/-- `c_k = 4^k + 4^(2N-k)`, the coefficient of digit `k < N`. -/
def palC (N k : ℕ) : ℤ := 4 ^ k + 4 ^ (2 * N - k)

/-- `W(u)` for `M` consecutive blocks of length `K` flush against the centre: coordinate `i` of block `m` sits at position
`N - M K + m K + i`. Used only for `M K ≤ N`. -/
def carW (K N M : ℕ) (u : Fin M → Fin K → ℤ) : ℤ := ∑ m, ∑ i, u m i * palC N (N - M * K + m * K + i)

/-- `ν(M) = ∑_{u : W(u) = 0} ∏_m μ(u^(m))`. In base 4 it equals `μ(0)^M` (item R01). -/
noncomputable def carNu (H K : ℕ) (μ : (Fin K → ℤ) → ℝ) (N M : ℕ) : ℝ :=
  ∑ u ∈ (Fintype.piFinset fun _ : Fin M => box H K) with carW K N M u = 0, ∏ m, μ (u m)

/-- The product of the block transforms, written out: `∑_u ∏_m μ(u^(m)) cos(2π W(u) α)`. -/
noncomputable def blockP (H K : ℕ) (μ : (Fin K → ℤ) → ℝ) (N M : ℕ) (α : ℝ) : ℝ :=
  ∑ u ∈ (Fintype.piFinset fun _ : Fin M => box H K),
    (∏ m, μ (u m)) * Real.cos (2 * Real.pi * (carW K N M u : ℝ) * α)

/-- At length `N`, `P` majorises `|f|^p` and its average over the fractions with denominators in `Qs` is bounded by
diagonal `V` plus off-diagonal `Td` (any bound for the number of `q ∈ Qs` dividing a nonzero `|w| ≤ H x`). -/
def MajAt (N H : ℕ) (p V : ℝ) (P : ℝ → ℝ) : Prop :=
  (∀ α : ℝ, ‖Omega3.fg 4 g4 N α‖ ^ p ≤ P α) ∧
  ∀ (Qs : Finset ℕ) (β Td : ℝ), (∀ q ∈ Qs, 1 ≤ q) → 0 ≤ Td →
    (∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 4 ^ (2 * N + 1) → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    ∑ q ∈ Qs, ∑ h ∈ range q, P ((h : ℝ) / q + β) ≤ (∑ q ∈ Qs, (q : ℝ)) * V + ((Qs.sup id : ℕ) : ℝ) * Td

/-- `MajAt` for every `N`, with diagonal `C 4^(-ψ N)`. This is all that the rest of the proof knows about the block. -/
def MajStmt (H : ℕ) (p ψ C : ℝ) : Prop := ∀ N : ℕ, ∃ P : ℝ → ℝ, MajAt N H p (C * (4 : ℝ) ^ (-ψ * (N : ℝ))) P

/-- The remainder sum over all moduli `q ≤ D` coprime to 60, in the notation of Omega3. -/
noncomputable def levelAll (N D : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q (Palprimes.bigB 4)), (3 : ℝ) ^ ω q * |Omega3.RW 4 g4 N q|

/-- The primes in `[Q, 2Q)`. -/
def primesIn (Q : ℕ) : Finset ℕ := (Ico Q (2 * Q)).filter Nat.Prime

end B4Level
