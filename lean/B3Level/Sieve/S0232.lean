import Omega3.Statements
import B3Level.Sieve.S0194

/-!
# Item 0232, Stage 1: statements (frozen before the proofs)

The Omega3 sieve (θ = thS = 17/50, U = UU = 83/85, m = mm = 1/85, W(1) = W1 = 82/85, palprimes `Omega3`) for an
abstract weighted finite set of integers coprime to `b³ − b`, with the density `rhoB b d = 1[(d, b³ − b) = 1]`, for
every base `b ≥ 2`. This is item 0194's `Item_AbsCount` (density `rhoB 2`, sets coprime to 6) with `b` in place of 2.
The density `rhoB b` is the density `ρ_E` that vanishes exactly on the finite set `E` of primes dividing `b³ − b`
(`E = {2, 3}` for `b = 2, 3`, `E = {2, 3, 5}` for `b = 4`).

The weighted count `Ad`, the square range `Pset`, the square sum `sqSum`, the good elements `IsGood` and their weighted
count `goodSum` are item 0194's (`L0194.Statements`, copied verbatim); they do not involve the base.

`Item_AbsCountB_of_items` is the conditional form (hypotheses: the sequence-free items S01–S15, M01–M13 of
`Omega3.Statements`, none of the palindrome items L01–L17, Q01–Q04); `Item_AbsCountB` is the unconditional form;
`Item_AbsCountSetB` is the counting form for sets.
-/

open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace L0232

open Omega3 L0194 Palprimes

/-- `R_d = A_d − X·γ(d)/d` with the density `γ(d) = rhoB b d = 1[(d, b³ − b) = 1]`. -/
noncomputable def RdB (b : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (d : ℕ) : ℝ :=
  Ad S a d - X * rhoB b d / d

/-- The remainder sum `Σ_{d ≤ D, d squarefree, (d, b³ − b) = 1} 3^{ω(d)} |R_d|`. -/
noncomputable def levelSumB (b : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (D : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (bigB b)), (3 : ℝ) ^ ω d * |RdB b S a X d|

/-- **Stage 1, abstract count in base `b` (Theorem G for the Omega3 sieve, density `rhoB b`).** For every `b ≥ 2`
there are `c > 0`, `K ≥ 0` and `y₀` such that for every `y ≥ y₀`, every finite set `S` of integers `2 ≤ n < y^{1/θ}`
coprime to `b³ − b`, every weight `a ≥ 0` and every `X ≥ 0`:
`Σ_{n ∈ S good} a(n) ≥ c·X/log y − K·Σ_{d ≤ y, μ²(d) = 1, (d, b³ − b) = 1} 3^{ω(d)}|R_d| − Σ_{y^m < p ≤ y^U} A_{p²}`.
The constants depend on `b` only (they come from the sieve weights of Omega3 at `b`). -/
def Item_AbsCountB : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ),
    (∀ n ∈ S, 2 ≤ n ∧ (n : ℝ) < y ^ (1 / thS) ∧ Nat.Coprime n (bigB b)) → (∀ n, 0 ≤ a n) → 0 ≤ X →
      c * X / Real.log y - K * levelSumB b S a X ⌊y⌋₊ - sqSum S a y ≤ goodSum S a y

/-- **Stage 1, conditional form**: the abstract count in every base from the sequence-free items of Omega3 only. -/
def Item_AbsCountB_of_items : Prop :=
  ItemS01 → ItemS02 → ItemS03 → ItemS04 → ItemS05 → ItemS06 → ItemS07 → ItemS08 → ItemS09 → ItemS10 →
    ItemS11 → ItemS12 → ItemS13 → ItemS14 → ItemS15 →
    ItemM01 → ItemM02 → ItemM03 → ItemM04 → ItemM05 → ItemM06 → ItemM07 → ItemM08 → ItemM09 → ItemM10 →
    ItemM11 → ItemM12 → ItemM13 → Item_AbsCountB

open Classical in
/-- **Stage 1, counting form for sets** (`a = 1`), every `b ≥ 2`:
`#{n ∈ S good} ≥ c·X/log y − K·(remainder sum) − Σ_p #{n ∈ S : p² ∣ n}`. -/
def Item_AbsCountSetB : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ (S : Finset ℕ) (X : ℝ),
    (∀ n ∈ S, 2 ≤ n ∧ (n : ℝ) < y ^ (1 / thS) ∧ Nat.Coprime n (bigB b)) → 0 ≤ X →
      c * X / Real.log y - K * levelSumB b S (fun _ => 1) X ⌊y⌋₊ -
          ∑ p ∈ Pset y, ((S.filter (fun n => p ^ 2 ∣ n)).card : ℝ) ≤
        ((S.filter (IsGood y)).card : ℝ)

end L0232
