import Omega3.Statements

/-!
# Item 0194: statements (frozen before the proofs)

Stage 1: the Omega3 sieve (θ = thS = 17/50, U = UU = 83/85, m = mm = 1/85, W(1) = W1 = 82/85, palprimes `Omega3`)
for an abstract weighted finite set of integers coprime to 6, with the density `rhoB 2 d = 1[(d, 6) = 1]` of
`P* + 6b`. This is `Omega3.count_lower` with the palindrome-specific inputs (the weights `aW`, the size `X_w ≥ c`,
`level_bound`, `squares_bound`) replaced by data and by the remainder and square sums kept explicit.

`Item_AbsCount_of_items` is the conditional form (hypotheses: the sequence-free items S01–S15, M01–M13 of
`Omega3.Statements`, none of the palindrome items L01–L17, Q01–Q04); `Item_AbsCount` is the unconditional form.
-/

open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace L0194

open Omega3

/-- `A_d = Σ_{n ∈ S, d ∣ n} a(n)`: the weighted count of the multiples of `d`. -/
noncomputable def Ad (S : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ S, if d ∣ n then a n else 0

/-- `R_d = A_d − X·γ(d)/d` with the density `γ(d) = rhoB 2 d = 1[(d, 6) = 1]`. -/
noncomputable def Rd (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (d : ℕ) : ℝ :=
  Ad S a d - X * rhoB 2 d / d

/-- The remainder sum `Σ_{d ≤ D, d squarefree, (d, 6) = 1} 3^{ω(d)} |R_d|`. -/
noncomputable def levelSum6 (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (D : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d 6), (3 : ℝ) ^ ω d * |Rd S a X d|

/-- The primes `p` with `y^m < p ≤ y^U` (the square range of the Omega3 sieve, `x^{c₀} < p ≤ x^{c₁}`). -/
noncomputable def Pset (y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊y ^ UU⌋₊).filter (fun p : ℕ => p.Prime ∧ y ^ mm < (p : ℝ))

/-- The square sum `Σ_{y^m < p ≤ y^U} A_{p²}`. -/
noncomputable def sqSum (S : Finset ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ p ∈ Pset y, Ad S a (p ^ 2)

/-- The good elements: `Ω(n) ≤ 3` and every prime factor above `y^m`. -/
def IsGood (y : ℝ) (n : ℕ) : Prop := Ω n ≤ 3 ∧ ∀ p ∈ n.primeFactors, y ^ mm < (p : ℝ)

/-- The weighted count of the good elements. -/
noncomputable def goodSum (S : Finset ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  open Classical in ∑ n ∈ S, if IsGood y n then a n else 0

/-- **Stage 1, abstract count (Theorem G for the Omega3 sieve, density of `P* + 6b`).** There are `c > 0`, `K ≥ 0`
and `y₀` such that for every `y ≥ y₀`, every finite set `S` of integers `2 ≤ n < y^{1/θ}` coprime to 6, every
weight `a ≥ 0` and every `X ≥ 0`:
`Σ_{n ∈ S good} a(n) ≥ c·X/log y − K·Σ_{d ≤ y, μ²(d) = 1, (d, 6) = 1} 3^{ω(d)}|R_d| − Σ_{y^m < p ≤ y^U} A_{p²}`.
The constants depend on nothing (they come from the sieve weights of Omega3 at `b = 2`). -/
def Item_AbsCount : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ),
    (∀ n ∈ S, 2 ≤ n ∧ (n : ℝ) < y ^ (1 / thS) ∧ Nat.Coprime n 6) → (∀ n, 0 ≤ a n) → 0 ≤ X →
      c * X / Real.log y - K * levelSum6 S a X ⌊y⌋₊ - sqSum S a y ≤ goodSum S a y

/-- **Stage 1, conditional form**: the abstract count from the sequence-free items of Omega3 only. -/
def Item_AbsCount_of_items : Prop :=
  ItemS01 → ItemS02 → ItemS03 → ItemS04 → ItemS05 → ItemS06 → ItemS07 → ItemS08 → ItemS09 → ItemS10 →
    ItemS11 → ItemS12 → ItemS13 → ItemS14 → ItemS15 →
    ItemM01 → ItemM02 → ItemM03 → ItemM04 → ItemM05 → ItemM06 → ItemM07 → ItemM08 → ItemM09 → ItemM10 →
    ItemM11 → ItemM12 → ItemM13 → Item_AbsCount

open Classical in
/-- **Stage 1, counting form for sets** (`a = 1`): `#{n ∈ S good} ≥ c·X/log y − K·(remainder sum) − Σ_p #{n ∈ S : p² ∣ n}`. -/
def Item_AbsCountSet : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ (S : Finset ℕ) (X : ℝ),
    (∀ n ∈ S, 2 ≤ n ∧ (n : ℝ) < y ^ (1 / thS) ∧ Nat.Coprime n 6) → 0 ≤ X →
      c * X / Real.log y - K * levelSum6 S (fun _ => 1) X ⌊y⌋₊ -
          ∑ p ∈ Pset y, ((S.filter (fun n => p ^ 2 ∣ n)).card : ℝ) ≤
        ((S.filter (IsGood y)).card : ℝ)

end L0194
