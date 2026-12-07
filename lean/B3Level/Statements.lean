import B3Level.Defs

/-!
# The frozen statements: one `def ItemX : Prop` per item

Item `X` is proved in `B3Level/Items/X.lean` as `theorem B3Level.itemX : B3Level.ItemX`. Nothing here is assumed. Where an
item needs another one, that item occurs as an explicit hypothesis (`ItemY → ...`), and the skeleton supplies it.
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B3Level

open B3Block

/-! ## G. The digit weights -/

/-- G01. Facts about the weights: a digit weight, `g(0), g(1) > 0`, all `≤ 2/5`, fourth moment at most `3^(-5/4)`
(exactly 247/1000; this is `θ_w > 1/4`). -/
def ItemG01 : Prop :=
  Omega3.IsDigitWeight 3 g3 ∧ 0 < g3 0 ∧ 0 < g3 1 ∧ (∀ a, g3 a ≤ 2 / 5) ∧
    Omega3.mw4 3 g3 ≤ (3 : ℝ) ^ (-(1 + 1 / 4) : ℝ)

/-- G02. `|G(t)| = f(2πt)`. -/
def ItemG02 : Prop := ∀ t : ℝ, ‖Omega3.Gg 3 g3 t‖ = digitF (2 * Real.pi * t)

/-- G03. Only the digits at the block positions are kept (`M` blocks of length `K` flush against the centre). -/
def ItemG03 : Prop :=
  ItemG01 → ItemG02 → ∀ (K M N : ℕ) (α : ℝ), M * K ≤ N →
    ‖Omega3.fg 3 g3 N α‖ ≤
      ∏ m : Fin M, ∏ i : Fin K, digitF (2 * Real.pi * (palCoeff N (N - M * K + m * K + i) : ℝ) * α)

/-! ## B. The block -/

/-- B01. `μ(0) > 0`. -/
def ItemB01 : Prop := ∀ (H K : ℕ) (μ : (Fin K → ℤ) → ℝ), IsBlock digitF H K μ → 0 < μ 0

/-- B02. The flattened law is a law, and its transform majorises `F^p` (Bernoulli's inequality). -/
def ItemB02 : Prop :=
  ∀ (H K : ℕ) (μ : (Fin K → ℤ) → ℝ) (p : ℝ), IsBlock digitF H K μ → 0 < p → p ≤ 1 →
    IsLaw H K (flat p μ) ∧
    ∀ x : Fin K → ℝ, (∏ j, digitF (x j)) ^ p ≤ ∑ v ∈ box H K, flat p μ v * Real.cos (∑ j, (v j : ℝ) * x j)

/-- B03. Flattening costs a factor `1 + (1-p)/μ(0)` per block. -/
def ItemB03 : Prop :=
  ∀ (H K : ℕ) (μ : (Fin K → ℤ) → ℝ) (p : ℝ), (∀ v, 0 ≤ μ v) → 0 < μ 0 → 0 ≤ p → p ≤ 1 →
    ∀ N M : ℕ, carryNu H K (flat p μ) N M ≤ (1 + (1 - p) / μ 0) ^ M * carryNu H K μ N M

/-- B04. A product of cosine sums with even coefficients is the cosine sum of the product law. -/
def ItemB04 : Prop :=
  ∀ (H K M : ℕ) (μ : (Fin K → ℤ) → ℝ), IsLaw H K μ → ∀ x : Fin M → Fin K → ℝ,
    ∏ m, ∑ v ∈ box H K, μ v * Real.cos (∑ j, (v j : ℝ) * x m j) =
      ∑ u ∈ (Fintype.piFinset fun _ : Fin M => box H K), (∏ m, μ (u m)) * Real.cos (∑ m, ∑ j, (u m j : ℝ) * x m j)

/-- B05. Orthogonality. -/
def ItemB05 : Prop :=
  ∀ (q : ℕ) (w : ℤ) (β : ℝ), 1 ≤ q →
    ∑ h ∈ range q, Real.cos (2 * Real.pi * (w : ℝ) * ((h : ℝ) / q + β)) =
      if (q : ℤ) ∣ w then (q : ℝ) * Real.cos (2 * Real.pi * (w : ℝ) * β) else 0

/-- B06. `|W(u)| ≤ H x`. -/
def ItemB06 : Prop :=
  ∀ (H K N M : ℕ) (u : Fin M → Fin K → ℤ), M * K ≤ N → (∀ m, u m ∈ box H K) →
    |carryW K N M u| ≤ (H : ℤ) * 3 ^ (2 * N + 1)

/-- B07. The average of `Π_N` over all fractions with denominators in a set (TR 2.1): diagonal `ν`, off-diagonal at most
`max q · Td`. -/
def ItemB07 : Prop :=
  ItemB05 → ItemB06 → ∀ (H K N M : ℕ) (μ : (Fin K → ℤ) → ℝ), M * K ≤ N → IsLaw H K μ →
    ∀ (Qs : Finset ℕ) (β Td : ℝ), (∀ q ∈ Qs, 1 ≤ q) → 0 ≤ Td →
    (∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 3 ^ (2 * N + 1) → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    ∑ q ∈ Qs, ∑ h ∈ range q, blockP H K μ N M ((h : ℝ) / q + β) ≤
      (∑ q ∈ Qs, (q : ℝ)) * carryNu H K μ N M + ((Qs.sup id : ℕ) : ℝ) * Td

/-- B08. Choice of the exponent `p < 1`. -/
def ItemB08 : Prop :=
  ∀ (τ s : ℝ), 0 < τ → 0 < s → ∃ p : ℝ, 0 < p ∧ p < 1 ∧ 1 + (1 - p) / τ ≤ (3 : ℝ) ^ s

/-- B09. `M = ⌊N/K⌋` blocks cover all but fewer than `K` digits. -/
def ItemB09 : Prop :=
  ∀ (K N : ℕ) (ψ : ℝ), 1 ≤ K → 0 ≤ ψ →
    (3 : ℝ) ^ (-ψ * ((K : ℝ) * ((N / K : ℕ) : ℝ))) ≤ (3 : ℝ) ^ (ψ * (K : ℝ)) * (3 : ℝ) ^ (-ψ * (N : ℝ))

/-! ## C. From the majorant to TL1 (TR 2.4) -/

/-- C01. One dyadic block of moduli: cut at height `t`, small values by `P`, large values by the fourth moment. -/
def ItemC01 : Prop :=
  ItemG01 → Omega3.Lemma29wStmt →
  ∀ (N H : ℕ) (p V : ℝ) (P : ℝ → ℝ), 0 < p → p < 1 → MajAt N H p V P →
  ∀ (D j : ℕ) (β t Td : ℝ), 1 ≤ D → 1 ≤ j → j ≤ N → 0 < t → 0 ≤ V → 0 ≤ Td →
    (∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 3 ^ (2 * N + 1) →
      (((Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    Omega3.blockL1 3 g3 N D β ≤
      t ^ (1 - p) * (2 * (D : ℝ) ^ 2 * V + 2 * D * Td) +
        t⁻¹ ^ 3 * (6 * (4 * (D : ℝ) ^ 2 + 6 * (3 : ℝ) ^ (2 * j)) * Omega3.mw4 3 g3 ^ j)

/-- C02. TL1 from the majorant, with explicit conditions on `κ` (Omega3's item L10 with `b = 3`, `lA = 0`, `θ_w = 1/4`). -/
def ItemC02 : Prop :=
  ItemG01 → Omega3.Lemma29wStmt → ItemC01 →
  ∀ (H : ℕ) (p ψ C θ θ₀ κ : ℝ), 0 < p → p < 1 → 0 ≤ C → 0 < κ → 0 < θ₀ → θ₀ < θ → θ < 1 / 2 →
    2 * θ + 2 * κ < ψ + (1 - p) * (2 * θ * (1 / 4) - 2 * κ) / 3 →
    2 * κ < (1 - p) * (2 * θ₀ * (1 / 4) - 2 * κ) / 3 →
    MajStmt H p ψ C → Omega3.TL1w 3 g3 θ κ θ₀

/-! ## L. From TL1 to the level (Lemma W_w) -/

/-- L01. The Farey total up to `x^θ` is at most `exp(-c √log x)` (Omega3's item L15 with its true saving). -/
def ItemL01 : Prop :=
  ItemG01 → ∀ θ κ : ℝ, 0 < θ → θ < 1 / 2 → 0 < κ → Omega3.LemmaKStmt 3 g3 → Omega3.SSStmt 3 g3 θ κ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < Palprimes.bigB 3,
      Omega3.FareyW 3 g3 N ⌊Omega3.xx 3 N ^ θ⌋₊ ((k : ℝ) / (Palprimes.bigB 3 : ℝ)) ≤
        Real.exp (-c * Real.sqrt (Real.log (Omega3.xx 3 N)))

/-- L02. Regrouping for all moduli coprime to 24, squarefree or not (Omega3's item L14 for `levelAll`). -/
def ItemL02 : Prop :=
  ∀ (N D : ℕ) (Kt : ℝ),
    (∀ k < Palprimes.bigB 3, Omega3.FareyW 3 g3 N D ((k : ℝ) / (Palprimes.bigB 3 : ℝ)) ≤ Kt) →
    levelAll N D ≤ ((Palprimes.bigB 3).divisors.card : ℝ) * (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ω e / e) * Kt

/-- L03. The harmonic factor and the number of divisors of 24 are absorbed by the exponential. -/
def ItemL03 : Prop :=
  ∀ θ c : ℝ, 0 < θ → θ < 1 / 2 → 0 < c → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ((Palprimes.bigB 3).divisors.card : ℝ) * (∑ e ∈ Icc 1 ⌊xN N ^ θ⌋₊, (3 : ℝ) ^ ω e / e) *
        Real.exp (-c * Real.sqrt (Real.log (xN N))) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log (xN N)))

/-! ## D. Digit strings and palindromes -/

/-- D01. `(n(e), 24) = 1` iff `e_0 ≠ 0` and the middle digit is 1. -/
def ItemD01 : Prop :=
  ∀ (N : ℕ) (d : Palprimes.DigVec 3 N), 1 ≤ N →
    (Nat.Coprime (Palprimes.palVal 3 N d) (Palprimes.bigB 3) ↔ (d 0 : ℕ) ≠ 0 ∧ (d (Fin.last N) : ℕ) = 1)

/-- D02. `X = 7/25` exactly. -/
def ItemD02 : Prop := ItemD01 → ∀ N : ℕ, 1 ≤ N → Omega3.XW 3 g3 N = 7 / 25

/-- D03. The weighted count over digit strings is the weighted count over palindromes. -/
def ItemD03 : Prop := ∀ N q : ℕ, Omega3.AW 3 g3 N q = wA N q

/-! ## Q. Squares of primes (RB 1.3) -/

/-- Q01. Fourier upper bound without the condition `(n, 6) = 1`. -/
def ItemQ01 : Prop :=
  ItemG01 → ∀ N q : ℕ, 1 ≤ q →
    Omega3.AW 3 g3 N q ≤ (q : ℝ)⁻¹ * ∑ h ∈ range q, ‖Omega3.fg 3 g3 N ((h : ℝ) / q)‖

/-- Q02. At most `log₂(H x)` primes have their squares dividing a nonzero `|w| ≤ H x`. -/
def ItemQ02 : Prop :=
  ∀ (Y Q : ℕ) (w : ℤ), w ≠ 0 → |w| ≤ (Y : ℤ) →
    (((primesIn Q).image (fun p => p ^ 2)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card ≤ Nat.log 2 Y

/-- Q03. One dyadic block of primes. -/
def ItemQ03 : Prop :=
  ItemG01 → ItemQ01 → ItemQ02 → Omega3.SqParsevalStmt →
  ∀ (N H : ℕ) (p V : ℝ) (P : ℝ → ℝ), 0 < p → p < 1 → 0 ≤ V → MajAt N H p V P →
  ∀ (Q j : ℕ) (t : ℝ), 4 ≤ Q → 1 ≤ j → j < N → 2 * 3 ^ (2 * j + 1) ≤ Q ^ 2 → 0 < t →
    ∑ r ∈ primesIn Q, Omega3.AW 3 g3 N (r ^ 2) ≤
      ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) * (4 * (Q : ℝ) ^ 3 * V + 4 * (Q : ℝ) ^ 2 * (Nat.log 2 (H * 3 ^ (2 * N + 1)) : ℝ)) +
        t⁻¹ ^ 3 * (4 * (Q : ℝ) ^ 3 * Omega3.mw4 3 g3 ^ j))

/-- Q04. Numerics of one block: `j = ⌊log₃ Q⌋ - 1`, `t = Q^(-1/24)`. -/
def ItemQ04 : Prop :=
  ItemG01 → ∀ (H : ℕ) (p ψ C c₁ : ℝ), 0 < p → p < 1 → 0 ≤ C → 0 < c₁ → c₁ < 1 / 2 → 2 * c₁ < ψ →
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N Q : ℕ, 9 ≤ Q → (Q : ℝ) ≤ xN N ^ c₁ →
      ∃ (j : ℕ) (t : ℝ), 1 ≤ j ∧ j < N ∧ 2 * 3 ^ (2 * j + 1) ≤ Q ^ 2 ∧ 0 < t ∧
        ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) * (4 * (Q : ℝ) ^ 3 * (C * (3 : ℝ) ^ (-ψ * (N : ℝ))) +
              4 * (Q : ℝ) ^ 2 * (Nat.log 2 (H * 3 ^ (2 * N + 1)) : ℝ)) +
            t⁻¹ ^ 3 * (4 * (Q : ℝ) ^ 3 * Omega3.mw4 3 g3 ^ j)) ≤
          C' * ((N : ℝ) + 1) * (Q : ℝ) ^ (-((1 - p) / 24))

/-- Q05. Summation over dyadic blocks. -/
def ItemQ05 : Prop :=
  ∀ (F : ℕ → ℕ → ℝ) (c₀ c₁ C' η₁ : ℝ), (∀ N p, 0 ≤ F N p) → 0 < c₀ → c₀ < c₁ → c₁ < 1 / 2 → 0 ≤ C' → 0 < η₁ →
    (∀ N Q : ℕ, 9 ≤ Q → (Q : ℝ) ≤ xN N ^ c₁ →
      ∑ p ∈ primesIn Q, F N p ≤ C' * ((N : ℝ) + 1) * (Q : ℝ) ^ (-η₁)) →
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∑ p ∈ (Icc 1 ⌊xN N ^ c₁⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ c₀ < (p : ℝ)), F N p ≤ xN N ^ (-η)

/-! ## O. The sieve -/

/-- O01. `0 ≤ weight ≤ (2/5)^(N+1)`, and `10^(N+1) · weight` is an integer. -/
def ItemO01 : Prop :=
  ∀ N n : ℕ, 0 ≤ palWeight N n ∧ palWeight N n ≤ (2 / 5 : ℝ) ^ (N + 1) ∧
    ∃ m : ℕ, (10 : ℝ) ^ (N + 1) * palWeight N n = m

/-- O02. The error terms are smaller than the main term. -/
def ItemO02 : Prop :=
  ∀ a B c η : ℝ, 0 < a → 0 ≤ B → 0 < c → 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    B * Real.exp (-c * Real.sqrt (Real.log (xN N))) + xN N ^ (-η) ≤ a / Real.log (xN N)

/-- All items. -/
structure AllItems : Prop where
  G01 : ItemG01
  G02 : ItemG02
  G03 : ItemG03
  B01 : ItemB01
  B02 : ItemB02
  B03 : ItemB03
  B04 : ItemB04
  B05 : ItemB05
  B06 : ItemB06
  B07 : ItemB07
  B08 : ItemB08
  B09 : ItemB09
  C01 : ItemC01
  C02 : ItemC02
  L01 : ItemL01
  L02 : ItemL02
  L03 : ItemL03
  D01 : ItemD01
  D02 : ItemD02
  D03 : ItemD03
  Q01 : ItemQ01
  Q02 : ItemQ02
  Q03 : ItemQ03
  Q04 : ItemQ04
  Q05 : ItemQ05
  O01 : ItemO01
  O02 : ItemO02

end B3Level
