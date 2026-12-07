import B4Level.Defs

/-!
# The frozen statements: one `def ItemX : Prop` per item

Item `X` is proved in `B4Level/Items/X.lean` as `theorem B4Level.itemX : B4Level.ItemX`. Nothing here is assumed. Where an
item needs another one, that item occurs as an explicit hypothesis (`ItemY → ...`), and the skeleton supplies it.
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B4Level

open B3Block (box)

/-! ## G. The digit weights -/

/-- G01. Facts about the weights: a digit weight, `g(0), g(1) > 0`, all `≤ 3/10`, fourth moment at most `4^(-6/5)`
(exactly 939/5000; this is `θ_w > 1/5`, `ψ_w(4) = 1.2064`). -/
def ItemG01 : Prop :=
  Omega3.IsDigitWeight 4 g4 ∧ 0 < g4 0 ∧ 0 < g4 1 ∧ (∀ a, g4 a ≤ 3 / 10) ∧
    Omega3.mw4 4 g4 ≤ (4 : ℝ) ^ (-(1 + 1 / 5) : ℝ)

/-- G03. Only the digits at the block positions are kept (`M` blocks of length `K` flush against the centre). -/
def ItemG03 : Prop :=
  ItemG01 → ∀ (K M N : ℕ) (α : ℝ), M * K ≤ N →
    ‖Omega3.fg 4 g4 N α‖ ≤
      ∏ m : Fin M, ∏ i : Fin K, ‖Omega3.Gg 4 g4 ((palC N (N - M * K + m * K + i) : ℝ) * α)‖

/-! ## R. Carries -/

/-- R01. In base 4 the only carry relation is `u = 0`, so `ν(M) = μ(0)^M`. -/
def ItemR01 : Prop :=
  NoCarry → ∀ (H K N M : ℕ) (μ : (Fin K → ℤ) → ℝ), H ≤ 12 → M * K ≤ N → carNu H K μ N M = μ 0 ^ M

/-! ## B. The block -/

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
    |carW K N M u| ≤ (H : ℤ) * 4 ^ (2 * N + 1)

/-- B07. The average of `Π_N` over all fractions with denominators in a set (T09 2.2, small values): diagonal `ν`, off-diagonal at most
`max q · Td`. -/
def ItemB07 : Prop :=
  ItemB05 → ItemB06 → ∀ (H K N M : ℕ) (μ : (Fin K → ℤ) → ℝ), M * K ≤ N → IsLaw H K μ →
    ∀ (Qs : Finset ℕ) (β Td : ℝ), (∀ q ∈ Qs, 1 ≤ q) → 0 ≤ Td →
    (∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 4 ^ (2 * N + 1) → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    ∑ q ∈ Qs, ∑ h ∈ range q, blockP H K μ N M ((h : ℝ) / q + β) ≤
      (∑ q ∈ Qs, (q : ℝ)) * carNu H K μ N M + ((Qs.sup id : ℕ) : ℝ) * Td

/-- B09. `M = ⌊N/K⌋` blocks cover all but fewer than `K` digits. -/
def ItemB09 : Prop :=
  ∀ (K N : ℕ) (ψ : ℝ), 1 ≤ K → 0 ≤ ψ →
    (4 : ℝ) ^ (-ψ * ((K : ℝ) * ((N / K : ℕ) : ℝ))) ≤ (4 : ℝ) ^ (ψ * (K : ℝ)) * (4 : ℝ) ^ (-ψ * (N : ℝ))

/-! ## C. From the majorant to TL1 (T09 2.2) -/

/-- C01. One dyadic block of moduli: cut at height `t`, small values by `P`, large values by the fourth moment. -/
def ItemC01 : Prop :=
  ItemG01 → Omega3.Lemma29wStmt →
  ∀ (N H : ℕ) (p V : ℝ) (P : ℝ → ℝ), 0 < p → p < 1 → MajAt N H p V P →
  ∀ (D j : ℕ) (β t Td : ℝ), 1 ≤ D → 1 ≤ j → j ≤ N → 0 < t → 0 ≤ V → 0 ≤ Td →
    (∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 4 ^ (2 * N + 1) →
      (((Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    Omega3.blockL1 4 g4 N D β ≤
      t ^ (1 - p) * (2 * (D : ℝ) ^ 2 * V + 2 * D * Td) +
        t⁻¹ ^ 3 * (6 * (4 * (D : ℝ) ^ 2 + 8 * (4 : ℝ) ^ (2 * j)) * Omega3.mw4 4 g4 ^ j)

/-- C02. TL1 from the majorant, with explicit conditions on `κ` (Omega3's item L10 with `b = 4`, `lA = 0`, `θ_w = 1/5`). -/
def ItemC02 : Prop :=
  ItemG01 → Omega3.Lemma29wStmt → ItemC01 →
  ∀ (H : ℕ) (p ψ C θ θ₀ κ : ℝ), 0 < p → p < 1 → 0 ≤ C → 0 < κ → 0 < θ₀ → θ₀ < θ → θ < 1 / 2 →
    2 * θ + 2 * κ < ψ + (1 - p) * (2 * θ * (1 / 5) - 2 * κ) / 3 →
    2 * κ < (1 - p) * (2 * θ₀ * (1 / 5) - 2 * κ) / 3 →
    MajStmt H p ψ C → Omega3.TL1w 4 g4 θ κ θ₀

/-! ## L. From TL1 to the level (Lemma W_w) -/

/-- L01. The Farey total up to `x^θ` is at most `exp(-c √log x)` (Omega3's item L15 with its true saving). -/
def ItemL01 : Prop :=
  ItemG01 → ∀ θ κ : ℝ, 0 < θ → θ < 1 / 2 → 0 < κ → Omega3.LemmaKStmt 4 g4 → Omega3.SSStmt 4 g4 θ κ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < Palprimes.bigB 4,
      Omega3.FareyW 4 g4 N ⌊Omega3.xx 4 N ^ θ⌋₊ ((k : ℝ) / (Palprimes.bigB 4 : ℝ)) ≤
        Real.exp (-c * Real.sqrt (Real.log (Omega3.xx 4 N)))

/-- L02. Regrouping for all moduli coprime to 60, squarefree or not (Omega3's item L14 for `levelAll`). -/
def ItemL02 : Prop :=
  ∀ (N D : ℕ) (Kt : ℝ),
    (∀ k < Palprimes.bigB 4, Omega3.FareyW 4 g4 N D ((k : ℝ) / (Palprimes.bigB 4 : ℝ)) ≤ Kt) →
    levelAll N D ≤ ((Palprimes.bigB 4).divisors.card : ℝ) * (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ω e / e) * Kt

/-- L03. The harmonic factor and the number of divisors of 60 are absorbed by the exponential. -/
def ItemL03 : Prop :=
  ∀ θ c : ℝ, 0 < θ → θ < 1 / 2 → 0 < c → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ((Palprimes.bigB 4).divisors.card : ℝ) * (∑ e ∈ Icc 1 ⌊xN N ^ θ⌋₊, (3 : ℝ) ^ ω e / e) *
        Real.exp (-c * Real.sqrt (Real.log (xN N))) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log (xN N)))

/-! ## D. Digit strings and palindromes -/

/-- D03. The weighted count over digit strings is the weighted count over palindromes. -/
def ItemD03 : Prop := ∀ N q : ℕ, Omega3.AW 4 g4 N q = wA N q

/-! ## Q. Squares of primes (R10 6.2, R11 5) -/

/-- Q01. Fourier upper bound without the condition `(n, 60) = 1`. -/
def ItemQ01 : Prop :=
  ItemG01 → ∀ N q : ℕ, 1 ≤ q →
    Omega3.AW 4 g4 N q ≤ (q : ℝ)⁻¹ * ∑ h ∈ range q, ‖Omega3.fg 4 g4 N ((h : ℝ) / q)‖

/-- Q02. At most `log₂(H x)` primes have their squares dividing a nonzero `|w| ≤ H x`. -/
def ItemQ02 : Prop :=
  ∀ (Y Q : ℕ) (w : ℤ), w ≠ 0 → |w| ≤ (Y : ℤ) →
    (((primesIn Q).image (fun p => p ^ 2)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card ≤ Nat.log 2 Y

/-- Q03. One dyadic block of primes. -/
def ItemQ03 : Prop :=
  ItemG01 → ItemQ01 → ItemQ02 → Omega3.SqParsevalStmt →
  ∀ (N H : ℕ) (p V : ℝ) (P : ℝ → ℝ), 0 < p → p < 1 → 0 ≤ V → MajAt N H p V P →
  ∀ (Q j : ℕ) (t : ℝ), 5 ≤ Q → 1 ≤ j → j < N → 2 * 4 ^ (2 * j + 1) ≤ Q ^ 2 → 0 < t →
    ∑ r ∈ primesIn Q, Omega3.AW 4 g4 N (r ^ 2) ≤
      ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) * (4 * (Q : ℝ) ^ 3 * V + 4 * (Q : ℝ) ^ 2 * (Nat.log 2 (H * 4 ^ (2 * N + 1)) : ℝ)) +
        t⁻¹ ^ 3 * (4 * (Q : ℝ) ^ 3 * Omega3.mw4 4 g4 ^ j))

/-- Q04. Numerics of one block: `j = ⌊log₄ Q⌋ - 1`, `t = Q^(-1/24)`. -/
def ItemQ04 : Prop :=
  ItemG01 → ∀ (H : ℕ) (p ψ C c₁ : ℝ), 0 < p → p < 1 → 0 ≤ C → 0 < c₁ → c₁ < 1 / 2 → 2 * c₁ < ψ →
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N Q : ℕ, 16 ≤ Q → (Q : ℝ) ≤ xN N ^ c₁ →
      ∃ (j : ℕ) (t : ℝ), 1 ≤ j ∧ j < N ∧ 2 * 4 ^ (2 * j + 1) ≤ Q ^ 2 ∧ 0 < t ∧
        ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) * (4 * (Q : ℝ) ^ 3 * (C * (4 : ℝ) ^ (-ψ * (N : ℝ))) +
              4 * (Q : ℝ) ^ 2 * (Nat.log 2 (H * 4 ^ (2 * N + 1)) : ℝ)) +
            t⁻¹ ^ 3 * (4 * (Q : ℝ) ^ 3 * Omega3.mw4 4 g4 ^ j)) ≤
          C' * ((N : ℝ) + 1) * (Q : ℝ) ^ (-((1 - p) / 24))

/-- Q05. Summation over dyadic blocks. -/
def ItemQ05 : Prop :=
  ∀ (F : ℕ → ℕ → ℝ) (c₀ c₁ C' η₁ : ℝ), (∀ N p, 0 ≤ F N p) → 0 < c₀ → c₀ < c₁ → c₁ < 1 / 2 → 0 ≤ C' → 0 < η₁ →
    (∀ N Q : ℕ, 16 ≤ Q → (Q : ℝ) ≤ xN N ^ c₁ →
      ∑ p ∈ primesIn Q, F N p ≤ C' * ((N : ℝ) + 1) * (Q : ℝ) ^ (-η₁)) →
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∑ p ∈ (Icc 1 ⌊xN N ^ c₁⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ c₀ < (p : ℝ)), F N p ≤ xN N ^ (-η)

/-! ## O. The sieve -/

/-- O01. `0 ≤ weight ≤ (3/10)^(N+1)`, and `10^(N+1) · weight` is an integer. -/
def ItemO01 : Prop :=
  ∀ N n : ℕ, 0 ≤ palWeight N n ∧ palWeight N n ≤ (3 / 10 : ℝ) ^ (N + 1) ∧
    ∃ m : ℕ, (10 : ℝ) ^ (N + 1) * palWeight N n = m

/-- O02. The error terms are smaller than the main term. -/
def ItemO02 : Prop :=
  ∀ a B c η : ℝ, 0 < a → 0 ≤ B → 0 < c → 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    B * Real.exp (-c * Real.sqrt (Real.log (xN N))) + xN N ^ (-η) ≤ a / Real.log (xN N)

/-- All items. -/
structure AllItems : Prop where
  G01 : ItemG01
  G03 : ItemG03
  R01 : ItemR01
  B04 : ItemB04
  B05 : ItemB05
  B06 : ItemB06
  B07 : ItemB07
  B09 : ItemB09
  C01 : ItemC01
  C02 : ItemC02
  L01 : ItemL01
  L02 : ItemL02
  L03 : ItemL03
  D03 : ItemD03
  Q01 : ItemQ01
  Q02 : ItemQ02
  Q03 : ItemQ03
  Q04 : ItemQ04
  Q05 : ItemQ05
  O01 : ItemO01
  O02 : ItemO02

end B4Level
