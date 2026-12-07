import KappaP.Defs
import B3High.Statements
import B4Block.Statements

/-!
# The frozen statements: one `def ItemX : Prop` per item

Item `X` is proved in `KappaP/Items/X.lean` as `theorem KappaP.itemX : KappaP.ItemX`. Nothing here is assumed. Where an item
needs another one, that statement occurs as an explicit hypothesis (`ItemY → ...`) and `Final.lean` supplies it.
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace KappaP

open Palprimes (ee cK bigB redRes)
open KappaOmega2 (xx Gg mw4 IsDigitWeight Mmid trigEval KmidStmt recGKR recPK recHK recTauK)
open B3Block (box)
open B3Level (IsLaw)

/-! ## A. The abstract part: a family of laws gives `Ω ≤ 2` -/

/-- A01. Large sieve with the fourth power. -/
def ItemA01 : Prop :=
  ∀ (b e X D : ℕ) (β : ℝ) (a : ℕ → ℝ), 2 ≤ b → 1 ≤ D → (∀ n, 0 ≤ a n) →
    ∑ d ∈ (Ico D (2 * D)).filter (fun d => Nat.Coprime d b), ∑ h ∈ redRes d,
        ‖Gg X a ((b : ℝ) ^ e * ((h : ℝ) / d + β))‖ ^ 4 ≤
      16 * ((D : ℝ) ^ 2 + X) * mw4 X a

/-- A02. One modulus, fourth power. -/
def ItemA02 : Prop :=
  ∀ (b e X q : ℕ) (β : ℝ) (a : ℕ → ℝ), 2 ≤ b → 1 ≤ q → Nat.Coprime q b → (∀ n, 0 ≤ a n) →
    ∑ h ∈ range q, ‖Gg X a ((b : ℝ) ^ e * ((h : ℝ) / q + β))‖ ^ 4 ≤ ((q : ℝ) + 4 * X) * mw4 X a

/-- A03. Average of a cosine sum over all fractions with denominators in `Qs`: diagonal and off-diagonal. -/
def ItemA03 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (c : ι → ℝ) (φ : ι → ℤ) (Y : ℝ) (Qs : Finset ℕ) (β Td : ℝ),
    (∀ i ∈ I, 0 ≤ c i) → (∀ i ∈ I, |(φ i : ℝ)| ≤ Y) → (∀ q ∈ Qs, 1 ≤ q) → 0 ≤ Td →
    (∀ w : ℤ, w ≠ 0 → |(w : ℝ)| ≤ Y → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    ∑ q ∈ Qs, ∑ h ∈ range q, ∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β)) ≤
      (∑ q ∈ Qs, (q : ℝ)) * ∑ i ∈ I with φ i = 0, c i + ((Qs.sup id : ℕ) : ℝ) * Td * ∑ i ∈ I, c i

/-- A04. One dyadic block of moduli: cut at height `t`. -/
def ItemA04 : Prop :=
  ItemA01 → ItemA03 → ∀ (b X D : ℕ) (F : ℝ → ℂ) (x p V A E β t Td : ℝ),
    2 ≤ b → 1 ≤ D → 0 < p → p < 1 → 0 < t → 0 ≤ V → 0 ≤ A → 0 ≤ Td → CosMaj x F p V A → Win b F X E →
    (∀ w : ℤ, w ≠ 0 → |(w : ℝ)| ≤ A * x →
      (((Ico D (2 * D)).filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    blockF b F D β ≤ t ^ (1 - p) * (2 * (D : ℝ) ^ 2 * V + 2 * D * Td * A) +
      t⁻¹ ^ 3 * (16 * ((D : ℝ) ^ 2 + X) * E)

/-- A05. One dyadic block of squares of primes: cut at height `t`. -/
def ItemA05 : Prop :=
  ItemA02 → ItemA03 → ∀ (b X Q : ℕ) (F : ℝ → ℂ) (x p V A E t Td : ℝ),
    2 ≤ b → b < Q → 0 < p → p < 1 → 0 < t → 0 ≤ V → 0 ≤ A → 0 ≤ Td → CosMaj x F p V A → Win b F X E →
    (∀ w : ℤ, w ≠ 0 → |(w : ℝ)| ≤ A * x →
      (((primesIn Q).filter (fun r : ℕ => ((r ^ 2 : ℕ) : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    sqBlock F Q ≤ ((Q : ℝ) ^ 2)⁻¹ * (t ^ (1 - p) * (4 * (Q : ℝ) ^ 3 * V + 4 * (Q : ℝ) ^ 2 * Td * A) +
      t⁻¹ ^ 3 * (Q * (4 * (Q : ℝ) ^ 2 + 4 * X) * E))

/-- A16. At most `C Y^ε` moduli divide a nonzero integer `|w| ≤ Y` (divisor bound). -/
def ItemA16 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ) (Qs : Finset ℕ) (w : ℤ), w ≠ 0 → |(w : ℝ)| ≤ Y →
    ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ C * Y ^ ε

/-- A06. Power saving in the blocks of moduli: choose `t = x^(-ε)`, `Td` from the divisor bound. -/
def ItemA06 : Prop :=
  ItemA01 → ItemA03 → ItemA04 → ItemA16 → ∀ (b : ℕ) (a : ℕ → ℕ → ℝ), 2 ≤ b → FamMaj b a → FamWin b a → SaveLevel b a

/-- A07. Power saving in the blocks of squares. -/
def ItemA07 : Prop :=
  ItemA02 → ItemA03 → ItemA05 → ItemA16 → ∀ (b : ℕ) (a : ℕ → ℕ → ℝ), 2 ≤ b → FamMaj b a → FamWin b a → SaveSq b a

/-- A08. The Farey total, small moduli. -/
def ItemA08 : Prop := ∀ (b : ℕ) (a : ℕ → ℕ → ℝ), 2 ≤ b → FamSmall b a → SaveFareyLo b a

/-- A14. The Farey total, large moduli, by dyadic blocks. -/
def ItemA14 : Prop := ∀ (b : ℕ) (a : ℕ → ℕ → ℝ), 2 ≤ b → SaveLevel b a → SaveFareyHi b a

/-- A15. The Farey total, both ranges. -/
def ItemA15 : Prop := ∀ (b : ℕ) (a : ℕ → ℕ → ℝ), 2 ≤ b → SaveFareyLo b a → SaveFareyHi b a → SaveFarey b a

/-- A09. Regrouping: the remainder sum of the sieve from Farey totals. -/
def ItemA09 : Prop :=
  ∀ (b X D : ℕ) (a : ℕ → ℝ) (Kt : ℝ), 2 ≤ b → a 1 = 0 →
    (∀ k < bigB b, fareyF b (Gg X a) D k ≤ Kt) →
    Omega3.R2.levelSumB b (Sfam b X) a (∑ n ∈ Sfam b X, a n) D ≤
      ((bigB b).divisors.card : ℝ) * (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ω e / e) * Kt

/-- A10. The level in the form of the sieve. -/
def ItemA10 : Prop :=
  ItemA09 → ∀ (b : ℕ) (a : ℕ → ℕ → ℝ), 2 ≤ b → FamLaw b a → SaveFarey b a → LevelSmall b a

/-- A11. Upper bound for the mass of the multiples of `q`. -/
def ItemA11 : Prop :=
  ∀ (b X q : ℕ) (a : ℕ → ℝ), 1 ≤ q → (∀ n, 0 ≤ a n) →
    Omega3.R2.Ad (Sfam b X) a q ≤ (q : ℝ)⁻¹ * ∑ h ∈ range q, ‖Gg X a ((h : ℝ) / q)‖

/-- A12. The squares in the form of the sieve. -/
def ItemA12 : Prop :=
  ItemA11 → ∀ (b : ℕ) (a : ℕ → ℕ → ℝ), 2 ≤ b → FamLaw b a → SaveSq b a → SquaresSmall b a

/-- A13. The sieve (`Omega3.R2.item_AbsCountR2`, proved in `KappaP/R2Sieve.lean`). -/
def ItemA13 : Prop :=
  Omega3.R2.Item_AbsCountR2 → ∀ (b : ℕ) (a : ℕ → ℕ → ℝ), 2 ≤ b → FamLaw b a → FamMass b a → LevelSmall b a →
    SquaresSmall b a → FamGood b a

/-! ## D. Digit laws -/

/-- D01. The transform of a digit law is a product. -/
def ItemD01 : Prop :=
  ∀ (j X : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ), (∀ t ∈ dbox j B, dval j c t < X) →
    ∀ α : ℝ, Gg X (dlaw j B c g) α = ∏ i ∈ range j, Gg (B i) (g i) ((c i : ℝ) * α)

/-- D02. A digit law is a law. -/
def ItemD02 : Prop :=
  ∀ (j X : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ), (∀ t ∈ dbox j B, dval j c t < X) →
    (∀ i < j, IsDigitWeight (B i) (g i)) → IsDigitWeight X (dlaw j B c g)

/-- D06. The self-convolution of a digit law is a digit law with digits `0 ≤ t_i < 2B_i - 1`. -/
def ItemD06 : Prop :=
  ∀ (j X : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ), (∀ t ∈ dbox j B, dval j c t < X) →
    ∀ s : ℕ, conv2 X (dlaw j B c g) s = dlaw j (fun i => 2 * B i - 1) c (fun i => conv2 (B i) (g i)) s

/-- D03. Without additive relations the energy is the product of the energies. -/
def ItemD03 : Prop :=
  ItemD06 → ∀ (j X : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ), (∀ t ∈ dbox j B, dval j c t < X) → NoRel j B c →
    mw4 X (dlaw j B c g) ≤ ∏ i ∈ range j, mw4 (B i) (g i)

/-- The conclusion of D03. -/
def EnergyD : Prop :=
  ∀ (j X : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ), (∀ t ∈ dbox j B, dval j c t < X) → NoRel j B c →
    mw4 X (dlaw j B c g) ≤ ∏ i ∈ range j, mw4 (B i) (g i)

/-- D07. Lower bound for the mass of `S`, by varying the digit `i₀` alone. -/
def ItemD07 : Prop :=
  ∀ (j : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (i₀ : Fin j) (S : Finset ℕ) (ρ₀ : ℝ) (T : Finset (Fin j → ℕ)),
    (∀ i < j, IsDigitWeight (B i) (g i)) → T ⊆ dbox j B →
    (∀ t ∈ T, ∀ w ∈ range (B i₀), Function.update t i₀ w ∈ T) →
    (∀ t ∈ T, ρ₀ ≤ ∑ w ∈ range (B i₀), if dval j c (Function.update t i₀ w) ∈ S then g i₀ w else 0) →
    ρ₀ * ∑ t ∈ T, ∏ i : Fin j, g i (t i) ≤ ∑ n ∈ S, dlaw j B c g n

/-- D04. The two uniform laws. -/
def ItemD04 : Prop :=
  ∀ W : ℕ, 1 ≤ W →
    (∀ t : ℝ, ‖Gg W (unifW W) t‖ = ‖Mmid W t‖) ∧ (∀ t : ℝ, ‖Gg (2 * W) (hiW W) t‖ = ‖Mmid W t‖) ∧
    IsDigitWeight W (unifW W) ∧ IsDigitWeight (2 * W) (hiW W) ∧
    mw4 W (unifW W) ≤ 1 / (W : ℝ) ∧ mw4 (2 * W) (hiW W) ≤ 1 / (W : ℝ)

/-- D05. The kernel of a free block at a fraction that is not an integer. -/
def ItemD05 : Prop :=
  ∀ b W e q h k : ℕ, 2 ≤ b → 1 ≤ W → 2 ≤ q → Nat.Coprime q (bigB b) → Nat.Coprime h q →
    ‖Mmid W ((b : ℝ) ^ e * ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ)))‖ ≤ (q : ℝ) * (bigB b : ℝ) / W

/-! ## M. Cosine sums -/

/-- M01. A cosine sum times a cosine polynomial. -/
def ItemM01 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (c : ι → ℝ) (φ : ι → ℤ) (S : ℕ) (κ : ℕ → ℝ) (E : ℤ) (α : ℝ),
    (∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * α)) * trigEval S κ ((E : ℝ) * α) =
      ∑ q ∈ I ×ˢ sint S, (c q.1 * κ q.2.natAbs) * Real.cos (2 * Real.pi * ((φ q.1 + q.2 * E : ℤ) : ℝ) * α)

/-- M02. The product of `M` blocks as one cosine sum (`B3Level` items G03 and B04 in base `b`). -/
def ItemM02 : Prop :=
  ∀ (b H K M : ℕ) (g : ℕ → ℝ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ) (C : ℕ → ℕ) (α : ℝ), 0 < p → IsLaw H K μ →
    BMajor b g H K p μ →
    (∏ j ∈ range (M * K), ‖Gg b g ((C j : ℝ) * α)‖) ^ p ≤
      ∑ u ∈ ubox H K M, (∏ m, μ (u m)) * Real.cos (2 * Real.pi * (uform C u : ℝ) * α)

/-! ## K. T1: the law of the κ-palindromes -/

/-- K01. Every value has at most `2N+1` digits. -/
def ItemK01 : Prop := ∀ b N : ℕ, 3 ≤ b → ∀ t ∈ dbox (mK N + 1) (kB b N), dval (mK N + 1) (kC b N) t < b ^ (2 * N + 1)

/-- K02. It is a family of laws. -/
def ItemK02 : Prop :=
  ItemD02 → ItemD04 → ItemK01 → ∀ (b : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g → FamLaw b (aK b g)

/-- K03. The transform. -/
def ItemK03 : Prop :=
  ItemD01 → ItemD04 → ItemK01 → ∀ (b N : ℕ) (g : ℕ → ℝ) (α : ℝ), 3 ≤ b →
    ‖Gg (b ^ (2 * N + 1)) (aK b g N) α‖ =
      (∏ k ∈ range (mK N), ‖Gg b g ((cK b N k : ℝ) * α)‖) * ‖Mmid (WK b N) ((b : ℝ) ^ mK N * α)‖

/-- The conclusion of K03, as a hypothesis of later items. -/
def TransfK : Prop :=
  ∀ (b N : ℕ) (g : ℕ → ℝ) (α : ℝ), 3 ≤ b →
    ‖Gg (b ^ (2 * N + 1)) (aK b g N) α‖ =
      (∏ k ∈ range (mK N), ‖Gg b g ((cK b N k : ℝ) * α)‖) * ‖Mmid (WK b N) ((b : ℝ) ^ mK N * α)‖

/-- K04. Small moduli, by the middle block. -/
def ItemK04 : Prop :=
  TransfK → ItemD05 → ∀ (b : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g → FamSmall b (aK b g)

/-- K05. The window of the `j` innermost mirrored positions and the middle. -/
def ItemK05 : Prop :=
  TransfK → ItemD01 → EnergyD → ItemD04 → ∀ (b N j : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g →
    mw4 b g ≤ 1 / (b : ℝ) → j < mK N →
    Win b (Gg (b ^ (2 * N + 1)) (aK b g N)) (WK b N * b ^ (2 * j)) ((1 / (b : ℝ)) ^ j / (WK b N : ℝ))

/-- The conclusion of K05. -/
def WinK : Prop :=
  ∀ (b N j : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g → mw4 b g ≤ 1 / (b : ℝ) → j < mK N →
    Win b (Gg (b ^ (2 * N + 1)) (aK b g N)) (WK b N * b ^ (2 * j)) ((1 / (b : ℝ)) ^ j / (WK b N : ℝ))

/-- K06. The choice of `j` for every size of moduli (numerics). -/
def ItemK06 : Prop :=
  WinK → ∀ (b : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g → mw4 b g ≤ 1 / (b : ℝ) → FamWin b (aK b g)

/-- K07. Lemma R' (R1B 1.4). -/
def ItemK07 : Prop :=
  ∀ (b n ℓ : ℕ) (H : ℤ) (t : ℕ → ℤ) (s : ℤ), 3 ≤ b → H ≤ ((b : ℤ) - 1) ^ 2 * ((b : ℤ) + 1) → (∀ i, |t i| ≤ H) →
    2 * ((b : ℤ) ^ 2 - 1) < (b : ℤ) ^ ℓ → 2 * |s| ≤ (b : ℤ) ^ ℓ →
    ∑ i ∈ range n, t i * ((b : ℤ) ^ i + (b : ℤ) ^ (ℓ + 2 * n - 1 - i)) + s * (b : ℤ) ^ n = 0 →
    s = 0 ∧ ∑ i ∈ range n, t i * (b : ℤ) ^ i = 0 ∧ ∑ i ∈ range n, t i * (b : ℤ) ^ (n - 1 - i) = 0

/-- K08. Frequency 0 forces `s = 0` and a carry relation of the blocks. -/
def ItemK08 : Prop :=
  ItemK07 → ∀ (b H K M N : ℕ) (u : Fin M → Fin K → ℤ) (s : ℤ), 3 ≤ b → H ≤ (b - 1) ^ 2 * (b + 1) → M * K ≤ mK N →
    2 * b ^ 2 ≤ WK b N → u ∈ ubox H K M → 2 * |s| ≤ (WK b N : ℤ) → freqK b N K M (u, s) = 0 → s = 0 ∧ palW b u = 0

/-- The conclusion of K08. -/
def RelK : Prop :=
  ∀ (b H K M N : ℕ) (u : Fin M → Fin K → ℤ) (s : ℤ), 3 ≤ b → H ≤ (b - 1) ^ 2 * (b + 1) → M * K ≤ mK N →
    2 * b ^ 2 ≤ WK b N → u ∈ ubox H K M → 2 * |s| ≤ (WK b N : ℤ) → freqK b N K M (u, s) = 0 → s = 0 ∧ palW b u = 0

/-- K09. Size of the frequencies. -/
def ItemK09 : Prop :=
  ∀ (b H K M N S : ℕ), 3 ≤ b → M * K ≤ mK N → 2 * S < WK b N → ∀ q ∈ ubox H K M ×ˢ sint S,
    |(freqK b N K M q : ℝ)| ≤ 100 * ((H : ℝ) + 1) * xx b N

/-- K10. The majorant at length `N`. -/
def ItemK10 : Prop :=
  TransfK → RelK → ItemK09 → ItemM01 → ItemM02 → KmidStmt →
  ∀ (b H K M N : ℕ) (g : ℕ → ℝ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ), 3 ≤ b → IsDigitWeight b g →
    H ≤ (b - 1) ^ 2 * (b + 1) → 1 / 2 ≤ p → p < 1 → IsLaw H K μ → BMajor b g H K p μ → M * K ≤ mK N →
    2 * b ^ 2 ≤ WK b N →
    CosMaj (xx b N) (Gg (b ^ (2 * N + 1)) (aK b g N)) p
      (100 * (1 + Real.log (WK b N)) * (WK b N : ℝ) ^ (-p) * nuP b H K μ M) (100 * ((H : ℝ) + 1))

/-- The conclusion of K10. -/
def MajK : Prop :=
  ∀ (b H K M N : ℕ) (g : ℕ → ℝ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ), 3 ≤ b → IsDigitWeight b g →
    H ≤ (b - 1) ^ 2 * (b + 1) → 1 / 2 ≤ p → p < 1 → IsLaw H K μ → BMajor b g H K p μ → M * K ≤ mK N →
    2 * b ^ 2 ≤ WK b N →
    CosMaj (xx b N) (Gg (b ^ (2 * N + 1)) (aK b g N)) p
      (100 * (1 + Real.log (WK b N)) * (WK b N : ℝ) ^ (-p) * nuP b H K μ M) (100 * ((H : ℝ) + 1))

/-- K11. The majorant has zero-mass below `x^(-85/167-δ)` (numerics, `M = ⌊m/K⌋`). -/
def ItemK11 : Prop :=
  MajK → ∀ (b H K : ℕ) (g : ℕ → ℝ) (p ρ : ℝ), 3 ≤ b → IsDigitWeight b g → GoodPar b H K p ρ → BlockP b g H K p ρ →
    FamMaj b (aK b g)

/-- K12. A positive proportion is coprime to `b³ - b`. -/
def ItemK12 : Prop :=
  ItemD04 → ItemD07 → ItemK01 → ∀ (b : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g → 0 < g 1 → FamMass b (aK b g)

/-- K15. The integers with positive weight, written out. -/
def ItemK15 : Prop :=
  ∀ (b N n : ℕ) (g : ℕ → ℝ), aK b g N n ≠ 0 → ∃ (d : ℕ → ℕ) (w : ℕ), (∀ k < mK N, d k < b) ∧ w < WK b N ∧
    n = ∑ k ∈ range (mK N), d k * cK b N k + w * b ^ mK N

/-- K13. The law sits on κ-palindromes. -/
def ItemK13 : Prop :=
  ItemK15 → ∀ (b N n : ℕ) (g : ℕ → ℝ), 3 ≤ b → 100 ≤ N → aK b g N n ≠ 0 → Nat.Coprime n (bigB b) → n ∈ kpiStar b N

/-- K14. Every integer has weight at most `2^(-m) / W`. -/
def ItemK14 : Prop :=
  ∀ (b N n : ℕ) (g : ℕ → ℝ), 3 ≤ b → (∀ a, 0 ≤ g a) → (∀ a, g a ≤ 1 / 2) →
    aK b g N n ≤ (1 / 2 : ℝ) ^ mK N / (WK b N : ℝ)

/-! ## N. T2: the law of the near-palindromes -/

/-- N01. Every value is below `b^(2N+1)`. -/
def ItemN01 : Prop :=
  ∀ b N : ℕ, 3 ≤ b → 4 ≤ N → ∀ t ∈ dbox (nN N + 2) (nB b N), dval (nN N + 2) (nC b N) t < b ^ (2 * N + 1)

/-- N16. The integers with positive weight, written out. -/
def ItemN16 : Prop :=
  ∀ (b N n : ℕ) (g : ℕ → ℝ), 4 ≤ N → aN b g N n ≠ 0 → ∃ (v w : ℕ) (d : ℕ → ℕ), v < VN b N ∧ VN b N ≤ w ∧ w < 2 * VN b N ∧
    (∀ k ∈ Icc 1 (nN N), d k < b) ∧
    n = v + b ^ fN N * (∑ k ∈ Icc 1 (nN N), d k * cK b (nN N) k) + w * b ^ (2 * N + 1 - fN N)

/-- The support of the law: exactly `2N+1` digits, palindrome except for the lowest `f` digits. -/
def SuppN : Prop :=
  ∀ (b N n : ℕ) (g : ℕ → ℝ), 3 ≤ b → 4 ≤ N → aN b g N n ≠ 0 →
    b ^ (2 * N) ≤ n ∧ n < b ^ (2 * N + 1) ∧ PalExcept b (fN N) n

/-- N17. Existence of the palindrome: the high end `w` (leading digit 1) is mirrored onto the low end. -/
def ItemN17 : Prop :=
  ∀ (b N w : ℕ) (d : ℕ → ℕ), 3 ≤ b → 4 ≤ N → VN b N ≤ w → w < 2 * VN b N → (∀ k ∈ Icc 1 (nN N), d k < b) →
    ∃ v : ℕ, v < b ^ fN N ∧
      (Nat.digits b (v + b ^ fN N * (∑ k ∈ Icc 1 (nN N), d k * cK b (nN N) k) + w * b ^ (2 * N + 1 - fN N))).reverse =
        Nat.digits b (v + b ^ fN N * (∑ k ∈ Icc 1 (nN N), d k * cK b (nN N) k) + w * b ^ (2 * N + 1 - fN N))

/-- N02. The support. -/
def ItemN02 : Prop := ItemN01 → ItemN16 → ItemN17 → SuppN

/-- N03. It is a family of laws. -/
def ItemN03 : Prop :=
  ItemD02 → ItemD04 → ItemN01 → SuppN → ∀ (b : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g → FamLaw b (aN b g)

/-- N04. The transform. -/
def ItemN04 : Prop :=
  ItemD01 → ItemD04 → ItemN01 → ∀ (b N : ℕ) (g : ℕ → ℝ) (α : ℝ), 3 ≤ b → 4 ≤ N →
    ‖Gg (b ^ (2 * N + 1)) (aN b g N) α‖ =
      (∏ k ∈ Icc 1 (nN N), ‖Gg b g (((b ^ fN N * cK b (nN N) k : ℕ) : ℝ) * α)‖) * ‖Mmid (VN b N) α‖ *
        ‖Mmid (VN b N) ((b : ℝ) ^ (2 * N + 1 - fN N) * α)‖

/-- The conclusion of N04. -/
def TransfN : Prop :=
  ∀ (b N : ℕ) (g : ℕ → ℝ) (α : ℝ), 3 ≤ b → 4 ≤ N →
    ‖Gg (b ^ (2 * N + 1)) (aN b g N) α‖ =
      (∏ k ∈ Icc 1 (nN N), ‖Gg b g (((b ^ fN N * cK b (nN N) k : ℕ) : ℝ) * α)‖) * ‖Mmid (VN b N) α‖ *
        ‖Mmid (VN b N) ((b : ℝ) ^ (2 * N + 1 - fN N) * α)‖

/-- N05. Small moduli, by the low end. -/
def ItemN05 : Prop :=
  TransfN → ItemD05 → ∀ (b : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g → FamSmall b (aN b g)

/-- N06. The window of the `j` innermost core positions. -/
def ItemN06 : Prop :=
  TransfN → ItemD01 → EnergyD → ∀ (b N j : ℕ) (g : ℕ → ℝ), 3 ≤ b → 4 ≤ N → IsDigitWeight b g → j < nN N →
    Win b (Gg (b ^ (2 * N + 1)) (aN b g N)) (b ^ (2 * j + 1)) (mw4 b g ^ j)

/-- N07. The whole law has no additive relations (no carries between the ends and the core). -/
def ItemN07 : Prop := ∀ b N : ℕ, 3 ≤ b → 4 ≤ N → NoRel (nN N + 2) (nB b N) (nC b N)

/-- N08. The window of the whole law. -/
def ItemN08 : Prop :=
  ItemD02 → EnergyD → ItemD04 → ItemN01 → ItemN07 → ∀ (b N : ℕ) (g : ℕ → ℝ), 3 ≤ b → 4 ≤ N → IsDigitWeight b g →
    Win b (Gg (b ^ (2 * N + 1)) (aN b g N)) (b ^ (2 * N + 1)) (mw4 b g ^ nN N / (VN b N : ℝ) ^ 2)

/-- The conclusions of N06 and N08. -/
def WinN : Prop :=
  ∀ (b N : ℕ) (g : ℕ → ℝ), 3 ≤ b → 4 ≤ N → IsDigitWeight b g →
    (∀ j < nN N, Win b (Gg (b ^ (2 * N + 1)) (aN b g N)) (b ^ (2 * j + 1)) (mw4 b g ^ j)) ∧
    Win b (Gg (b ^ (2 * N + 1)) (aN b g N)) (b ^ (2 * N + 1)) (mw4 b g ^ nN N / (VN b N : ℝ) ^ 2)

/-- N09. The choice of the window for every size of moduli (numerics). -/
def ItemN09 : Prop :=
  WinN → ∀ (b : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g → mw4 b g < 1 / (b : ℝ) → FamWin b (aN b g)

/-- N10. Frequency 0 forces `s = s' = 0` and a carry relation of the blocks (4 core positions at each side are unused). -/
def ItemN10 : Prop :=
  ∀ (b H K M N : ℕ) (u : Fin M → Fin K → ℤ) (s s' : ℤ), 3 ≤ b → H ≤ (b - 1) ^ 2 * (b + 1) → 4 ≤ N → M * K + 4 ≤ nN N →
    u ∈ ubox H K M → 2 * |s| ≤ (VN b N : ℤ) → freqN b N K M ((u, s), s') = 0 → s = 0 ∧ s' = 0 ∧ palW b u = 0

/-- N11. Size of the frequencies. -/
def ItemN11 : Prop :=
  ∀ (b H K M N S : ℕ), 3 ≤ b → 4 ≤ N → M * K + 4 ≤ nN N → 2 * S < VN b N → ∀ q ∈ (ubox H K M ×ˢ sint S) ×ˢ sint S,
    |(freqN b N K M q : ℝ)| ≤ 10000 * ((H : ℝ) + 1) * xx b N

/-- N12. The majorant at length `N`. -/
def ItemN12 : Prop :=
  TransfN → ItemN10 → ItemN11 → ItemM01 → ItemM02 → KmidStmt →
  ∀ (b H K M N : ℕ) (g : ℕ → ℝ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ), 3 ≤ b → IsDigitWeight b g →
    H ≤ (b - 1) ^ 2 * (b + 1) → 1 / 2 ≤ p → p < 1 → IsLaw H K μ → BMajor b g H K p μ → 4 ≤ N → M * K + 4 ≤ nN N →
    16 ≤ VN b N →
    CosMaj (xx b N) (Gg (b ^ (2 * N + 1)) (aN b g N)) p
      ((100 * (1 + Real.log (VN b N)) * (VN b N : ℝ) ^ (-p)) ^ 2 * nuP b H K μ M) (10000 * ((H : ℝ) + 1))

/-- The conclusion of N12. -/
def MajN : Prop :=
  ∀ (b H K M N : ℕ) (g : ℕ → ℝ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ), 3 ≤ b → IsDigitWeight b g →
    H ≤ (b - 1) ^ 2 * (b + 1) → 1 / 2 ≤ p → p < 1 → IsLaw H K μ → BMajor b g H K p μ → 4 ≤ N → M * K + 4 ≤ nN N →
    16 ≤ VN b N →
    CosMaj (xx b N) (Gg (b ^ (2 * N + 1)) (aN b g N)) p
      ((100 * (1 + Real.log (VN b N)) * (VN b N : ℝ) ^ (-p)) ^ 2 * nuP b H K μ M) (10000 * ((H : ℝ) + 1))

/-- N13. The majorant has zero-mass below `x^(-85/167-δ)` (numerics, `M = ⌊(n-4)/K⌋`). -/
def ItemN13 : Prop :=
  MajN → ∀ (b H K : ℕ) (g : ℕ → ℝ) (p ρ : ℝ), 3 ≤ b → IsDigitWeight b g → GoodPar b H K p ρ → BlockP b g H K p ρ →
    FamMaj b (aN b g)

/-- N14. A positive proportion is coprime to `b³ - b` (by the low end alone). -/
def ItemN14 : Prop :=
  ItemD04 → ItemD07 → ItemN01 → SuppN → ∀ (b : ℕ) (g : ℕ → ℝ), 3 ≤ b → IsDigitWeight b g → FamMass b (aN b g)

/-- N15. Every integer has weight at most `2^(-n) / V²`. -/
def ItemN15 : Prop :=
  ∀ (b N n : ℕ) (g : ℕ → ℝ), 3 ≤ b → 4 ≤ N → (∀ a, 0 ≤ g a) → (∀ a, g a ≤ 1 / 2) →
    aN b g N n ≤ (1 / 2 : ℝ) ^ nN N / (VN b N : ℝ) ^ 2

/-! ## C. The blocks of the bases -/

/-- C01. Base 3: the weights `(3/10, 2/5, 3/10)`. -/
def ItemC01 : Prop := GoodG 3 B3Level.g3

/-- C02. Base 3: the block of `B3High.main` (degree 14, rate 0.6801), flattened to an exponent `p < 1`. -/
def ItemC02 : Prop :=
  B3High.MainTheorem → ∃ (K : ℕ) (p : ℝ), 1 ≤ K ∧ 999 / 1000 ≤ p ∧ p < 1 ∧ BlockP 3 B3Level.g3 14 K p (17 / 25)

/-- C03. Base 4: the weights `(1/5, 3/10, 3/10, 1/5)`. -/
def ItemC03 : Prop := GoodG 4 g4

/-- C04. Base 4: the block of `B4Block.main` (degree 6, exponent 0.999, rate 0.687). -/
def ItemC04 : Prop :=
  B4Block.MainB4p → B4Block.NoCarryB4 → ∃ K : ℕ, 1 ≤ K ∧ BlockP 4 g4 6 K (999 / 1000) (687 / 1000)

/-- C05. Bases `b ≥ 5`: the Fejér majorant of `KappaOmega2` is a block of length 1. -/
def ItemC05 : Prop :=
  ∀ (b : ℕ) (ρ : ℝ), 5 ≤ b → recTauK b 0 ≤ (b : ℝ) ^ (-ρ) → BlockP b (recGKR b) (recHK b) 1 (recPK b) ρ

/-- C06. Bases `b ≥ 5`: numerics, rate `27/40`. -/
def ItemC06 : Prop :=
  ∀ b : ℕ, 5 ≤ b → recTauK b 0 ≤ (b : ℝ) ^ (-(27 / 40 : ℝ)) ∧ GoodPar b (recHK b) 1 (recPK b) (27 / 40)

/-- C07. Bases `b ≥ 5`: the weights, with the strict inequality for the fourth moment. -/
def ItemC07 : Prop := ∀ b : ℕ, 5 ≤ b → GoodG b (recGKR b)

end KappaP
