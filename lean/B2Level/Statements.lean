import B2Level.Data
import B3High.Statements

/-!
# The frozen statements: the targets and one `def ItemX : Prop` per item

Item `X` is proved in `B2Level/Items/X.lean` as `theorem B2Level.itemX : B2Level.ItemX`. Nothing here is assumed. Where an item needs
another item, that item occurs as an explicit hypothesis (`ItemY → ...`) and the skeleton supplies it.
PF = `b2_o3_2026-12-07/r1a_b2_level/PROOF.txt`, R = `b3_block_2026-12-06/r10a_block_above_068/REPORT.txt`.
-/

set_option linter.style.longLine false

open Finset

namespace B2Level

/-! ## Targets -/

/-- **The level `157/500` in base 2**, word for word the conclusion of `Palprimes.level_theta` at `b = 2`, `θ = 157/500`. -/
def LevelB2 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ q ∈ (Icc 1 ⌊(((2 : ℕ) : ℝ) ^ (2 * N + 1)) ^ (157 / 500 : ℝ)⌋₊).filter (fun q => Nat.Coprime q (Palprimes.bigB 2)),
        (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors q) *
          |(Palprimes.countDvd (Palprimes.piStar 2 N) q : ℝ) - (#(Palprimes.piStar 2 N) : ℝ) / q|
      ≤ (#(Palprimes.piStar 2 N) : ℝ) / (Real.log (((2 : ℕ) : ℝ) ^ (2 * N + 1))) ^ 3

/-- The elementary form, for every `θ ≤ 0.314` (in particular for every `θ < 0.314`). -/
def LevelElem : Prop := ∀ θ : ℝ, θ ≤ 157 / 500 → LevelAt θ

/-- The hypothesis `hTL` of `Palprimes.level_theta` at `b = 2`, `θ = 157/500`, `κ = 10⁻⁸` (PF Theorem 1). -/
def TL1B2 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ R0 : ℕ, (((2 : ℕ) : ℝ) ^ N) ^ (47 / 100 : ℝ) ≤ R0 →
    (R0 : ℝ) ≤ (((2 : ℕ) : ℝ) ^ (2 * N + 1)) ^ (157 / 500 : ℝ) →
    ∀ Qs : Finset ℕ, (∀ q ∈ Qs, R0 ≤ q ∧ q ≤ 2 * R0 ∧ Nat.Coprime q 2) → ∀ β : ℝ,
      ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, Palprimes.Fprod 2 N ((h : ℝ) / q + β) ≤ R0 * (((2 : ℕ) : ℝ) ^ N) ^ (-kap0)

/-! ## A. The polynomials: `|P|² ≥ f`, in `s = cos(θ/2)` (generated) -/

/-- `Q s ≥ s` on `[0, 1]`. -/
def Majorises (Q : ℝ → ℝ) : Prop := ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s ≤ Q s

def ItemAP1 : Prop := Majorises QP1
def ItemAP2 : Prop := Majorises QP2
def ItemAP3 : Prop := Majorises QP3
def ItemAP4 : Prop := Majorises QP4
def ItemAP5 : Prop := Majorises QP5
def ItemAP6 : Prop := Majorises QP6
def ItemAP7 : Prop := Majorises QP7
def ItemAP8 : Prop := Majorises QP8

/-! ## D. The certificate passes the checker (by the kernel) -/

def ItemD01 : Prop := (certOK uniL.g cert1 && levsOK uniL.g cert1) = true
def ItemD02 : Prop := (certOK uniL.g cert2 && levsOK uniL.g cert2) = true
def ItemD03 : Prop := (certOK uniL.g cert3 && levsOK uniL.g cert3) = true
def ItemD04 : Prop := (certOK uniL.g cert4 && levsOK uniL.g cert4) = true
def ItemD05 : Prop := (certOK uniL.g cert5 && levsOK uniL.g cert5) = true
def ItemD06 : Prop := (certOK uniL.g cert6 && levsOK uniL.g cert6) = true
def ItemD07 : Prop := (certOK uniL.g cert7 && levsOK uniL.g cert7) = true
def ItemD08 : Prop := (certOK uniL.g cert8 && levsOK uniL.g cert8) = true

/-- D09. The universal level fits everything and is correct, its charge is `≤ 1.3`; some level has charge `≤ 0.01`. -/
def ItemD09 : Prop :=
  (uniOK uniL uniFns && levelOK uniL && decide (uniL.g ≤ 13000000) && levels.any (fun L => decide (L.g ≤ 100000))) = true

/-- D10. The table of transitions is that of the automaton. -/
def ItemD10 : Prop := rowsC = rowsN

/-! ## L. Soundness of the checker -/

/-- L03. `normOK` implies the norm condition (P2). -/
def ItemL03 : Prop :=
  B3High.ItemL01 → B3High.ItemL02 → ∀ (z : List ℤ) (lz : List ℕ) (P : ℕ) (phi : ℕ → ℤ), 10000 < P →
    lzOK z lz = true → normOK z lz P phi = true →
    B3Block.NormCond (H := 10) (zR z) (fun k => (phi (k : ℕ) : ℝ) / 10 ^ 10) th1 ((P : ℝ) / 10000)

/-- L04. The AM-GM bound for `ϱ_β(d)` (R 2.4 (A)). -/
def ItemL04 : Prop :=
  ∀ (z : List ℤ) (f : Fn) (d : ℕ) (β : Fin 11 → ℝ), 1 ≤ d → Prob β → SuppIn z β → posOK z f d = true →
    (f.s : ℝ) / 1000 * B3Block.rho (H := 10) β (d : ℤ) ≤ ∑ k : Fin 11, β k * ((ellN z f d (k : ℕ) : ℝ) / 10 ^ 10)

/-! ## C. Carries -/

/-- C01. A relation is an accepted run (PF 2.1). -/
def ItemC01 : Prop :=
  ∀ (N : ℕ) (u : Fin N → ℤ), ∑ k : Fin N, u k * palC N k = 0 →
    ∃ s, run (0, 0) (List.ofFn u) = some s ∧ Accepting s

/-- C02. Accepted runs with digits `|d| ≤ 10` stay inside the 119 relevant states (PF 2.1). -/
def ItemC02 : Prop :=
  ∀ (l : List ℤ) (s : ℤ × ℤ), (∀ d ∈ l, |d| ≤ 10) → run (0, 0) l = some s → Accepting s →
    runW (fun _ => 1) (0, 0) l = 1

/-- C15. Reading a concatenated word. -/
def ItemC15 : Prop :=
  ∀ (g : ℤ × ℤ → ℝ) (l l' : List ℤ) (s : ℤ × ℤ), runW g s (l ++ l') = runW (fun s' => runW g s' l') s l

/-- C16. `runW` is linear in the final weight. -/
def ItemC16 : Prop :=
  ∀ (ι : Type) (T : Finset ι) (c : ι → ℝ) (g : ι → ℤ × ℤ → ℝ) (l : List ℤ) (s : ℤ × ℤ),
    runW (fun s' => ∑ i ∈ T, c i * g i s') s l = ∑ i ∈ T, c i * runW (g i) s l

/-- C17. `runW` is monotone in the final weight on the relevant states. -/
def ItemC17 : Prop :=
  ∀ (g : ℤ × ℤ → ℝ) (B : ℝ) (l : List ℤ) (s : ℤ × ℤ), s ∈ relStates → (∀ s' ∈ relStates, g s' ≤ B) →
    runW g s l ≤ B * runW (fun _ => 1) s l

/-- C04. Row sums are submultiplicative over consecutive sub-blocks. -/
def ItemC04 : Prop :=
  ItemC15 → ItemC16 → ItemC17 → ∀ (H R : ℕ) (κ : Fin R → ℕ) (μ : ∀ i, (Fin (κ i) → ℤ) → ℝ) (b : Fin R → ℝ),
    (∀ i v, 0 ≤ μ i v) → (∀ i, ∀ s ∈ relStates, rowSum H (μ i) s ≤ b i) → ∀ s ∈ relStates,
    ∑ u ∈ Fintype.piFinset (fun i => B3Block.box H (κ i)),
      (∏ i, μ i (u i)) * runW (fun _ => 1) s (List.ofFn fun i => List.ofFn (u i)).flatten ≤ ∏ i, b i

/-- C05. Iteration of a one-digit inequality `A w ≤ Λ w`. -/
def ItemC05 : Prop :=
  ∀ (H : ℕ) (r : ℤ → ℝ) (w : ℤ × ℤ → ℝ) (L : ℝ), (∀ d, 0 ≤ r d) → 0 ≤ L →
    (∀ s ∈ relStates, ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), r d * runW w s [d] ≤ L * w s) →
    ∀ (n : ℕ), ∀ s ∈ relStates, ∑ v ∈ B3Block.box H n, (∏ j, r (v j)) * runW w s (List.ofFn v) ≤ L ^ n * w s

/-- C14. `0 ≤ runW 1 ≤ 1`, and comparison of `runW 1` with `runW g`. -/
def ItemC14 : Prop :=
  ∀ (l : List ℤ) (s : ℤ × ℤ), s ∈ relStates →
    (0 ≤ runW (fun _ => 1) s l ∧ runW (fun _ => 1) s l ≤ 1) ∧
    ∀ (g : ℤ × ℤ → ℝ) (c : ℝ), 0 ≤ c → (∀ s' ∈ relStates, 1 ≤ c * g s') →
      runW (fun _ => 1) s l ≤ c * runW g s l

/-- C09. The rows of the one-digit operator, read off the table of transitions. -/
def ItemC09 : Prop :=
  ItemD10 → ∀ (r : ℤ → ℝ) (W : ℤ × ℤ → ℝ), (∀ d, r (-d) = r d) → (∀ s ∈ relStates, W (-s) = W s) →
    ∀ i : ℕ, i < 60 → ∀ s : ℤ × ℤ, (s = repStates.getD i (0, 0) ∨ s = -repStates.getD i (0, 0)) →
      ∑ d ∈ Finset.Icc (-((10 : ℕ) : ℤ)) ((10 : ℕ) : ℤ), r d * runW W s [d] =
        ((rowsN.getD i []).map fun e => r (e.1 : ℤ) * W (repStates.getD e.2 (0, 0))).sum

/-- C10. A correct level: bounds for `w`, and `A w ≤ e^g w` for every `r ≤ τ` (R (2.1)). -/
def ItemC10 : Prop :=
  ItemD10 → ItemC09 → ∀ L : Level, levelOK L = true →
    (∀ s ∈ relStates, 1 ≤ wR L s ∧ wR L s ≤ 3 * 10 ^ 6) ∧
    ∀ r : ℤ → ℝ, (∀ d, r (-d) = r d) → (∀ d : ℕ, d ≤ 10 → r (d : ℤ) ≤ tauR L d) → ∀ s ∈ relStates,
      ∑ d ∈ Finset.Icc (-((10 : ℕ) : ℤ)) ((10 : ℕ) : ℤ), r d * runW (wR L) s [d] ≤ Real.exp (gR L) * wR L s

/-! ## X. The transform of the palindromes -/

/-- X01. The digit factor of `Palprimes` in base 2 is `|cos(π t)|`. -/
def ItemX01 : Prop := ∀ t : ℝ, Real.sqrt (Palprimes.psiB 2 t) = f2 (2 * Real.pi * t)

/-- X02. `Palprimes.Fprod` is at most the product `F_u` over the `n` innermost positions, and `F_u²` is at most the product over
the `j ≤ n` innermost ones that the large sieve uses (all factors are `≤ 1`). -/
def ItemX02 : Prop :=
  ItemX01 → ∀ (N n : ℕ) (α : ℝ), n + 1 ≤ N →
    Palprimes.Fprod 2 N α ≤ B3Block.Fprod f2 (ang N n α) ∧
    ∀ j : ℕ, j ≤ n → B3Block.Fprod f2 (ang N n α) ^ 2 ≤ Palprimes.piK 2 N (Ico (N - j) N) α

/-! ## F. The sum over the Farey points (PF 3.3) -/

/-- F01. Orthogonality. -/
def ItemF01 : Prop :=
  ∀ (q : ℕ) (w : ℤ) (β : ℝ), 1 ≤ q →
    ∑ h ∈ range q, Real.cos (2 * Real.pi * (w : ℝ) * ((h : ℝ) / q + β)) =
      if (q : ℤ) ∣ w then (q : ℝ) * Real.cos (2 * Real.pi * (w : ℝ) * β) else 0

/-- F02. `|W(u)| ≤ H x`. -/
def ItemF02 : Prop :=
  ∀ (H N n : ℕ) (u : Fin n → ℤ), n ≤ N → u ∈ B3Block.box H n → |Wn N n u| ≤ (H : ℤ) * 2 ^ (2 * N + 1)

/-- F03. The sum of a transform over all fractions with denominators in a set: diagonal `ν`, off-diagonal at most `max q · Td`. -/
def ItemF03 : Prop :=
  ItemF01 → ItemF02 → ∀ (H N n : ℕ) (μ : (Fin n → ℤ) → ℝ) (T : (Fin n → ℝ) → ℝ), n ≤ N → B3Block.IsPair H n μ T →
    ∀ (Qs : Finset ℕ) (β Td : ℝ), (∀ q ∈ Qs, 1 ≤ q) → 0 ≤ Td →
    (∀ w : ℤ, w ≠ 0 → |w| ≤ (H : ℤ) * 2 ^ (2 * N + 1) → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td) →
    ∑ q ∈ Qs, ∑ h ∈ range q, T (ang N n ((h : ℝ) / q + β)) ≤
      (∑ q ∈ Qs, (q : ℝ)) * nuW H N n μ + ((Qs.sup id : ℕ) : ℝ) * Td

/-! ## K. Parameters and the final arithmetic -/

/-- K01. The length of the sub-blocks (PF 3.4). -/
def ItemK01 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ 40 * Real.log ((k : ℝ) + 1) + Real.log (3 * 10 ^ 6) ≤ 1 / 10 ^ 6 * (k : ℝ)

/-- K02. The diagonal term: `R0 e^{-(h₁-η) n}` stays bounded, since `2 θ ln 2 = 0.435296... < 0.43534`. -/
def ItemK02 : Prop :=
  ∀ (N n k : ℕ) (R0 : ℝ), 0 < R0 → R0 ≤ ((2 : ℝ) ^ (2 * N + 1)) ^ (157 / 500 : ℝ) → N ≤ n + k →
    R0 * Real.exp (-(43534 / 100000) * (n : ℝ)) ≤ Real.exp ((k : ℝ) + 1)

/-- K03. The sum of all terms is below `Y^(-κ₀)` for large `N`. -/
def ItemK03 : Prop :=
  ∀ (A A' Ce B : ℝ) (k : ℕ), 0 ≤ Ce → 0 ≤ B → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ, N ≤ n + k →
    Real.exp (-(1 / 10 ^ 6) * (n : ℝ) + A) * (4 * A' + 2 * (Ce * (10 * (2 : ℝ) ^ (2 * N + 1)) ^ (1 / 10 ^ 8 : ℝ))) +
        (32 * (N : ℝ) + 18) * B * ((2 : ℝ) ^ N) ^ (-(6 * kap0)) ≤ ((2 : ℝ) ^ N) ^ (-kap0)

/-- K04. The positions of the large sieve are inside the used ones. -/
def ItemK04 : Prop :=
  ∀ N j k : ℕ, (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ (2 * N + 1)) ^ (157 / 500 : ℝ) → 3 * k + 3 ≤ N → j + k ≤ N

/-- K05. Below the cut `τ = R0^(-θ₂/3) Y^(2κ₀)` the product is at most `e^{-0.045 N}` (PF [V4]: `0.47 ln(4/3)/3 = 0.04507`). -/
def ItemK05 : Prop :=
  ∀ (N : ℕ) (R0 : ℝ), ((2 : ℝ) ^ N) ^ (47 / 100 : ℝ) ≤ R0 →
    9 / 200 * (N : ℝ) ≤ -Real.log (R0 ^ (-Palprimes.thetaB 2 / 3) * ((2 : ℝ) ^ N) ^ (2 * kap0))

/-! ## All items -/

/-- The conjunction of all items. -/
structure AllItems : Prop where
  AP1 : ItemAP1
  AP2 : ItemAP2
  AP3 : ItemAP3
  AP4 : ItemAP4
  AP5 : ItemAP5
  AP6 : ItemAP6
  AP7 : ItemAP7
  AP8 : ItemAP8
  D01 : ItemD01
  D02 : ItemD02
  D03 : ItemD03
  D04 : ItemD04
  D05 : ItemD05
  D06 : ItemD06
  D07 : ItemD07
  D08 : ItemD08
  D09 : ItemD09
  D10 : ItemD10
  L03 : ItemL03
  L04 : ItemL04
  C01 : ItemC01
  C02 : ItemC02
  C04 : ItemC04
  C05 : ItemC05
  C09 : ItemC09
  C10 : ItemC10
  C14 : ItemC14
  C15 : ItemC15
  C16 : ItemC16
  C17 : ItemC17
  X01 : ItemX01
  X02 : ItemX02
  F01 : ItemF01
  F02 : ItemF02
  F03 : ItemF03
  K01 : ItemK01
  K02 : ItemK02
  K03 : ItemK03
  K04 : ItemK04
  K05 : ItemK05

end B2Level
