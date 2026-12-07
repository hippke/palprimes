import B3High.Data

/-!
# The frozen statements: the main theorem and one `def ItemX : Prop` per item

Item `X` is proved in `B3High/Items/X.lean` as `theorem B3High.itemX : B3High.ItemX`. Nothing here is assumed. Where an item needs
another `B3High` item, that item occurs as an explicit hypothesis (`ItemY → ...`) and the skeleton supplies it. Finished theorems
of the library `B3Block` may be imported.
R = `b3_block_2026-12-06/r10a_block_above_068/REPORT.txt`, BT = `.../r8a_block_theorem_writeup/BLOCK_THEOREM.md`.
-/

set_option linter.style.longLine false

open Finset

namespace B3High

/-! ## Target -/

/-- **The block theorem at degree 14.** `ν(M) ≤ 3^(-0.6801 K M)` for all `M`, that is `ψ - Δ ≥ 0.6801 > 17/25`. -/
def MainTheorem : Prop :=
  ∀ K : ℕ, 400 ∣ K → 10 ^ 556 ≤ K → ∃ μ : (Fin K → ℤ) → ℝ,
    B3Block.IsBlock B3Block.digitF 14 K μ ∧
    ∀ N M : ℕ, M * K ≤ N → B3Block.carryNu 14 K μ N M ≤ (3 : ℝ) ^ (-(6801 / 10000 : ℝ) * ((K : ℝ) * (M : ℝ)))

/-! ## A. The polynomials: `|P|² ≥ f`, in `c = cos θ` (generated) -/

/-- `Q ≥ f` on `[-1, 1]`. -/
def Majorises (Q : ℝ → ℝ) : Prop := ∀ c : ℝ, -1 ≤ c → c ≤ 1 → |(2 / 5 : ℝ) + (3 / 5 : ℝ) * c| ≤ Q c

def ItemAP1 : Prop := Majorises QP1
def ItemAP2 : Prop := Majorises QP2
def ItemAP3 : Prop := Majorises QP3
def ItemAP4 : Prop := Majorises QP4
def ItemAP5 : Prop := Majorises QP5
def ItemAP6 : Prop := Majorises QP6
def ItemAP7 : Prop := Majorises QP7

/-! ## D. The certificate passes the checker (by the kernel) -/

def ItemD01 : Prop := certOK uniL.g cert1 = true
def ItemD02 : Prop := certOK uniL.g cert2 = true
def ItemD03 : Prop := certOK uniL.g cert3 = true
def ItemD04 : Prop := certOK uniL.g cert4 = true
def ItemD05 : Prop := certOK uniL.g cert5 = true
def ItemD06 : Prop := certOK uniL.g cert6 = true
def ItemD07 : Prop := certOK uniL.g cert7 = true

/-- D08. The universal level fits everything, all levels are correct, no charge exceeds the universal one, which is `≤ 0.9`. -/
def ItemD08 : Prop :=
  (uniOK uniL uniFns && (uniL :: levels).all (fun L => levelOK L && decide (L.g ≤ uniL.g)) && decide (uniL.g ≤ 9000000)) = true

/-- D09. The norm condition at `p = 1` for the first polynomial: `∑ |z_k| = 1`. -/
def ItemD09 : Prop := ∀ φ : Fin 15 → ℝ, B3Block.NormCond (H := 14) (zR cert1.z) φ th1 1

/-! ## L. Soundness of the checker -/

/-- L01. `expUp` is an upper bound. -/
def ItemL01 : Prop := ∀ Y : ℕ, Real.exp (-((Y : ℝ) / 10 ^ 14)) ≤ (expUp Y : ℝ) / 2 ^ 40

/-- L02. `expLo` is a lower bound. -/
def ItemL02 : Prop := ∀ Y : ℕ, (expLo Y : ℝ) / 2 ^ 40 ≤ Real.exp (-((Y : ℝ) / 10 ^ 10))

/-- L03. `normOK` implies the norm condition (P2). -/
def ItemL03 : Prop :=
  ItemL01 → ItemL02 → ∀ (z : List ℤ) (lz : List ℕ) (P : ℕ) (phi : ℕ → ℤ), 10000 < P →
    lzOK z lz = true → normOK z lz P phi = true →
    B3Block.NormCond (H := 14) (zR z) (fun k => (phi (k : ℕ) : ℝ) / 10 ^ 10) th1 ((P : ℝ) / 10000)

/-- L04. The AM-GM bound for `ϱ_β(d)` (R 2.4 (A)). -/
def ItemL04 : Prop :=
  ∀ (z : List ℤ) (f : Fn) (d : ℕ) (β : Fin 15 → ℝ), 1 ≤ d → Prob β → SuppIn z β → posOK z f d = true →
    (f.s : ℝ) / 1000 * B3Block.rho (H := 14) β (d : ℤ) ≤ ∑ k : Fin 15, β k * ((ellN z f d (k : ℕ) : ℝ) / 10 ^ 10)

/-! ## C. Carries -/

/-- C02. Accepted runs with digits `|d| ≤ 14` stay inside the 19 relevant states (R 4.1). -/
def ItemC02 : Prop :=
  ∀ (l : List ℤ) (s : ℤ × ℤ), (∀ d ∈ l, |d| ≤ 14) → B3Block.run (0, 0) l = some s → B3Block.Accepting s →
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

/-- C09. The rows of the one-digit operator, read off the 67 transitions. -/
def ItemC09 : Prop :=
  ∀ (r : ℤ → ℝ) (W : ℤ × ℤ → ℝ), (∀ d, r (-d) = r d) → (∀ s ∈ relStates, W (-s) = W s) →
    ∀ i : ℕ, i < 10 → ∀ s : ℤ × ℤ, (s = repStates.getD i (0, 0) ∨ s = -repStates.getD i (0, 0)) →
      ∑ d ∈ Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ), r d * runW W s [d] =
        ((rowsN.getD i []).map fun e => r (e.1 : ℤ) * W (repStates.getD e.2 (0, 0))).sum

/-- C10. A correct level: bounds for `w`, and `A w ≤ e^g w` for every `r ≤ τ` (R (2.1)). -/
def ItemC10 : Prop :=
  ItemC09 → ∀ L : Level, levelOK L = true →
    (∀ s ∈ relStates, 1 ≤ wR L s ∧ wR L s ≤ 2 * 10 ^ 6) ∧
    ∀ r : ℤ → ℝ, (∀ d, r (-d) = r d) → (∀ d : ℕ, d ≤ 14 → r (d : ℤ) ≤ tauR L d) → ∀ s ∈ relStates,
      ∑ d ∈ Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ), r d * runW (wR L) s [d] ≤ Real.exp (gR L) * wR L s

/-- C12. With digits `|d| ≤ 2` only the zero word of length `≥ 4` can be read (R 4.3). -/
def ItemC12 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℤ), 4 ≤ n → v ∈ B3Block.box 2 n → v ≠ 0 → ∀ s ∈ relStates,
    runW (fun _ => 1) s (List.ofFn v) = 0

/-! ## N. The tile of length 400 -/

/-- N02. The tile on one coordinate, for a general length (so that nothing is evaluated over `Fin 400`). -/
def ItemN02 : Prop :=
  ∀ (n a c : ℕ), 1 ≤ n → a + c + a = n → 200 * a = 27 * n → ∀ (x : Fin n → ℝ) (j₀ : Fin n), (∀ j, j ≠ j₀ → x j = 0) →
    B3Block.typeT (H := 2) n ![a, c, a] x = (1 - 27 / 100 * (1 - Real.cos (x j₀))) ^ 2

/-- N10. The tile entropy: `η₀ + 1/N₀ ≤ θ₁^400`. -/
def ItemN10 : Prop :=
  (1 : ℝ) / 10 ^ 130 + 1 / (Nat.multinomial Finset.univ tileM : ℝ) ≤ th1 ^ 400

/-! ## K. Largest class, size of `K`, rate -/

/-- K02. A largest type class (pigeonhole). -/
def ItemK02 : Prop :=
  ∀ H n : ℕ, ∃ m ∈ B3Block.types H n, ((H : ℝ) + 1) ^ n ≤ B3Block.clsN (H := H) n m * ((n : ℝ) + 1) ^ H

/-- K03. The largest class is large enough, after the largest possible charge `0.9`. -/
def ItemK03 : Prop := ∀ n : ℕ, 1000 ≤ n → ((n : ℝ) + 1) ^ 14 ≤ (15 * Real.exp (-(9 / 10)) * th1) ^ n

/-- K06. Size of `K`, far part. -/
def ItemK06 : Prop :=
  ∀ k : ℝ, (10 : ℝ) ^ 278 ≤ k →
    42 * (k + 2) * Real.log (k + 2) + (Real.log 15 + 9 / 10) * (k + 1) + Real.log 200000 ≤ 1 / 10 ^ 272 * k ^ 2

/-- K07. Size of `K`, polynomial factors. -/
def ItemK07 : Prop :=
  ∀ k : ℝ, (10 : ℝ) ^ 278 ≤ k → 2 * 10 ^ 6 * (k + 2) ^ 28 ≤ Real.exp (1 / 10 ^ 6 * k)

/-- K08. The final rate: `h₁ - η - 10⁻⁶ ≥ 0.6801 ln 3`. -/
def ItemK08 : Prop := th1 * Real.exp (1 / 200000) * Real.exp (1 / 10 ^ 6) ≤ (3 : ℝ) ^ (-(6801 / 10000 : ℝ))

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
  D01 : ItemD01
  D02 : ItemD02
  D03 : ItemD03
  D04 : ItemD04
  D05 : ItemD05
  D06 : ItemD06
  D07 : ItemD07
  D08 : ItemD08
  D09 : ItemD09
  L01 : ItemL01
  L02 : ItemL02
  L03 : ItemL03
  L04 : ItemL04
  C02 : ItemC02
  C04 : ItemC04
  C05 : ItemC05
  C09 : ItemC09
  C10 : ItemC10
  C12 : ItemC12
  C14 : ItemC14
  C15 : ItemC15
  C16 : ItemC16
  C17 : ItemC17
  N02 : ItemN02
  N10 : ItemN10
  K02 : ItemK02
  K03 : ItemK03
  K06 : ItemK06
  K07 : ItemK07
  K08 : ItemK08

end B3High
