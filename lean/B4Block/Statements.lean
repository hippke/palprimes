import B4Block.Defs

/-!
# The frozen statements: targets and one `def ItemX : Prop` per item

R10 = `b3_block_2026-12-06/r10b_base4_typeclass/REPORT.txt`. Item `X` is proved in `B4Block/Items/X.lean` as
`theorem B4Block.itemX : B4Block.ItemX`. Nothing here is assumed.
-/

set_option linter.style.longLine false

open Finset

namespace B4Block

/-! ## Targets -/

/-- **Block theorem, base 4, exponent 1.** Rate at least 0.688. -/
def MainB4 : Prop :=
  ∀ K : ℕ, 120 ∣ K → 10 ^ 232 ≤ K → ∃ τ : (Fin K → ℤ) → ℝ,
    IsBlock4 1 6 K τ ∧ 0 < τ 0 ∧ τ 0 ≤ (4 : ℝ) ^ (-(688 / 1000 : ℝ) * (K : ℝ))

/-- **Lemma P** (R10 1.3): from exponent 1 to exponent `1 - 1/Q`. -/
def LemmaP : Prop :=
  ∀ (H K Q : ℕ) (τ : (Fin K → ℤ) → ℝ), 2 ≤ Q → IsBlock4 1 H K τ → ∃ τ' : (Fin (Q * K) → ℤ) → ℝ,
    IsBlock4 (1 - 1 / (Q : ℝ)) H (Q * K) τ' ∧ τ' 0 = τ 0 ^ (Q - 1)

/-- **Block theorem, base 4, exponent 0.999.** Rate at least 0.687 > 17/25. -/
def MainB4p : Prop :=
  ∀ K : ℕ, 120000 ∣ K → 10 ^ 235 ≤ K → ∃ τ : (Fin K → ℤ) → ℝ,
    IsBlock4 (999 / 1000) 6 K τ ∧ 0 < τ 0 ∧ τ 0 ≤ (4 : ℝ) ^ (-(687 / 1000 : ℝ) * (K : ℝ)) ∧
      687 / 1000 ≤ psiT K τ ∧ lA 6 K τ = 0

/-- **The hypotheses of T09 Theorem 2.2 hold** for one block and all levels `x^θ`, `0.34 ≤ θ ≤ 0.343`
(`2θ` runs from 17/25 to 0.686; Greaves' 0.68359 is inside). -/
def MainT22 : Prop :=
  ∃ (K : ℕ) (τ : (Fin K → ℤ) → ℝ), IsBlock4 (999 / 1000) 6 K τ ∧
    ∀ θ : ℝ, 17 / 50 ≤ θ → θ ≤ 343 / 1000 → T22Hyp (999 / 1000) θ (1 / 10 ^ 5) 6 K τ

/-- **Lemma R** (R10 1.4, T09 Lemma 2.1 (1)): no carry relations for coefficients bounded by 12. `w` is the coefficient
of the central digit (`c_N = 4^N`); `w = 0` is the form used for blocks on the positions `k < N`. -/
def NoCarryB4 : Prop :=
  ∀ (N : ℕ) (u : Fin N → ℤ) (w : ℤ), (∀ k, |u k| ≤ 12) → |w| ≤ 12 →
    ∑ k : Fin N, u k * (4 ^ (k : ℕ) + 4 ^ (2 * N - (k : ℕ))) + w * 4 ^ N = 0 → u = 0 ∧ w = 0

/-- All targets. -/
def MainAll : Prop := MainB4 ∧ LemmaP ∧ MainB4p ∧ MainT22 ∧ NoCarryB4

/-! ## F. The digit function -/

/-- F01. `|G_g(y)|²` in terms of `s = 1 - cos 2πy` (R10 1.1). -/
def ItemF01 : Prop := ∀ y : ℝ, ‖Gg y‖ ^ 2 = fsq (1 - Real.cos (2 * Real.pi * y))

/-- F02. `f² ≤ e^{-s}` (R10 4.3 (i)). -/
def ItemF02 : Prop := ∀ s : ℝ, 0 ≤ s → s ≤ 2 → fsq s ≤ Real.exp (-s)

/-- F03. `∏ f ≥ 1 - 3S/2` if `S ≤ 1/2` (R10 4.3 (iii)); here `f² = fsq s` is given. -/
def ItemF03 : Prop :=
  ∀ (n : ℕ) (f s : Fin n → ℝ), (∀ j, 0 ≤ f j) → (∀ j, f j ^ 2 = fsq (s j)) → (∀ j, 0 ≤ s j) → ∑ j, s j ≤ 1 / 2 →
    1 - 3 / 2 * ∑ j, s j ≤ ∏ j, f j

/-- F04. The marginal inequality `φ² ≥ f e^{s/40}`, squared (R10 4.2). -/
def ItemF04 : Prop := ∀ s : ℝ, 0 ≤ s → s ≤ 2 → fsq s * Real.exp (s / 20) ≤ phiS s ^ 4

/-! ## A, B. The polynomials -/

/-- `Q² ≥ f²` on `[-1, 1]`, in `c = cos x`. -/
def Majorises4 (Q : ℝ → ℝ) : Prop := ∀ c : ℝ, -1 ≤ c → c ≤ 1 → fsq (1 - c) ≤ Q c ^ 2

def ItemA2 : Prop := Majorises4 Q2
def ItemA3 : Prop := Majorises4 Q3

def ItemB1 : Prop := B3Block.NormCond (H := 6) z1 (fun _ => 0) th1 1 ∧ B3Block.NormCond (H := 6) z1 (fun _ => 0) th1 (6 / 5)
def ItemB2 : Prop := B3Block.NormCond (H := 6) z2 (fun _ => 0) th1 (6 / 5) ∧ B3Block.NormCond (H := 6) z2 (fun _ => 0) th1 (8 / 5)
def ItemB3 : Prop := B3Block.NormCond (H := 6) z3 (fun _ => 0) th1 (8 / 5) ∧ B3Block.NormCond (H := 6) z3 (fun _ => 0) th1 2

/-! ## N. The tile -/

/-- N02. The tile on one coordinate. -/
def ItemN02 : Prop :=
  ∀ (x : Fin 120 → ℝ) (j₀ : Fin 120), (∀ j, j ≠ j₀ → x j = 0) →
    B3Block.typeT 120 tile4 x = phiS (1 - Real.cos (x j₀)) ^ 2

/-- N05. `1 - cos kx ≤ 16 (1 - cos x)` for `|k| ≤ 4`. -/
def ItemN05 : Prop := ∀ (k : ℤ) (x : ℝ), |k| ≤ 4 → |1 - Real.cos ((k : ℝ) * x)| ≤ 16 * (1 - Real.cos x)

/-- N10. The tile entropy. -/
def ItemN10 : Prop := (1 : ℝ) / 10 ^ 50 + 1 / (Nat.multinomial Finset.univ tile4 : ℝ) ≤ th1 ^ 120

/-! ## K. Size of `K`, the rate -/

/-- K03. The largest type class is large enough (BT Lemma 4, numerical part). -/
def ItemK03 : Prop := ∀ n : ℕ, 1000 ≤ n → ((n : ℝ) + 1) ^ 6 ≤ (7 * th1) ^ n

/-- K06. Size of `K`, far part. -/
def ItemK06 : Prop :=
  ∀ k : ℝ, (10 : ℝ) ^ 116 ≤ k →
    18 * (k + 2) * Real.log (k + 2) + Real.log 7 * (k + 1) + Real.log 100000 ≤ 1 / 10 ^ 111 * k ^ 2

/-- K07. Size of `K`, polynomial factors. -/
def ItemK07 : Prop := ∀ k : ℝ, (10 : ℝ) ^ 116 ≤ k → (k + 2) ^ 6 ≤ Real.exp (1 / 10 ^ 6 * k)

/-- K08. The final rate. -/
def ItemK08 : Prop := th1 * Real.exp (1 / 2000 + 1 / 10 ^ 6) ≤ (4 : ℝ) ^ (-(688 / 1000 : ℝ))

/-! ## Q, R, W. Lemma P, Lemma R, the moment -/

/-- Q01. The AM-GM step of Lemma P. -/
def ItemQ01 : Prop :=
  ∀ (Q : ℕ) (a : Fin Q → ℝ), 1 ≤ Q → (∀ r, 0 ≤ a r) →
    (∏ r, a r) ^ (1 - 1 / (Q : ℝ)) ≤ ∑ r₀, (Q : ℝ)⁻¹ * ∏ r, (if r = r₀ then 1 else a r)

/-- R01. Lemma R. -/
def ItemR01 : Prop := NoCarryB4

/-- W01. `ψ_w(4) ≥ 6/5` (it is 1.2064). -/
def ItemW01 : Prop := 6 / 5 ≤ psiw 2

/-! ## All items -/

/-- The conjunction of all items. -/
structure AllItems : Prop where
  F01 : ItemF01
  F02 : ItemF02
  F03 : ItemF03
  F04 : ItemF04
  A2 : ItemA2
  A3 : ItemA3
  B1 : ItemB1
  B2 : ItemB2
  B3 : ItemB3
  N02 : ItemN02
  N05 : ItemN05
  N10 : ItemN10
  K03 : ItemK03
  K06 : ItemK06
  K07 : ItemK07
  K08 : ItemK08
  Q01 : ItemQ01
  R01 : ItemR01
  W01 : ItemW01

end B4Block
