import B3Block.Final

/-!
# Definitions (frozen)

Section 1 is all that a reader of the main statements (and a later package that applies Theorem 2.2) needs.
Sources: T09 = `archive/main/neon_tasks/t09_b4_signed_majorants/proof.md`, R10 =
`b3_block_2026-12-06/r10b_base4_typeclass/REPORT.txt`. Notation of T09: `e(t) = exp(2πit)`, `b = 4`.
-/

set_option linter.style.longLine false

open Finset

namespace B4Block

/-! ## 0. The finished `B3Block` library -/

/-- All 75 items of `B3Block`, proved. The general lemmas of `B3Block.SkelFar`, `SkelNear`, `SkelPoly` take this as their
first argument `I`. -/
theorem I3 : B3Block.AllItems :=
  ⟨B3Block.itemP01, B3Block.itemP02, B3Block.itemP03, B3Block.itemP04, B3Block.itemP05, B3Block.itemP06, B3Block.itemP07, B3Block.itemP08, B3Block.itemT01, B3Block.itemT02, B3Block.itemT03, B3Block.itemT04,
   B3Block.itemT05, B3Block.itemT06, B3Block.itemT07, B3Block.itemT08, B3Block.itemT09, B3Block.itemT10, B3Block.itemT11, B3Block.itemT12, B3Block.itemT13, B3Block.itemT14, B3Block.itemS03, B3Block.itemS04,
   B3Block.itemS01, B3Block.itemS02, B3Block.itemA01, B3Block.itemA02, B3Block.itemAW1, B3Block.itemAW2, B3Block.itemAW3, B3Block.itemAW4, B3Block.itemAW5, B3Block.itemB01, B3Block.itemBW1, B3Block.itemBW2,
   B3Block.itemBW3, B3Block.itemBW4, B3Block.itemBW5, B3Block.itemN01, B3Block.itemN02, B3Block.itemN03, B3Block.itemN04, B3Block.itemN05, B3Block.itemN06, B3Block.itemN07, B3Block.itemN08, B3Block.itemN09,
   B3Block.itemN10, B3Block.itemC01, B3Block.itemC02, B3Block.itemC03, B3Block.itemC15, B3Block.itemC16, B3Block.itemC17, B3Block.itemC04, B3Block.itemC05, B3Block.itemC06, B3Block.itemC07, B3Block.itemC08,
   B3Block.itemC09, B3Block.itemC10, B3Block.itemC11, B3Block.itemC12, B3Block.itemC13, B3Block.itemC14, B3Block.itemK01, B3Block.itemK02, B3Block.itemK03, B3Block.itemK04, B3Block.itemK05, B3Block.itemK06,
   B3Block.itemK07, B3Block.itemK08, B3Block.itemK10⟩


/-! ## 1. Base-4 blocks and the hypotheses of T09 Theorem 2.2 -/

/-- The digit weights `g = (1/5, 3/10, 3/10, 1/5)` (R10, instance A). -/
noncomputable def gW : Fin 4 → ℝ := ![1 / 5, 3 / 10, 3 / 10, 1 / 5]

/-- `G_g(y) = ∑_d g(d) e(dy)`. -/
noncomputable def Gg (y : ℝ) : ℂ := ∑ d : Fin 4, (gW d : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((d : ℕ) : ℂ) * (y : ℂ)))

/-- A base-4 block of degree `H`, length `K` and exponent `p`: coefficients `τ v ≥ 0` on the box `[-H,H]^K`, total mass 1,
real (that is, even) transform `Ψ(y) = ∑ τ v e(v·y) = ∑ τ v cos(2π v·y)`, and `Ψ(y) ≥ ∏ |G_g(y_k)|^p` for all `y`. -/
structure IsBlock4 (p : ℝ) (H K : ℕ) (τ : (Fin K → ℤ) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ τ v
  supp : ∀ v, v ∉ B3Block.box H K → τ v = 0
  mass : ∑ v ∈ B3Block.box H K, τ v = 1
  symm : ∀ v, τ (-v) = τ v
  major : ∀ y : Fin K → ℝ, ∏ k, ‖Gg (y k)‖ ^ p ≤
    ∑ v ∈ B3Block.box H K, τ v * Real.cos (2 * Real.pi * ∑ k, (v k : ℝ) * y k)

/-- The rate `ψ_T = -log_4 τ_0 / K`. -/
noncomputable def psiT (K : ℕ) (τ : (Fin K → ℤ) → ℝ) : ℝ := -Real.logb 4 (τ 0) / K

/-- The budget `lA = log_4 (∑ |τ_v|) / K`. -/
noncomputable def lA (H K : ℕ) (τ : (Fin K → ℤ) → ℝ) : ℝ := Real.logb 4 (∑ v ∈ B3Block.box H K, |τ v|) / K

/-- `g^{*m}(s)`, the `m`-fold convolution of the digit weights. -/
noncomputable def conv : ℕ → ℕ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | m + 1, s => ∑ d : Fin 4, if (d : ℕ) ≤ s then gW d * conv m (s - d) else 0

/-- `ψ_w(2m) = -log_4 ∑_s g^{*m}(s)²`. -/
noncomputable def psiw (m : ℕ) : ℝ := -Real.logb 4 (∑ s ∈ Finset.range (3 * m + 1), conv m s ^ 2)

/-- The term of index `m` in `A_1^*(δ, κ)`. -/
noncomputable def a1 (δ κ : ℝ) (m : ℕ) : ℝ := (δ * (psiw m - 1) - 2 * κ) / (2 * (m : ℝ) - 1)

/-- `A_1^*(δ, κ) = max_{2 ≤ m ≤ 4} (δ (ψ_w(2m) - 1) - 2κ) / (2m - 1)`. -/
noncomputable def A1star (δ κ : ℝ) : ℝ := max (a1 δ κ 2) (max (a1 δ κ 3) (a1 δ κ 4))

/-- All hypotheses of T09 Theorem 2.2 at `b = 4`, for the coefficients `τ` of `Ψ` (which may be signed there). -/
structure T22Hyp (p θ κ : ℝ) (H K : ℕ) (τ : (Fin K → ℤ) → ℝ) : Prop where
  g_nonneg : ∀ d, 0 ≤ gW d
  g_sum : ∑ d, gW d = 1
  g_zero : 0 < gW 0
  g_one : 0 < gW 1
  p_pos : 0 < p
  p_lt : p < 1
  K_pos : 1 ≤ K
  H_le : H ≤ 12
  supp : ∀ v, v ∉ B3Block.box H K → τ v = 0
  even : ∀ v, τ (-v) = τ v
  major : ∀ y : Fin K → ℝ, ∏ k, ‖Gg (y k)‖ ^ p ≤
    ∑ v ∈ B3Block.box H K, τ v * Real.cos (2 * Real.pi * ∑ k, (v k : ℝ) * y k)
  zero_pos : 0 < τ 0
  θ_pos : 0 < θ
  θ_lt : θ < 1 / 2
  κ_pos : 0 < κ
  A1_pos : 0 < A1star (2 * θ) κ
  ii : 2 * θ + 2 * κ < psiT K τ + (1 - p) * A1star (2 * θ) κ
  iii : lA H K τ + 2 * κ < (1 - p) * A1star (2 * θ) κ

/-! ## 2. Auxiliary (used only inside the proof) -/

/-- `|G_g|` as a function of the angle `x = 2πy`. -/
noncomputable def digitF4 (x : ℝ) : ℝ := ‖Gg (x / (2 * Real.pi))‖

/-- `|G_g|²` as a polynomial in `s = 1 - cos 2πy`. -/
noncomputable def fsq (s : ℝ) : ℝ := (1 - s / 2) * (1 - 4 / 5 * s) ^ 2

/-- The one-coordinate transform of the tile, as a polynomial in `s`. -/
noncomputable def phiS (s : ℝ) : ℝ := 1 - s / 2 + s ^ 2 / 10

/-- The base of the far part, `θ₁ = 0.385`. -/
@[irreducible] noncomputable def th1 : ℝ := 77 / 200

/-- The tile: digits `0..4` in the numbers 3, 18, 78, 18, 3 (length 120). -/
def tile4 : Fin (4 + 1) → ℕ := ![3, 18, 78, 18, 3]

/-- The mass added at 0 in the tile. -/
@[irreducible] noncomputable def eta4 : ℝ := 1 / 10 ^ 50

/-- Radius of the near part, per coordinate. -/
@[irreducible] noncomputable def dlt4 : ℝ := 1 / (5 * 10 ^ 106)

/-! ## 3. The polynomials (generated by `scripts/gen_data.py`)

`z` is R10 section 3, instance A, rows 1 to 3; `Q` is `|P|²` as a polynomial in `c = cos x`. -/

noncomputable def z1 : Fin 7 → ℝ :=
  ![1 / 40, 3 / 20, 13 / 20, 3 / 20, 1 / 40, 0, 0]

noncomputable def Q1 (c : ℝ) : ℝ :=
  (9 / 25 : ℝ) +
  (9 / 25 : ℝ) * c +
  (21 / 100 : ℝ) * c ^ 2 +
  (3 / 50 : ℝ) * c ^ 3 +
  (1 / 100 : ℝ) * c ^ 4

noncomputable def z2 : Fin 7 → ℝ :=
  ![-1357 / 100000, 29 / 100000, 5019 / 100000, 17623 / 100000, 11947 / 20000, 7497 / 50000, 3967 / 100000]

noncomputable def Q2 (c : ℝ) : ℝ :=
  (38223901 / 156250000 : ℝ) +
  (5082203 / 15625000 : ℝ) * c +
  (989130069 / 2500000000 : ℝ) * c ^ 2 +
  (112071153 / 625000000 : ℝ) * c ^ 3 +
  (-14207941 / 312500000 : ℝ) * c ^ 4 +
  (-4046363 / 62500000 : ℝ) * c ^ 5 +
  (-5383219 / 156250000 : ℝ) * c ^ 6

noncomputable def z3 : Fin 7 → ℝ :=
  ![4249 / 100000, 12943 / 25000, 29547 / 100000, 15081 / 100000, 797 / 25000, -1169 / 20000, 471 / 20000]

noncomputable def Q3 (c : ℝ) : ℝ :=
  (1550011941 / 10000000000 : ℝ) +
  (302572119 / 625000000 : ℝ) * c +
  (1887844793 / 2500000000 : ℝ) * c ^ 2 +
  (-39349643 / 125000000 : ℝ) * c ^ 3 +
  (-279516713 / 625000000 : ℝ) * c ^ 4 +
  (19417531 / 62500000 : ℝ) * c ^ 5 +
  (2001279 / 31250000 : ℝ) * c ^ 6

end B4Block
