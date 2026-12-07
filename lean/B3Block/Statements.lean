import B3Block.Data

/-!
# The frozen statements: the main theorem and one `def ItemX : Prop` per item

BT = `b3_block_2026-12-06/r8a_block_theorem_writeup/BLOCK_THEOREM.md`. Item `X` is proved in `B3Block/Items/X.lean` as
`theorem itemX : ItemX`. Nothing here is assumed. Where an item needs another one, that item occurs as an explicit
hypothesis (`ItemY → ...`), and the skeleton supplies it.
-/

set_option linter.style.longLine false

open Finset

namespace B3Block

/-! ## Target -/

/-- **Theorem 1** (with the carry quantity). `ν(M) ≤ 3^(-0.6739 K M)` for all `M`, that is `ψ - Δ ≥ 0.6739`. -/
def MainTheorem1 : Prop :=
  ∀ K : ℕ, 200 ∣ K → 10 ^ 294 ≤ K → ∃ μ : (Fin K → ℤ) → ℝ,
    IsBlock digitF 8 K μ ∧
    ∀ N M : ℕ, M * K ≤ N → carryNu 8 K μ N M ≤ (3 : ℝ) ^ (-(6739 / 10000 : ℝ) * ((K : ℝ) * (M : ℝ)))

/-! ## P. Laws and transforms -/

/-- P01. Type-class laws (BT 3.1). -/
def ItemP01 : Prop := ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ), m ∈ types H n → IsPair H n (typeMu n m) (typeT n m)

/-- P02. Products over sub-blocks. -/
def ItemP02 : Prop :=
  ∀ (H R : ℕ) (κ : Fin R → ℕ) (μ : ∀ i, (Fin (κ i) → ℤ) → ℝ) (T : ∀ i, (Fin (κ i) → ℝ) → ℝ),
    (∀ i, IsPair H (κ i) (μ i) (T i)) → IsPair H (∑ i, κ i) (prodMu κ μ) (prodT κ T)

/-- P03. Mixtures. -/
def ItemP03 : Prop :=
  ∀ (H n : ℕ) (ι : Type) (s : Finset ι) (w : ι → ℝ) (μ : ι → (Fin n → ℤ) → ℝ) (T : ι → (Fin n → ℝ) → ℝ),
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → (∀ i ∈ s, IsPair H n (μ i) (T i)) →
    IsPair H n (fun v => ∑ i ∈ s, w i * μ i v) (fun x => ∑ i ∈ s, w i * T i x)

/-- P04. Permutations of the coordinates. -/
def ItemP04 : Prop :=
  ∀ (H n : ℕ) (σ : Equiv.Perm (Fin n)) (μ : (Fin n → ℤ) → ℝ) (T : (Fin n → ℝ) → ℝ),
    IsPair H n μ T → IsPair H n (fun v => μ (v ∘ σ)) (fun x => T (x ∘ σ))

/-- P05. Sign changes of the coordinates. -/
def ItemP05 : Prop :=
  ∀ (H n : ℕ) (e : Fin n → ℤˣ) (μ : (Fin n → ℤ) → ℝ) (T : (Fin n → ℝ) → ℝ),
    IsPair H n μ T →
      IsPair H n (fun v => μ fun j => ((e j : ℤˣ) : ℤ) * v j) (fun x => T fun j => (((e j : ℤˣ) : ℤ) : ℝ) * x j)

/-- P06. A law on a small box is a law on a larger box. -/
def ItemP06 : Prop :=
  ∀ (H H' n : ℕ) (μ : (Fin n → ℤ) → ℝ) (T : (Fin n → ℝ) → ℝ), H ≤ H' → IsPair H n μ T → IsPair H' n μ T

/-- P07. The point mass at 0. -/
def ItemP07 : Prop := ∀ H n : ℕ, IsPair H n (fun v => if v = 0 then 1 else 0) (fun _ => 1)

/-- P08. `T ≤ 1` for a pair; a pair with `T ≥ F` is a block. -/
def ItemP08 : Prop :=
  ∀ (H n : ℕ) (μ : (Fin n → ℤ) → ℝ) (T : (Fin n → ℝ) → ℝ), IsPair H n μ T →
    (∀ x, T x ≤ 1) ∧ ∀ f : ℝ → ℝ, (∀ x, Fprod f x ≤ T x) → IsBlock f H n μ

/-! ## T. Type classes -/

/-- T01. `|C_m|` is the multinomial coefficient. -/
def ItemT01 : Prop :=
  ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ), m ∈ types H n → (cls n m).card = Nat.multinomial Finset.univ m

/-- T02. The number of types. -/
def ItemT02 : Prop := ∀ H n : ℕ, ((types H n).card : ℝ) ≤ ((n : ℝ) + 1) ^ H

/-- T03. Expansion of `∏ P(x_j)` over types (BT 3.2). -/
def ItemT03 : Prop :=
  ∀ (H n : ℕ) (z : Fin (H + 1) → ℝ) (x : Fin n → ℝ),
    ∏ j, ‖trigP z (x j)‖ ≤ ∑ m ∈ types H n, (∏ k, |z k| ^ m k) * clsN n m * ‖typeS n m x‖

/-- T04 (= pilot P2, unchanged). The Hölder split (BT 3.2). -/
def ItemT04 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ), (∀ k, 0 ≤ a k) → ∀ (m : ι → ℕ) (p : ℝ), 1 ≤ p →
    (∏ k, a k ^ m k) * (Nat.multinomial Finset.univ m : ℝ) ≤
      ((∑ k, a k ^ p) ^ (∑ k, m k)) ^ (1 / p) * (Nat.multinomial Finset.univ m : ℝ) ^ (1 - 1 / p)

/-- T05. In a type class every coordinate takes the value `k` with frequency `m_k/n`. -/
def ItemT05 : Prop :=
  ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ) (j : Fin n) (k : Fin (H + 1)), m ∈ types H n →
    n * ((cls n m).filter fun ζ => ζ j = k).card = m k * (cls n m).card

/-- T06. Zero-mass of a type-class law (BT 3.1). -/
def ItemT06 : Prop := ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ), typeMu n m 0 = 1 / clsN n m

/-- T07. The type "all digits `k`" (BT 3.1). -/
def ItemT07 : Prop :=
  ∀ (H n : ℕ) (k : Fin (H + 1)), (Pi.single k n : Fin (H + 1) → ℕ) ∈ types H n ∧
    clsN n (Pi.single k n : Fin (H + 1) → ℕ) = 1 ∧ ∀ x, typeT n (Pi.single k n : Fin (H + 1) → ℕ) x = 1

/-- T08. An exchangeable quadratic form with vanishing total sum (algebra behind BT 7.1 (ii)). -/
def ItemT08 : Prop :=
  ∀ (n : ℕ) (E : Fin n → Fin n → ℝ) (d e : ℝ) (x : Fin n → ℝ), 2 ≤ n → 0 ≤ d → (∀ i, E i i = d) →
    (∀ i j, i ≠ j → E i j = e) → ∑ i, ∑ j, E i j = 0 →
    ∑ i, ∑ j, E i j * (x i * x j) ≤ 2 * d * ∑ i, x i ^ 2

/-- T09. `T_m` as an average of cosines. -/
def ItemT09 : Prop :=
  ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ) (x : Fin n → ℝ),
    typeT n m x = (clsN n m ^ 2)⁻¹ *
      ∑ q ∈ cls n m ×ˢ cls n m, Real.cos (∑ j, (((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j)

/-- T10. Reduction of the angles to `[-π, π]` (BT 7.1 (ii)). -/
def ItemT10 : Prop :=
  ∀ (H n : ℕ) (x : Fin n → ℝ), ∃ x' : Fin n → ℝ,
    (∀ m : Fin (H + 1) → ℕ, typeT n m x' = typeT n m x) ∧ ∀ j, x' j ^ 2 ≤ 5 * (1 - Real.cos (x j))

/-- T11. Trivial size bound. -/
def ItemT11 : Prop := ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ), clsN n m ≤ ((H : ℝ) + 1) ^ n

/-- T12. The second moments of `ζ - ζ'` are invariant under permutations of the coordinates. -/
def ItemT12 : Prop :=
  ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n),
    ∑ q ∈ cls n m ×ˢ cls n m, (((q.1 (σ i) : ℕ) : ℝ) - ((q.2 (σ i) : ℕ) : ℝ)) *
        (((q.1 (σ j) : ℕ) : ℝ) - ((q.2 (σ j) : ℕ) : ℝ)) =
      ∑ q ∈ cls n m ×ˢ cls n m, (((q.1 i : ℕ) : ℝ) - ((q.2 i : ℕ) : ℝ)) * (((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ))

/-- T13. Permutations act 2-transitively. -/
def ItemT13 : Prop :=
  ∀ (n : ℕ) (p q p' q' : Fin n), p ≠ q → p' ≠ q' → ∃ σ : Equiv.Perm (Fin n), σ p = p' ∧ σ q = q'

/-- T14. All vectors of a type class have the same digit sum. -/
def ItemT14 : Prop :=
  ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ), ∀ ζ ∈ cls n m, ∀ ζ' ∈ cls n m, ∑ j, (ζ j : ℕ) = ∑ j, (ζ' j : ℕ)

/-! ## S. Selection (BT 5.2) -/

/-- S03. For every `τ` there is an active tuple. -/
def ItemS03 : Prop :=
  ∀ (ι α : Type) (t : ι → Finset α) (a b : ι → α → ℝ) (τ : ℝ), (∀ i, (t i).Nonempty) → ∃ M, Active t a b τ M

/-- S04. The set of `τ` with an active tuple of a given kind is closed (finitely many tuples). -/
def ItemS04 : Prop :=
  ∀ (ι α : Type) [Fintype ι] (t : ι → Finset α) (a b : ι → α → ℝ) (P : (ι → α) → Prop),
    IsClosed {τ : ℝ | ∃ M, Active t a b τ M ∧ P M}

/-- S01. Either a good active tuple at an end of `[0,1]`, or a `τ` with active tuples of both signs of slope. -/
def ItemS01 : Prop :=
  ItemS03 → ItemS04 → ∀ (ι α : Type) [Fintype ι] (t : ι → Finset α) (a b : ι → α → ℝ), (∀ i, (t i).Nonempty) →
    (∃ M, Active t a b 0 M ∧ 0 ≤ ∑ i, a i (M i)) ∨ (∃ M, Active t a b 1 M ∧ ∑ i, a i (M i) ≤ 0) ∨
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ ∃ M M', Active t a b τ M ∧ Active t a b τ M' ∧
      ∑ i, a i (M i) ≤ 0 ∧ 0 ≤ ∑ i, a i (M' i)

/-- S02. Exchange of one sub-block after the other (BT 5.2, case 3). -/
def ItemS02 : Prop :=
  ∀ (ι α : Type) [Fintype ι] (t : ι → Finset α) (a b : ι → α → ℝ) (τ D : ℝ) (M M' : ι → α), 0 ≤ D →
    (∀ i, ∀ m ∈ t i, ∀ m' ∈ t i, a i m - a i m' ≤ D) → Active t a b τ M → Active t a b τ M' →
    ∑ i, a i (M i) ≤ 0 → 0 ≤ ∑ i, a i (M' i) →
    ∃ M'', Active t a b τ M'' ∧ 0 ≤ ∑ i, a i (M'' i) ∧ ∑ i, a i (M'' i) ≤ D

/-! ## A. The polynomials: `|P|² ≥ f` (BT 4.2), in `c = cos θ` -/

/-- A01. `|P|²` as a cosine sum. -/
def ItemA01 : Prop :=
  ∀ (H : ℕ) (z : Fin (H + 1) → ℝ) (θ : ℝ),
    ‖trigP z θ‖ ^ 2 = ∑ k : Fin (H + 1), ∑ l : Fin (H + 1), z k * z l * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * θ)

/-- A02. Chebyshev polynomials up to degree 8. -/
def ItemA02 : Prop :=
  ∀ θ : ℝ, Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 ∧
    Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ ∧
    Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 ∧
    Real.cos (5 * θ) = 16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ ∧
    Real.cos (6 * θ) = 32 * Real.cos θ ^ 6 - 48 * Real.cos θ ^ 4 + 18 * Real.cos θ ^ 2 - 1 ∧
    Real.cos (7 * θ) = 64 * Real.cos θ ^ 7 - 112 * Real.cos θ ^ 5 + 56 * Real.cos θ ^ 3 - 7 * Real.cos θ ∧
    Real.cos (8 * θ) = 128 * Real.cos θ ^ 8 - 256 * Real.cos θ ^ 6 + 160 * Real.cos θ ^ 4 - 32 * Real.cos θ ^ 2 + 1

/-- `Q ≥ f` on `[-1, 1]`. -/
def Majorises (Q : ℝ → ℝ) : Prop := ∀ c : ℝ, -1 ≤ c → c ≤ 1 → |(2 / 5 : ℝ) + (3 / 5 : ℝ) * c| ≤ Q c

def ItemAW1 : Prop := Majorises QW1
def ItemAW2 : Prop := Majorises QW2
def ItemAW3 : Prop := Majorises QW3
def ItemAW4 : Prop := Majorises QW4
def ItemAW5 : Prop := Majorises QW5

/-! ## B. The norm conditions (BT 4.2) at rational exponents with small denominators -/

/-- B01. Log-convexity in `p` (BT Lemma 2). -/
def ItemB01 : Prop :=
  ∀ (H : ℕ) (z φ : Fin (H + 1) → ℝ) (θ₁ p₀ p₁ p : ℝ), 0 < θ₁ → 1 ≤ p₀ → p₀ ≤ p → p ≤ p₁ →
    NormCond z φ θ₁ p₀ → NormCond z φ θ₁ p₁ → NormCond z φ θ₁ p

def ItemBW1 : Prop := NormCond (H := 8) zW1 phiW thW 1 ∧ NormCond (H := 8) zW1 phiW thW (13 / 12)
def ItemBW2 : Prop := NormCond (H := 8) zW2 phiW thW (13 / 12) ∧ NormCond (H := 8) zW2 phiW thW (61 / 45)
def ItemBW3 : Prop := NormCond (H := 8) zW3 phiW thW (61 / 45) ∧ NormCond (H := 8) zW3 phiW thW (13 / 8)
def ItemBW4 : Prop := NormCond (H := 8) zW4 phiW thW (13 / 8) ∧ NormCond (H := 8) zW4 phiW thW (113 / 59)
def ItemBW5 : Prop := NormCond (H := 8) zW5 phiW thW (113 / 59) ∧ NormCond (H := 8) zW5 phiW thW 2

/-! ## N. The neighbourhood of the origin (BT section 6) -/

/-- N01. Sign average of `T_m` (BT 6.1). -/
def ItemN01 : Prop :=
  ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ) (x : Fin n → ℝ),
    signAvg (typeT n m) x = (clsN n m ^ 2)⁻¹ *
      ∑ q ∈ cls n m ×ˢ cls n m, ∏ j, Real.cos ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j)

/-- N02. The tile on one coordinate (BT 6.1, third bullet). -/
def ItemN02 : Prop :=
  ItemT05 → ∀ (x : Fin 200 → ℝ) (j₀ : Fin 200), (∀ j, j ≠ j₀ → x j = 0) →
    typeT 200 tileM x = (1 - 27 / 100 * (1 - Real.cos (x j₀))) ^ 2

/-- N03. One step of BT Lemma 6, by finite differences. -/
def ItemN03 : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (n : ℕ) (p : Ω → ℝ) (g : Ω → Fin n → ℝ) (s : Fin n → ℝ) (η : ℝ)
    (J : Finset (Fin n)) (a : Fin n), a ∉ J → 0 < η → (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 →
    (∀ ω j, |g ω j| ≤ 1) → (∀ j, 0 ≤ s j) → (∀ ω j, |1 - g ω j| ≤ 4 * s j) →
    (∀ J' : Finset (Fin n), η ≤ ∑ ω, p ω * ∏ j ∈ J', g ω j) →
    |Real.log (∑ ω, p ω * ∏ j ∈ insert a J, g ω j) - Real.log (∑ ω, p ω * ∏ j ∈ J, g ω j)
      - Real.log (∑ ω, p ω * g ω a)| ≤ 32 / η ^ 2 * (s a * ∑ j ∈ J, s j)

/-- N04. BT Lemma 6: `|h| ≤ C_h ∑_{i<j} s_i s_j`, `C_h = 32/η²` (written with ordered pairs, so `16/η²`). -/
def ItemN04 : Prop :=
  ItemN03 → ∀ (Ω : Type) [Fintype Ω] (n : ℕ) (p : Ω → ℝ) (g : Ω → Fin n → ℝ) (s : Fin n → ℝ) (η : ℝ),
    0 < η → (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 →
    (∀ ω j, |g ω j| ≤ 1) → (∀ j, 0 ≤ s j) → (∀ ω j, |1 - g ω j| ≤ 4 * s j) →
    (∀ J' : Finset (Fin n), η ≤ ∑ ω, p ω * ∏ j ∈ J', g ω j) →
    |Real.log (∑ ω, p ω * ∏ j, g ω j) - ∑ j, Real.log (∑ ω, p ω * g ω j)| ≤
      16 / η ^ 2 * ∑ q ∈ (Finset.univ : Finset (Fin n)).offDiag, s q.1 * s q.2

/-- N05. `1 - cos kx ≤ 4 (1 - cos x)` for `|k| ≤ 2`. -/
def ItemN05 : Prop := ∀ (k : ℤ) (x : ℝ), |k| ≤ 2 → |1 - Real.cos ((k : ℝ) * x)| ≤ 4 * (1 - Real.cos x)

/-- N06. Jensen for the logarithm, uniform average. -/
def ItemN06 : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y : ι → ℝ), (∀ i, 0 < y i) →
    ∑ i, ((Fintype.card ι : ℝ))⁻¹ * Real.log (y i) ≤ Real.log (∑ i, ((Fintype.card ι : ℝ))⁻¹ * y i)

/-- Two coordinates under a random permutation (BT 6.4). -/
def PermPair : Prop :=
  ∀ (n : ℕ) (s : Fin n → ℝ) (p q : Fin n), p ≠ q → (∀ j, 0 ≤ s j) →
    ∑ σ : Equiv.Perm (Fin n), ((n.factorial : ℝ))⁻¹ * (s (σ p) * s (σ q)) ≤
      (∑ j, s j) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))

/-- N07. `PermPair`, from 2-transitivity. -/
def ItemN07 : Prop := ItemT13 → PermPair

/-- N08. BT Proposition 7 without the constants: Jensen over the random partitions. -/
def ItemN08 : Prop :=
  ItemN06 → PermPair → ∀ (n b : ℕ) (tT : (Fin b → ℝ) → ℝ) (lr : ℝ → ℝ) (C : ℝ), 2 ≤ b → 1 ≤ n → 0 ≤ C →
    (∀ y, 0 < tT y) →
    (∀ y : Fin b → ℝ, ∑ j, lr (y j) -
      C * ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag, (1 - Real.cos (y q.1)) * (1 - Real.cos (y q.2)) ≤
        Real.log (tT y)) →
    ∀ x : Fin (∑ _i : Fin n, b) → ℝ,
      0 < permAvg (prodT (fun _ : Fin n => b) fun _ => tT) x ∧
      ∑ k, lr (x k) - C * ((b : ℝ) - 1) / ((n : ℝ) * (b : ℝ) - 1) * Sx x ^ 2 ≤
        Real.log (permAvg (prodT (fun _ : Fin n => b) fun _ => tT) x)

/-- N09 (= pilot P1, unchanged). The marginal inequality (BT 6.2). -/
def ItemN09 : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ 2 → |1 - (3 / 5 : ℝ) * s| * Real.exp (s / 40) ≤ (1 - (27 / 100 : ℝ) * s) ^ 2

/-- N10. The tile entropy (BT (6.1)), with an explicit lower bound for `η₀`. -/
def ItemN10 : Prop :=
  (4 : ℝ) / 10 ^ 66 + 1 / (Nat.multinomial Finset.univ tileM : ℝ) ≤ q0 ^ 200

/-! ## C. Carries (BT section 8) -/

/-- C01. BT Lemma 0: a relation is an accepted run. -/
def ItemC01 : Prop :=
  ∀ (N : ℕ) (u : Fin N → ℤ), ∑ k : Fin N, u k * palCoeff N k = 0 →
    ∃ s, run (0, 0) (List.ofFn u) = some s ∧ Accepting s

/-- C02. BT Lemma 8: accepted runs with digits `|d| ≤ 8` stay inside the seven relevant states. -/
def ItemC02 : Prop :=
  ∀ (l : List ℤ) (s : ℤ × ℤ), (∀ d ∈ l, |d| ≤ 8) → run (0, 0) l = some s → Accepting s →
    runW (fun _ => 1) (0, 0) l = 1

/-- C03. A vector of length `∑ κ_i` read in order is the concatenation of its sub-blocks. -/
def ItemC03 : Prop :=
  ∀ (R : ℕ) (κ : Fin R → ℕ) (v : Fin (∑ i, κ i) → ℤ),
    List.ofFn v = (List.ofFn fun i => List.ofFn (restr κ v i)).flatten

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
    ∑ u ∈ Fintype.piFinset (fun i => box H (κ i)),
      (∏ i, μ i (u i)) * runW (fun _ => 1) s (List.ofFn fun i => List.ofFn (u i)).flatten ≤ ∏ i, b i

/-- C05. Iteration of a one-digit inequality `A w ≤ Λ w`. -/
def ItemC05 : Prop :=
  ∀ (H : ℕ) (r : ℤ → ℝ) (w : ℤ × ℤ → ℝ) (L : ℝ), (∀ d, 0 ≤ r d) → 0 ≤ L →
    (∀ s ∈ relStates, ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), r d * runW w s [d] ≤ L * w s) →
    ∀ (n : ℕ), ∀ s ∈ relStates, ∑ v ∈ box H n, (∏ j, r (v j)) * runW w s (List.ofFn v) ≤ L ^ n * w s

/-- C06. BT Lemma 9, the counting part. -/
def ItemC06 : Prop :=
  ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ) (v : Fin n → ℤ), 1 ≤ n → m ∈ types H n →
    typeMu n m v * clsN n m ^ 2 * ∏ k, ((m k : ℝ) / (n : ℝ)) ^ m k ≤ ∏ j, rho (fun k => (m k : ℝ) / (n : ℝ)) (v j)

/-- C07. BT Lemma 9: a type class is the most likely one for its own frequencies. -/
def ItemC07 : Prop :=
  ∀ (H n : ℕ) (m : Fin (H + 1) → ℕ), 1 ≤ n → m ∈ types H n →
    1 ≤ ((types H n).card : ℝ) * ((Nat.multinomial Finset.univ m : ℝ) * ∏ k, ((m k : ℝ) / (n : ℝ)) ^ m k)

/-- C08. BT (8.1), with `y` at least the minimum. -/
def ItemC08 : Prop :=
  ∀ (β : Fin 9 → ℝ) (y : ℝ), (∀ k, 0 ≤ β k) → ∑ k, β k = 1 → min (β 0 + β 1) (β 7 + β 8) ≤ y → y ≤ 1 / 2 →
    rho (H := 8) β 0 ≤ 1 ∧ rho (H := 8) β 3 ≤ 1 / Real.sqrt 2 ∧ rho (H := 8) β 6 ≤ 1 / 2 ∧
    rho (H := 8) β 7 ≤ r7 y ∧ rho (H := 8) β 4 ≤ r4 y

/-- C09. The rows of the one-digit operator (BT 8.4), read off the 15 transitions. -/
def ItemC09 : Prop :=
  ∀ (r : ℤ → ℝ) (wA wC wD L : ℝ), (∀ d, r (-d) = r d) →
    r 0 + 2 * r 3 * wA ≤ L → r 7 * wC ≤ L * wA → r 4 * wC + r 7 * wD ≤ L * wC →
    r 3 + r 0 * wA + r 6 * wA ≤ L * wD →
    ∀ s ∈ relStates, ∑ d ∈ Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ), r d * runW (wvec wA wC wD) s [d] ≤
      L * wvec wA wC wD s

/-- C10. The weight-vector inequality, BT (8.2). -/
def ItemC10 : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ 1 / 2 →
    y * (1 - y) ≤ (Real.exp (12 / 5 * y) - 1) *
      (Real.exp (12 / 5 * y) ^ 2 * (Real.exp (12 / 5 * y) - r4 y) - 3 / 2 * (y * (1 - y)))

/-- C11. The weight vector exists (BT Lemmas 10 and 11, with 100 in place of 62). -/
def ItemC11 : Prop :=
  ItemC10 → ∀ (n : ℕ) (y : ℝ), 2 ≤ n → 1 / (n : ℝ) ≤ y → y ≤ 1 / 2 → ∃ wA wC wD : ℝ,
    (1 / (n : ℝ) ≤ wA ∧ 1 / (n : ℝ) ≤ wC ∧ 1 / (n : ℝ) ≤ wD) ∧ (wA ≤ 100 ∧ wC ≤ 100 ∧ wD ≤ 100) ∧
    1 + 2 * (1 / Real.sqrt 2) * wA ≤ Real.exp (12 / 5 * y) ∧
    r7 y * wC ≤ Real.exp (12 / 5 * y) * wA ∧
    r4 y * wC + r7 y * wD ≤ Real.exp (12 / 5 * y) * wC ∧
    1 / Real.sqrt 2 + 1 * wA + 1 / 2 * wA ≤ Real.exp (12 / 5 * y) * wD

/-- C12. BT 8.6: with digits `|d| ≤ 2` only the zero word can be read. -/
def ItemC12 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℤ), 2 ≤ n → v ∈ box 2 n → v ≠ 0 → ∀ s ∈ relStates,
    runW (fun _ => 1) s (List.ofFn v) = 0

/-- C13. `ϱ` is even and nonnegative. -/
def ItemC13 : Prop := ∀ (H : ℕ) (β : Fin (H + 1) → ℝ) (d : ℤ), rho β (-d) = rho β d ∧ 0 ≤ rho β d

/-- C14. `0 ≤ runW 1 ≤ 1`, and comparison of `runW 1` with `runW g`. -/
def ItemC14 : Prop :=
  ∀ (l : List ℤ) (s : ℤ × ℤ), s ∈ relStates →
    (0 ≤ runW (fun _ => 1) s l ∧ runW (fun _ => 1) s l ≤ 1) ∧
    ∀ (g : ℤ × ℤ → ℝ) (c : ℝ), 0 ≤ c → (∀ s' ∈ relStates, 1 ≤ c * g s') →
      runW (fun _ => 1) s l ≤ c * runW g s l

/-! ## K. Cutting, Lemma 4, elementary inequalities, size of `K` -/

/-- K01. Sub-blocks of lengths `⌊√K⌋` and `⌊√K⌋ + 1` (BT 5.1). -/
def ItemK01 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ (R : ℕ) (κ : Fin R → ℕ), K = ∑ i, κ i ∧
    (∀ i, K.sqrt ≤ κ i ∧ κ i ≤ K.sqrt + 1) ∧ R * K.sqrt ≤ K ∧ R ≤ K.sqrt + 2

/-- K02. BT Lemma 4: a large class with digits in `{2,...,6}` (pigeonhole). -/
def ItemK02 : Prop :=
  ∀ n : ℕ, ∃ m ∈ types 8 n, (m 0 = 0 ∧ m 1 = 0 ∧ m 7 = 0 ∧ m 8 = 0) ∧
    (5 : ℝ) ^ n ≤ clsN (H := 8) n m * ((n : ℝ) + 1) ^ 4

/-- K03. BT Lemma 4, numerical part. -/
def ItemK03 : Prop := ∀ n : ℕ, 1000 ≤ n → ((n : ℝ) + 1) ^ 4 ≤ (5 * q0) ^ n

/-- K04. BT 7.1 (i). -/
def ItemK04 : Prop := ∀ θ : ℝ, digitF θ ≤ Real.exp (-(3 / 5) * (1 - Real.cos θ))

/-- K05. BT 7.2, case 1. -/
def ItemK05 : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), Sx x ≤ 1 / 2 → 1 - 3 / 5 * Sx x ≤ Fprod digitF x

/-- K06. Size of `K`, far part (BT 7.3). -/
def ItemK06 : Prop :=
  ∀ k : ℝ, (10 : ℝ) ^ 147 ≤ k →
    24 * (k + 2) * Real.log (k + 2) + (Real.log 9 + 6 / 5) * (k + 1) + Real.log 50000 ≤ 1 / 10 ^ 142 * k ^ 2

/-- K07. Size of `K`, polynomial factors (BT 7.5, 8.7). -/
def ItemK07 : Prop :=
  ∀ k : ℝ, (10 : ℝ) ^ 147 ≤ k → 1200 * (k + 2) ^ 17 ≤ Real.exp (1 / 10 ^ 6 * k)

/-- K08. The final rate, (BT 9.1): `ε = 0.00404`. -/
def ItemK08 : Prop := q0 * Real.exp (404 / 100000 + 1 / 10 ^ 6) ≤ (3 : ℝ) ^ (-(6739 / 10000 : ℝ))


/-- K10. `h₀ ≤ 0.749` and `100 e^{12/5} ≤ 1200`. -/
def ItemK10 : Prop := Real.exp (-(749 / 1000)) ≤ q0 ∧ 100 * Real.exp (12 / 5) ≤ 1200

/-! ## All items -/

/-- The conjunction of all items. -/
structure AllItems : Prop where
  P01 : ItemP01
  P02 : ItemP02
  P03 : ItemP03
  P04 : ItemP04
  P05 : ItemP05
  P06 : ItemP06
  P07 : ItemP07
  P08 : ItemP08
  T01 : ItemT01
  T02 : ItemT02
  T03 : ItemT03
  T04 : ItemT04
  T05 : ItemT05
  T06 : ItemT06
  T07 : ItemT07
  T08 : ItemT08
  T09 : ItemT09
  T10 : ItemT10
  T11 : ItemT11
  T12 : ItemT12
  T13 : ItemT13
  T14 : ItemT14
  S03 : ItemS03
  S04 : ItemS04
  S01 : ItemS01
  S02 : ItemS02
  A01 : ItemA01
  A02 : ItemA02
  AW1 : ItemAW1
  AW2 : ItemAW2
  AW3 : ItemAW3
  AW4 : ItemAW4
  AW5 : ItemAW5
  B01 : ItemB01
  BW1 : ItemBW1
  BW2 : ItemBW2
  BW3 : ItemBW3
  BW4 : ItemBW4
  BW5 : ItemBW5
  N01 : ItemN01
  N02 : ItemN02
  N03 : ItemN03
  N04 : ItemN04
  N05 : ItemN05
  N06 : ItemN06
  N07 : ItemN07
  N08 : ItemN08
  N09 : ItemN09
  N10 : ItemN10
  C01 : ItemC01
  C02 : ItemC02
  C03 : ItemC03
  C15 : ItemC15
  C16 : ItemC16
  C17 : ItemC17
  C04 : ItemC04
  C05 : ItemC05
  C06 : ItemC06
  C07 : ItemC07
  C08 : ItemC08
  C09 : ItemC09
  C10 : ItemC10
  C11 : ItemC11
  C12 : ItemC12
  C13 : ItemC13
  C14 : ItemC14
  K01 : ItemK01
  K02 : ItemK02
  K03 : ItemK03
  K04 : ItemK04
  K05 : ItemK05
  K06 : ItemK06
  K07 : ItemK07
  K08 : ItemK08
  K10 : ItemK10

end B3Block
