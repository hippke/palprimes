import KappaP.R2Sieve
import KappaOmega2.StatementsK
import B3Level.Defs

/-!
# Definitions (frozen)

Section 1: the target statements, in elementary terms. Sections 2 to 5: notions used only inside the proof.
Sources: R1B = `notes/kappap/paper/R1B_kappa.txt`, S2 = `notes/kappap/paper/S2_theorem_N.txt` (excerpts).

Objects taken from the libraries: `Palprimes.ee t = e(t)`, `Palprimes.cK b N k = b^k + b^(2N-k)` (`k < N`; `b^N` for `k ≥ N`),
`Palprimes.bigB b = b³ - b`, `Palprimes.redRes q` (reduced residues), `KappaOmega2.xx b N = b^(2N+1)`,
`KappaOmega2.Gg X a t = ∑_{n<X} a(n) e(nt)`, `KappaOmega2.IsDigitWeight X a` (`a ≥ 0`, `∑_{n<X} a(n) = 1`),
`KappaOmega2.mw4 X a = ∫ |Gg X a|⁴` (additive energy), `KappaOmega2.Mmid W t = W⁻¹ ∑_{w<W} e(wt)`,
`KappaOmega2.trigEval S κ t = κ₀ + 2 ∑_{1≤s≤S} κ_s cos 2πst`, `B3Block.box H K = [-H,H]^K`, `B3Level.IsLaw` (symmetric law on
the box). Namespaces are not opened (`Omega3` and `KappaOmega2` have many equal names).
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace KappaP

open Palprimes (ee cK bigB redRes)
open KappaOmega2 (xx Gg mw4 IsDigitWeight Mmid trigEval)
open B3Block (box)
open B3Level (IsLaw)

/-! ## 1. The targets -/

/-- Number of mirrored outer digit pairs, `m = ⌊37(2N+1)/100⌋`. -/
def mK (N : ℕ) : ℕ := 37 * (2 * N + 1) / 100

/-- Length of the free middle block. -/
def ellK (N : ℕ) : ℕ := 2 * N + 1 - 2 * mK N

/-- `W = b^ℓ`, the number of middle blocks. -/
def WK (b N : ℕ) : ℕ := b ^ ellK N

/-- κ-palindrome, `κ = 37/50`: the first `⌊37L/100⌋` digits mirror the last ones (`L` = number of digits). -/
def IsKappaPal (b n : ℕ) : Prop :=
  ∀ i < 37 * (Nat.digits b n).length / 100,
    (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0

instance (b n : ℕ) : Decidable (IsKappaPal b n) := by unfold IsKappaPal; infer_instance

/-- κ-palindromes with exactly `2N + 1` digits, coprime to `b³ − b`. -/
def kpiStar (b N : ℕ) : Finset ℕ :=
  (Ico (b ^ (2 * N)) (b ^ (2 * N + 1))).filter (fun n => IsKappaPal b n ∧ Nat.Coprime n (bigB b))

/-- **T1.** In every base `b ≥ 3` there are infinitely many κ-palindromes (`κ = 37/50`) with `Ω ≤ 2`.
Compare `KappaOmega2.MainTheoremK` (`κ = 7/10`). -/
def MainTheoremK : Prop :=
  ∀ b : ℕ, 3 ≤ b → {n : ℕ | IsKappaPal b n ∧ Nat.IsAtMostAlmostPrime 2 n}.Infinite

/-- **T1, counting form.** Compare `KappaOmega2.MainCountK`. -/
def MainCountK : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ mK N * (WK b N : ℝ) / Real.log (xx b N) ≤
      (#((kpiStar b N).filter (fun n => Ω n ≤ 2 ∧ ∀ p ∈ n.primeFactors, xx b N ^ (1 / 167 : ℝ) < (p : ℝ))) : ℝ)

/-- **T2.** In every base `b ≥ 3` there are infinitely many `n` with `Ω(n) ≤ 2` and a base-`b` palindrome `m` with
`|n - m| < n^(13/100)`. -/
def MainNear : Prop :=
  ∀ b : ℕ, 3 ≤ b → {n : ℕ | Nat.IsAtMostAlmostPrime 2 n ∧ ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧
    |(n : ℝ) - m| < (n : ℝ) ^ (13 / 100 : ℝ)}.Infinite

/-- `n` is a base-`b` palindrome except for its lowest `f` digits (`B2Cons.PalExcept` for `b = 2`). -/
def PalExcept (b f n : ℕ) : Prop := ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧ n / b ^ f = m / b ^ f

/-- Number of free digits at each end, `f = ⌊13N/50⌋` (13 % of `2N`). -/
def fN (N : ℕ) : ℕ := 13 * N / 50

/-- The core has `2 nN + 1` digits. -/
def nN (N : ℕ) : ℕ := N - fN N

open Classical in
/-- **T2, counting form** (the shape of `B2Cons.AlmostPalCountB2`): palindromes except for the lowest `f` digits. -/
def MainNearCount : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ nN N * (b : ℝ) ^ (2 * fN N) / Real.log (xx b N) ≤
      (#((Ico (b ^ (2 * N)) (b ^ (2 * N + 1))).filter fun n => Ω n ≤ 2 ∧
        (∀ p ∈ n.primeFactors, xx b N ^ (1 / 167 : ℝ) < (p : ℝ)) ∧ PalExcept b (fN N) n) : ℝ)

/-! ## 2. The abstract problem: a family of laws `a N` on the integers below `x = b^(2N+1)`

The transform of the law is `Gg (b^(2N+1)) (a N)`. Sections 2 and the items `A..` do not know about digits. -/

/-- Probability laws below `x`, with `a(1) = 0`. -/
def FamLaw (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, IsDigitWeight (b ^ (2 * N + 1)) (a N) ∧ a N 1 = 0

/-- The integers `2 ≤ n < X` coprime to `b³ - b`. -/
def Sfam (b X : ℕ) : Finset ℕ := (Ico 2 X).filter fun n => Nat.Coprime n (bigB b)

/-- A positive proportion of the mass lies on integers coprime to `b³ - b`. -/
def FamMass (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c ≤ ∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n

/-- The interface `MajK` of R1B 4.3: a cosine sum with nonnegative coefficients `c`, integer frequencies `|φ| ≤ A x`, total
mass `≤ A` and mass `≤ V` at frequency 0 majorises `|F|^p`. -/
def CosMaj (x : ℝ) (F : ℝ → ℂ) (p V A : ℝ) : Prop :=
  ∃ (ι : Type) (I : Finset ι) (c : ι → ℝ) (φ : ι → ℤ), (∀ i ∈ I, 0 ≤ c i) ∧
    (∀ α : ℝ, ‖F α‖ ^ p ≤ ∑ i ∈ I, c i * Real.cos (2 * Real.pi * (φ i : ℝ) * α)) ∧
    ∑ i ∈ I with φ i = 0, c i ≤ V ∧ ∑ i ∈ I, c i ≤ A ∧ ∀ i ∈ I, |(φ i : ℝ)| ≤ A * x

/-- A majorant whose zero-mass is smaller than `x^(-85/167)`: the level of distribution `85/167` for the small values. -/
def FamMaj (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ p A δ : ℝ, 0 < p ∧ p < 1 ∧ 1 ≤ A ∧ 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    CosMaj (xx b N) (Gg (b ^ (2 * N + 1)) (a N)) p (xx b N ^ (-(85 / 167 + δ))) A

/-- A window: after dilation by a power of `b`, `|F|` is at most the transform of nonnegative weights on `[0, X)` with
additive energy at most `E`. -/
def Win (b : ℕ) (F : ℝ → ℂ) (X : ℕ) (E : ℝ) : Prop :=
  ∃ (e : ℕ) (a : ℕ → ℝ), (∀ n, 0 ≤ a n) ∧ (∀ α : ℝ, ‖F α‖ ≤ ‖Gg X a ((b : ℝ) ^ e * α)‖) ∧ mw4 X a ≤ E

/-- For every size `D` of moduli a window that controls the large values, with a power saving. -/
def FamWin (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ σ C : ℝ, 0 < σ ∧ 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ D : ℕ,
    xx b N ^ (1 / 200 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ xx b N ^ (85 / 167 : ℝ) →
    ∃ (X : ℕ) (E : ℝ), Win b (Gg (b ^ (2 * N + 1)) (a N)) X E ∧
      ((D : ℝ) ^ 2 + X) * E ≤ C * D * xx b N ^ (-σ)

/-- Small moduli: a free block of digits. -/
def FamSmall (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ A : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q h k : ℕ, 2 ≤ q → Nat.Coprime q (bigB b) → Nat.Coprime h q →
    ‖Gg (b ^ (2 * N + 1)) (a N) ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖ ≤ A * q * xx b N ^ (-(1 / 10) : ℝ)

/-- The conclusion for the family: `Ω ≤ 2`, all prime factors above `x^(1/167)`. -/
def FamGood (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c / Real.log (xx b N) ≤ ∑ n ∈ (Sfam b (b ^ (2 * N + 1))).filter
      (fun n => Ω n ≤ 2 ∧ ∀ p ∈ n.primeFactors, xx b N ^ (1 / 167 : ℝ) < (p : ℝ)), a N n

/-! Intermediate sums. -/

/-- One dyadic block of moduli. -/
noncomputable def blockF (b : ℕ) (F : ℝ → ℂ) (D : ℕ) (β : ℝ) : ℝ :=
  ∑ d ∈ (Ico D (2 * D)).filter (fun d => Nat.Coprime d b), ∑ h ∈ redRes d, ‖F ((h : ℝ) / d + β)‖

/-- The primes in `[Q, 2Q)`. -/
def primesIn (Q : ℕ) : Finset ℕ := (Ico Q (2 * Q)).filter Nat.Prime

/-- One dyadic block of squares of primes. -/
noncomputable def sqBlock (F : ℝ → ℂ) (Q : ℕ) : ℝ :=
  ∑ r ∈ primesIn Q, ((r : ℝ) ^ 2)⁻¹ * ∑ h ∈ range (r ^ 2), ‖F ((h : ℝ) / ((r ^ 2 : ℕ) : ℝ))‖

/-- The Farey total with `3^ω` weights at the shift `k/(b³ - b)`. -/
noncomputable def fareyF (b : ℕ) (F : ℝ → ℂ) (D k : ℕ) : ℝ :=
  ∑ q ∈ (Icc 2 D).filter (fun q => Nat.Coprime q (bigB b)),
    (3 : ℝ) ^ ω q / q * ∑ h ∈ redRes q, ‖F ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖

/-- The same over any finite set of moduli. -/
noncomputable def fareyS (b : ℕ) (F : ℝ → ℂ) (Qs : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ q ∈ Qs, (3 : ℝ) ^ ω q / q * ∑ h ∈ redRes q, ‖F ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖

/-- Power saving in every dyadic block of moduli. -/
def SaveLevel (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ D : ℕ,
    xx b N ^ (1 / 200 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ xx b N ^ (85 / 167 : ℝ) → ∀ β : ℝ,
      blockF b (Gg (b ^ (2 * N + 1)) (a N)) D β ≤ D * xx b N ^ (-η)

/-- Power saving in every dyadic block of squares of primes. -/
def SaveSq (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Q : ℕ,
    xx b N ^ (1 / 200 : ℝ) ≤ (Q : ℝ) → (Q : ℝ) ≤ xx b N ^ (85 / 167 : ℝ) →
      sqBlock (Gg (b ^ (2 * N + 1)) (a N)) Q ≤ xx b N ^ (-η)

/-- Power saving in the Farey total up to `x^(85/167)`. -/
def SaveFarey (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < bigB b,
    fareyF b (Gg (b ^ (2 * N + 1)) (a N)) ⌊xx b N ^ (85 / 167 : ℝ)⌋₊ k ≤ xx b N ^ (-η)

/-- Power saving for the moduli `q ≤ 2x^(1/200)`. -/
def SaveFareyLo (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ,
    fareyS b (Gg (b ^ (2 * N + 1)) (a N))
      ((Icc 2 ⌊2 * xx b N ^ (1 / 200 : ℝ)⌋₊).filter fun q => Nat.Coprime q (bigB b)) k ≤ xx b N ^ (-η)

/-- Power saving for the moduli `2x^(1/200) < q ≤ x^(85/167)`. -/
def SaveFareyHi (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ,
    fareyS b (Gg (b ^ (2 * N + 1)) (a N))
      ((Ioc ⌊2 * xx b N ^ (1 / 200 : ℝ)⌋₊ ⌊xx b N ^ (85 / 167 : ℝ)⌋₊).filter fun q => Nat.Coprime q (bigB b)) k ≤
        xx b N ^ (-η)

/-- The remainder sum of the sieve (`Omega3.R2.levelSumB`) is small. -/
def LevelSmall (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    Omega3.R2.levelSumB b (Sfam b (b ^ (2 * N + 1))) (a N) (∑ n ∈ Sfam b (b ^ (2 * N + 1)), a N n)
      ⌊xx b N ^ (85 / 167 : ℝ)⌋₊ ≤ 1 / Real.log (xx b N) ^ 2

/-- The square sum of the sieve (`Omega3.R2.sqSum`) is small. -/
def SquaresSmall (b : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    Omega3.R2.sqSum (Sfam b (b ^ (2 * N + 1))) (a N) (xx b N ^ (85 / 167 : ℝ)) ≤ 1 / Real.log (xx b N) ^ 2

/-! ## 3. Digit laws: `n = ∑_{i<j} t_i c_i` with independent digits `0 ≤ t_i < B_i` of weights `g_i` -/

/-- The digit vectors. -/
def dbox (j : ℕ) (B : ℕ → ℕ) : Finset (Fin j → ℕ) := Fintype.piFinset fun i : Fin j => range (B i)

/-- The value of a digit vector. -/
def dval (j : ℕ) (c : ℕ → ℕ) (t : Fin j → ℕ) : ℕ := ∑ i : Fin j, t i * c i

/-- The law of the value. -/
noncomputable def dlaw (j : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ dbox j B, if dval j c t = n then ∏ i : Fin j, g i (t i) else 0

/-- No additive relation of order 2 between the digits (`t₁ + t₂ - t₃ - t₄`). -/
def NoRel (j : ℕ) (B c : ℕ → ℕ) : Prop :=
  ∀ t : ℕ → ℤ, (∀ i < j, |t i| ≤ 2 * (B i : ℤ) - 2) → ∑ i ∈ range j, t i * (c i : ℤ) = 0 → ∀ i < j, t i = 0

/-- The additive self-convolution of `a` on `[0, X)`; `mw4 X a = ∑_{s < 2X-1} (conv2 X a s)²` by `rfl`. -/
noncomputable def conv2 (X : ℕ) (a : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ i ∈ range (s + 1), if i < X ∧ s - i < X then a i * a (s - i) else 0

/-- The uniform law on `[0, W)`. -/
noncomputable def unifW (W a : ℕ) : ℝ := if a < W then 1 / (W : ℝ) else 0

/-- The uniform law on `[V, 2V)`. -/
noncomputable def hiW (V a : ℕ) : ℝ := if V ≤ a ∧ a < 2 * V then 1 / (V : ℝ) else 0

/-! ### The law of T1: `n = ∑_{k<m} u_k (b^k + b^(2N-k)) + w b^m` -/

/-- Digit ranges of T1. -/
def kB (b N i : ℕ) : ℕ := if i < mK N then b else WK b N
/-- Coefficients of T1. -/
def kC (b N i : ℕ) : ℕ := if i < mK N then cK b N i else b ^ mK N
/-- Weights of T1. -/
noncomputable def kG (b : ℕ) (g : ℕ → ℝ) (N i : ℕ) : ℕ → ℝ := if i < mK N then g else unifW (WK b N)
/-- The law of T1. -/
noncomputable def aK (b : ℕ) (g : ℕ → ℝ) (N : ℕ) : ℕ → ℝ := dlaw (mK N + 1) (kB b N) (kC b N) (kG b g N)

/-! ### The law of T2: low end `v < b^(f-1)`, core `b^f ∑_{1≤k≤n} u_k c_k` (the outermost core digit is 0), high end
`w b^(2N+1-f)` with `b^(f-1) ≤ w < 2b^(f-1)`; `f = fN N`, `n = nN N`. No carries between the three parts. -/

/-- `V = b^(f-1)`. -/
def VN (b N : ℕ) : ℕ := b ^ (fN N - 1)
/-- Digit ranges of T2. -/
def nB (b N i : ℕ) : ℕ := if i = 0 then VN b N else if i ≤ nN N then b else 2 * VN b N
/-- Coefficients of T2 (`cK b n n = b^n` is the central digit). -/
def nC (b N i : ℕ) : ℕ :=
  if i = 0 then 1 else if i ≤ nN N then b ^ fN N * cK b (nN N) i else b ^ (2 * N + 1 - fN N)
/-- Weights of T2. -/
noncomputable def nG (b : ℕ) (g : ℕ → ℝ) (N i : ℕ) : ℕ → ℝ :=
  if i = 0 then unifW (VN b N) else if i ≤ nN N then g else hiW (VN b N)
/-- The law of T2. -/
noncomputable def aN (b : ℕ) (g : ℕ → ℝ) (N : ℕ) : ℕ → ℝ := dlaw (nN N + 2) (nB b N) (nC b N) (nG b g N)

/-! ## 4. Blocks in base `b` -/

/-- `∏ |G_g(y_i)|^p ≤ ∑ μ(v) cos(2π v·y)`. -/
def BMajor (b : ℕ) (g : ℕ → ℝ) (H K : ℕ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ) : Prop :=
  ∀ y : Fin K → ℝ, ∏ i, ‖Gg b g (y i)‖ ^ p ≤ ∑ v ∈ box H K, μ v * Real.cos (2 * Real.pi * ∑ i, (v i : ℝ) * y i)

/-- `M` blocks of digits. -/
def ubox (H K M : ℕ) : Finset (Fin M → Fin K → ℤ) := Fintype.piFinset fun _ : Fin M => box H K

/-- The linear form `∑_j t_j C(j)` of the flattened digits `t_(mK+i) = u m i`. -/
def uform {K M : ℕ} (C : ℕ → ℕ) (u : Fin M → Fin K → ℤ) : ℤ := ∑ m, ∑ i, u m i * (C (m * K + i) : ℤ)

/-- The palindrome form of length `2MK+1`: coefficients `b^j + b^(2MK-j)`. -/
def palW (b : ℕ) {K M : ℕ} (u : Fin M → Fin K → ℤ) : ℤ := uform (fun j => b ^ j + b ^ (2 * (M * K) - j)) u

/-- The carry quantity `ν(M)`. -/
noncomputable def nuP (b H K : ℕ) (μ : (Fin K → ℤ) → ℝ) (M : ℕ) : ℝ :=
  ∑ u ∈ ubox H K M with palW b u = 0, ∏ m, μ (u m)

/-- A block of exponent `p`, degree `H`, length `K` and rate `ρ` for the digit weight `g` (all that is used of bases 3, 4
and of the Fejér majorant). -/
def BlockP (b : ℕ) (g : ℕ → ℝ) (H K : ℕ) (p ρ : ℝ) : Prop :=
  ∃ μ : (Fin K → ℤ) → ℝ, IsLaw H K μ ∧ BMajor b g H K p μ ∧
    ∀ M : ℕ, nuP b H K μ M ≤ (b : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ)))

/-- The weights. -/
def GoodG (b : ℕ) (g : ℕ → ℝ) : Prop :=
  IsDigitWeight b g ∧ 0 < g 1 ∧ (∀ a, g a ≤ 1 / 2) ∧ mw4 b g < 1 / (b : ℝ)

/-- The numerical conditions on a block. `H ≤ (b-1)²(b+1)` is Lemma R' (R1B 1.4), the last one is the level. -/
def GoodPar (b H K : ℕ) (p ρ : ℝ) : Prop :=
  H ≤ (b - 1) ^ 2 * (b + 1) ∧ 1 ≤ K ∧ 1 / 2 ≤ p ∧ p < 1 ∧ 85 / 167 < 37 / 100 * ρ + 26 / 100 * p

/-- Everything the proof needs to know about the base `b`. -/
def BaseData (b : ℕ) : Prop :=
  ∃ (g : ℕ → ℝ) (H K : ℕ) (p ρ : ℝ), GoodG b g ∧ GoodPar b H K p ρ ∧ BlockP b g H K p ρ

/-- The base-4 weights `(1/5, 3/10, 3/10, 1/5)` (`B4Block.gW`; `B4Level` is not imported because its sieve files clash with
those of `B3Level`). -/
noncomputable def g4 (a : ℕ) : ℝ :=
  if a = 0 then 1 / 5 else if a = 1 then 3 / 10 else if a = 2 then 3 / 10 else if a = 3 then 1 / 5 else 0

/-! ## 5. Frequencies -/

/-- T1: frequencies of block product times middle majorant; the `M` blocks are flush against the middle. -/
def freqK (b N K M : ℕ) (q : (Fin M → Fin K → ℤ) × ℤ) : ℤ :=
  uform (fun j => cK b N (mK N - M * K + j)) q.1 + q.2 * ((b ^ mK N : ℕ) : ℤ)

/-- T2: frequencies of block product times the majorants of the two ends; blocks flush against the centre of the core. -/
def freqN (b N K M : ℕ) (q : ((Fin M → Fin K → ℤ) × ℤ) × ℤ) : ℤ :=
  (uform (fun j => b ^ fN N * cK b (nN N) (nN N - M * K + j)) q.1.1 + q.1.2 * 1) + q.2 * ((b ^ (2 * N + 1 - fN N) : ℕ) : ℤ)

/-- The symmetric interval `[-S, S]`. -/
def sint (S : ℕ) : Finset ℤ := Icc (-(S : ℤ)) (S : ℤ)

end KappaP
