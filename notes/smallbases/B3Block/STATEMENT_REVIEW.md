# Review of the main statement

## 1. `IsBlock f H K μ` (Defs.lean)
`μ : (Fin K → ℤ) → ℝ` is the coefficient function v ↦ T^(v).

| Field | BLOCK_THEOREM 1.2 | TRANSFER section 1 |
|---|---|---|
| `nonneg` | law | (B2) |
| `supp` (μ = 0 outside [-H,H]^K) | ξ ∈ {-8..8}^K | degree ≤ H in (B1) |
| `mass` (∑ μ = 1) | law | (B4) T(0) = 1 |
| `symm` (μ(-v) = μ(v)) | T real | T real in (B1) |
| `major` (∏ f(x_j) ≤ ∑ μ(v) cos(v·x), all real x) | T ≥ F_K | (B3) |

- **Realness.** T(x) = ∑ μ(v) e^{iv·x} is real for all x iff its sine part vanishes iff μ is even (uniqueness of Fourier coefficients). `symm` is
  the elementary form. `sine_part` in `TestStatements.lean` proves that `symm` gives a vanishing sine part, so the cosine sum in `major` is T itself.
- **Angles.** TRANSFER uses e(v·y) = e^{2πi v·y}, y on the torus. Here x = 2πy runs over all real vectors. `digitF` is |G| for the weights (3/10, 2/5, 3/10): proved
  as an `example` in `TestStatements.lean` (Theorem A needs a = 3/10 in (0.17999, 0.48450): true).
- `f` is a parameter; the main theorem uses `digitF`.

## 2. `carryNu H K μ N M`
ν(M) = ∑ ∏_m μ(u^(m)) over u ∈ ([-H,H]^K)^M with W(u) = 0, W(u) = ∑_m ∑_i u^(m)_i c_{N-MK+mK+i}, c_k = 3^k + 3^(2N-k). This is TRANSFER's placement, "flush against the centre",
coordinate 0 of block 0 outermost (TRANSFER counts blocks from 1). Natural subtraction `N - M*K` is exact because the theorem assumes `M*K ≤ N`, and `2*N - k` because k < N.
ν is the sum form of TRANSFER, not the integral (the two agree by orthogonality; Theorem A uses both, the integral only in the definition).
The automaton (`step`, `run`, `Accepting`) is TRANSFER section 3 verbatim. `relStates`, `runW`, `rowSum` are only used inside the proof.

## 3. `MainTheorem1`
∀ K, 200 ∣ K → 10^294 ≤ K → ∃ μ, IsBlock digitF 8 K μ ∧ ∀ N M, M·K ≤ N → ν(M) ≤ 3^(-(6739/10000)·(K·M)).

- **Means ψ - Δ ≥ 0.6739.** By (1.1) of BT, ψ - Δ = -limsup log₃ ν(M)/(MK). The bound holds for every M with constant 1, so it is stronger than the limsup statement. Conversely
  BT's proof gives exactly this (Lemma 0: ν(M) ≤ ‖B‖^M).
- **What Theorem A consumes.** In TRANSFER 2.4 the block enters through T ≥ F_K ≥ 0, T(0) = 1 and "ν(M) ≤ C_T 3^(KMΔ₁) τ₀^M", where Δ₁ ≥ Δ. With τ₀ = 3^(-Kψ) the last line is
  ν(M) ≤ C_T 3^(-K M(ψ-Δ₁)); `MainTheorem1` is that with C_T = 1 and ψ - Δ₁ = 0.6739. The conclusion holds for every θ with 2θ < 0.6739, in particular θ = 0.3369 (2θ = 0.6738 < 0.6739, strict) and θ = 0.3366.
  "For some K" is enough there. MainTheorem1 gives a block for each such K.
- **Real power.** `(3:ℝ)^(x:ℝ)` is `Real.rpow`, base 3 > 0, so it is exp(x ln 3). Casts ℕ → ℝ are exact. At M = 0 both sides are 1 (tested).
- **Not vacuous.** The hypotheses on K are satisfiable (tested: K = 200·10^294). `IsBlock` is satisfiable for every K (the point mass, `delta_isBlock`), and for the point mass ν = 1 (tested), so
  the bound on ν is the content. K = 0 is excluded by K ≥ 10^294; for K = 0 the only block is the point mass (tested).
- **Not trivially false.** ν(M) ≥ μ(0)^M (tested, `nu_ge`). BT's referee: every degree-8 block has ψ ≤ 0.6776, so 0.6739 is not excluded; 0.68 would be false. The method itself stops at 0.67395 (BT 1.5).
- **Zero-mass.** M = 1 in `nu_ge` gives μ(0) ≤ 3^(-0.6739 K).

## 4. What the Theorem A package must still derive from `IsBlock`
TRANSFER 2.2 divides by τ₀ = μ(0), so it needs μ(0) > 0. Short proof: average T over x ∈ (2π/17)·{0..16}^K. All modes 0 < |v_j| ≤ 8 vanish, so the average is μ(0).
All terms are ≥ 0 (`major`, f ≥ 0), and the term x = 0 is 1. So μ(0) ≥ 17^(-K), hence ψ ≤ log₃ 17. That is all TRANSFER 2.5 needs ("choose Q with ψ/Q < g/4").
`Defs.lean` section 1 can be imported unchanged; nothing else of this package is needed besides the final theorem.

## 5. Tests
`B3Block/TestStatements.lean` (built by `lake build`, no item used): the point mass is a block; K = 0; T(0) = 1; sine part zero; digitF at 0 and π and as |G|; ν(0) = 1; ν of the point mass; ν(M) ≥ μ(0)^M;
the relation (3,-7,-7,3) has W = 0 for N = 4 and N = 5, as one block of length 4, two of length 2, four of length 1; the automaton accepts it; exactly 15 transitions between the relevant
states; small type classes; the hypothesis on K is satisfiable.
