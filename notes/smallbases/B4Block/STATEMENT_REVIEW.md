# Review of the target statements

## 1. `IsBlock4 p H K τ` against T09 Theorem 2.2
| T09 2.2 asks | `IsBlock4` |
|---|---|
| Ψ(y) = ∑_{u ∈ [-H,H]^K} τ_u e(u·y) | `supp` |
| real and even | `symm` (real coefficients with τ_{-u} = τ_u: even, and then the sine part vanishes). `psi_complex` in `TestStatements.lean` proves that the complex sum is the cosine sum of `major` |
| Ψ(y) ≥ ∏ \|G_g(y_k)\|^p on the torus | `major`, for all real y (both sides have period 1, so this is the torus) |
| no sign condition, A = ∑ \|τ_u\| | `nonneg` and `mass`: stronger, gives A = 1, lA = 0 |

`Gg` is the literal sum ∑ g(d) e(dy), d = 0..3, e(t) = exp(2πit), with y the torus variable of T09 (not the angle). The proof works with the angle 2πy and |cos|; `isBlock4_iff` connects the two.
`‖Gg y‖ ^ p` is a real power of a nonnegative number: at a zero of G_g it is 0 for p > 0. For p = 1 it is ‖Gg y‖ (`Real.rpow_one`). p = 0 does not occur.
The weights (1/5, 3/10, 3/10, 1/5) are fixed in the definition (instance A), b = 4 is fixed.

## 2. `MainB4`
For every K with 120 ∣ K, K ≥ 10^232: a block at p = 1 with 0 < τ_0 ≤ 4^(-0.688 K). That is ψ_T ≥ 0.688 (R10 claims 0.68999; we prove less on purpose).
Not vacuous: such K exist (tested). Not trivial: the point mass is a block (tested, `delta_isBlock4`) but has τ_0 = 1. Not false for a trivial reason: every block of degree 6 has rate ≤ 0.6906 (referee r11a, LP dual). K = 0 is excluded (there the only block is the point mass, tested).

## 3. `LemmaP`
For every block at p = 1 and Q ≥ 2 a block of length QK at p = 1 - 1/Q, same H, zero-mass exactly τ_0^(Q-1). This is R10 1.3. Q = 1 (p = 0) is left out; Q = 0 would be 1/0 = 0 in Lean and is excluded.

## 4. `MainB4p`
K with 120000 ∣ K, K ≥ 10^235 (= 1000 times an admissible length of `MainB4`), p = 0.999: 0 < τ_0 ≤ 4^(-0.687 K), and in T09's notation ψ_T ≥ 0.687 > 17/25 and > 0.68359, lA = 0.
(0.999·0.688 = 0.687312.) `psiT` divides by K > 0 and takes log of τ_0 > 0, so no junk value enters. `lA` is the log of exactly 1.

## 5. `MainT22` and `T22Hyp`
`T22Hyp p θ κ H K τ` lists every hypothesis of T09 Theorem 2.2 at b = 4:
(H_g): g ≥ 0, ∑ g = 1, g(0), g(1) > 0; 0 < p < 1; K ≥ 1; H ≤ 12 = b(b-1); support, evenness, majorant; 0 < θ < 1/2; κ > 0; A_1^* > 0; (ii*); (iii*), both strict. Added: τ_0 > 0.
`psiw m` is ψ_w(2m) = -log_4 ∑_s g^{*m}(s)², T09's finite form of the moment; `conv m` is the m-fold convolution, and the sum runs over 0 ≤ s ≤ 3m. `A1star` is the maximum over m = 2, 3, 4.
`MainT22` says that ONE block satisfies `T22Hyp` with p = 0.999, κ = 10^-5 for ALL θ in [0.34, 0.343]. θ = 17/50 is the Lean sieve, θ = 0.341795 is Greaves. A package that proves Theorem 2.2 in Lean consumes this and nothing else.
There `τ` may be signed; ours is not, and `MainT22` also returns `IsBlock4`, so such a package may assume τ ≥ 0.
Not covered here: the conclusion of Theorem 2.2 and the squares of primes (R10 6.2), which use the same block and Lemma R.

## 6. `NoCarryB4`
For all N, |u_k| ≤ 12 (k < N), |w| ≤ 12: ∑ u_k (4^k + 4^(2N-k)) + w 4^N = 0 implies u = 0, w = 0. The natural subtraction 2N - k is exact since k < N. w = 0 is R10's Lemma R (tested); the form with w is T09 Lemma 2.1 (1) with t_L = w.
Blocks on a part of the positions are the case u_k = 0 elsewhere. N = 0: the sum is empty and w = 0. Independent brute force (N ≤ 4): no relation in the box 12, relations in the box 13.
