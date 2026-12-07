# Blueprint: the base-4 block theorem in Lean (package `B4Block`)

R10 = `b3_block_2026-12-06/r10b_base4_typeclass/REPORT.txt`, BT = `.../r8a_block_theorem_writeup/BLOCK_THEOREM.md`, T09 = `archive/main/neon_tasks/t09_b4_signed_majorants/proof.md`.

## 1. Targets (`Statements.lean`)
`MainAll = MainB4 ∧ LemmaP ∧ MainB4p ∧ MainT22 ∧ NoCarryB4`: block at p = 1 (K ≥ 10^232, 120 ∣ K, rate 0.688); Lemma P; block at p = 0.999
(K ≥ 10^235, 120000 ∣ K, rate 0.687); all hypotheses of T09 Theorem 2.2 for every θ in [0.34, 0.343]; Lemma R.

## 2. Instance and margins
Instance A of R10 (g = (1/5, 3/10, 3/10, 1/5), degree 6), with the rate lowered a little so that nothing is tight: θ₁ = 77/200 (rate 0.68853; R10 has 0.69),
η = 1/2000 (R10: 10^-5), final rate 0.688. **The fourth polynomial of R10 is not needed**: at θ₁ = 0.385 the third one covers [8/5, 2]. Common points 6/5, 8/5. The first is the tile, so its (A) follows from F04.
h = 1, tile 120 with counts (3,18,78,18,3), η₀ = 10^-50, δ = η₀²/(5·10^6) = 1/(5·10^106), α = 10^-5, far constant ≥ 10^-111, κ = ⌊√K⌋ ≥ 10^116.

| Where | margin (logarithm unless stated) |
|---|---|
| B1 at 1 / 6/5 | equality (both sides 1) / 8.3e-4 |
| B2 at 6/5 / 8/5 | 7.3e-3 / 3.5e-4 |
| B3 at 8/5 / 2 | 1.8e-3 / 3.3e-4 |
| A2, A3 (ratio Q/f) | 1.1e-4, 9.3e-5 |
| F04 | tangent at s = 0, slope room 0.05 |
| F02 | tangent at s = 0, slope room 1.1 |
| N10 | 1.25e-50 against 1.80e-50 (0.36) |
| K06 | left/right at 10^116: 0.048 (crude proof of the brief: 0.38) |
| K08 | 2.4e-4 |
| gluing, S ≤ 1/2 | 0.0018 against 0.00312 |
| W01 | 0.0064 in ψ_w(4) (1.2064 against 1.2) |
| T09 (ii*), θ = 0.343 | 0.687 + 4.4e-5 against 0.686 + 2e-5; (iii*) 2e-5 against 4.4e-5 |

## 3. Reused from `B3Block` (as theorems, through `I3 : B3Block.AllItems`)
All P, T, S items, A01, A02, B01, N01, N03, N04, N06-N08, K01; from the skeleton files `far_pair`, `farT_nonneg`, `farT_near_one`, `far_functional`, `far_lower`, `one_le_farTot`, `types_nonempty`,
`clsN_pos`, `pair_mix2`, `signAvg_pair`, `permAvg_pair`, `cos_diff`, `Fprod_restr`, ... Nothing of the C items is used. `tile_log_gen` is restated for digits 0..4 (N04 is applied with 4(1 - cos x_j), so C = 256/η²).
The large-class lemma (K02 in base 3) is now a skeleton lemma `big_class`, from T03 at z = 1, x = 0.

## 4. Items (19: 6 generated and proved, 13 for workers; 8 E, 5 M, no H; about 600 lines)
| Item | Tag | Lines | Content | State |
|---|---|---|---|---|
| A2, A3 | generated | 243, 375 | Q² ≥ f² on [-1,1], Bernstein, degree 12, 10 and 16 cells | installed |
| B1, B2, B3 | generated | 99, 120, 101 | norm conditions | installed |
| F04 | generated | 73 | marginal inequality of the tile | installed |
| F01 | M | 50 | formula for \|G_g\|² | |
| F02 | E | 35 | f² ≤ e^{-s} | |
| F03 | E | 35 | ∏ f ≥ 1 - 3S/2 | |
| N02 | M | 110 | tile on one coordinate (twin of B3Block N02, mostly copied) | |
| N05 | E | 40 | 1 - cos kx ≤ 16(1 - cos x) | |
| N10 | E | 30 | tile entropy (twin) | |
| K03 | E | 35 | large class, numerical (twin) | |
| K06 | M | 60 | size of K, far part (twin) | |
| K07 | E | 35 | size of K, polynomial factors (twin) | |
| K08 | E | 25 | final rate (twin) | |
| Q01 | M | 50 | AM-GM of Lemma P | |
| R01 | M | 70 | Lemma R | |
| W01 | E | 30 | ψ_w(4) ≥ 6/5 | |

Start first: R01, N02, F01, Q01. All 13 are independent; no item has another one as hypothesis. Generators: `scripts/gen.py X`, `scripts/gen_data.py`, `scripts/mkbriefs.py`.

## 5. Reading of the paper proof
No error found in R10. I checked the statements and the constants, and the skeleton derives the targets from the items in Lean; the 13 open items are elementary. Remarks:
1. R10's margin 4.9e-6 (instance A, t = 1.589) disappears at rate 0.6885.
2. R10's 360 S (from 36π²) is 180 S here: B3Block's constant is 5H² with H = 6.
3. Lemma R also holds with the central digit (coefficient of 4^N), which T09 Lemma 2.1 (2) needs when J contains N. It is stated that way. 12 is sharp: (-4,13,13,-4) at N = 4 (tested in Lean).
4. T09 takes log τ_0, so τ_0 > 0 is needed. R10 does not say it. Here it is part of the statements (τ_0 ≥ (1-α)·(zero-mass of the near part) > 0).
5. Not read by me: the proof of T09 Theorem 2.2 beyond its own file (Lemmas SS, W_w, K of r238).
