# Blueprint: the block theorem at degree 14 in Lean (package `B3High`)

Design 2026-12-07. R = r10a REPORT.txt, BT = BLOCK_THEOREM.md. 37 items: 24 installed by the designer, 13 open (4 E, 9 M, no H; about 1050 lines).
`Skeleton.lean` proves `AllItems → MainTheorem` (axioms propext, Classical.choice, Quot.sound); every item is used.

## 1. Target and numbers
`MainTheorem`: for every K ≥ 10^556 with 400 ∣ K there is a block μ on [-14,14]^K for f = |2/5 + (3/5)cos θ| with ν(M) ≤ 3^(-0.6801 K M) for all M and all N ≥ MK.

**Degree 14 was chosen.** R's certificate is made at h₁ = 0.7473. Lean uses the same ladder at h₁ = 0.7472, so every norm inequality gains (p-1)·10⁻⁴ in the logarithm.

| Quantity | Value | Margin |
|---|---|---|
| norm inequalities (P2), 700 + 14 of them | `normOK` | 6.4·10⁻⁵ in the logarithm (smallest, after all roundings of the checker) |
| final rate K08: h₁ - η - 10⁻⁶ against 0.6801 ln 3 | 0.747194 against 0.747166 | 2.8·10⁻⁵ |
| level inequalities (2.1), 33 levels × 10 rows | `levelOK` | 7·10⁻⁷ in the logarithm, but exact integers, no transcendental number except e^g (Taylor, degree 8) |
| thresholds never exceeded | `vacOK` | 2·10⁻⁶, exact integers |
| tile N10 | 10^-129.98 against 10^-129.80 | factor 1.5 (a factor 1.34 remains after e < 2.7182818286) |
| K06 at κ = 10^278 | 2.7·10⁴ against 10⁶ | factor 37 |
| gluing: 5H²α = 0.0049 against 0.00875 | α = 1/200000 | |

The level and threshold margins are below 10⁻⁵. They are comparisons of integers decided by the kernel, so a margin is not needed there.
Other parameters: η = 1/200000, η₀ = 10⁻¹³⁰, δ = η₀²/1021440, largest charge ≤ 0.9, h = 2, C_w ≤ 2·10⁶.
Degree 16 (rate up to 0.6824) was not needed. The checker takes any degree after replacing the constants 14 and 15.

## 2. Critical reading of R
**The proof survived.** No step is wrong. I rederived Lemmas P, L, C and the ladder, and the skeleton now derives the target from the items by machine, so what remains unverified is the 13 open items.

- **Lemma P.** N_m e^(-φ·m) ≤ N^eff needs charge ≤ φ·m/κ for the φ chosen for this type. The exponents match (1/p + λ = 1, (p-1)/p = λ). In Lean this is `B3Block.holder_weighted`, which was already stated for one type and a real φ. Types that use a digit with z_k = 0 contribute 0.
- **Lemma L.** The direction is right: β violates level j+1 and fits level j, so its charge is ≤ g_j, and the functional of the violated threshold is ≥ g_j. Lean walks the list from the top. Each ladder starts below the universal level, so no special case for the top level is needed.
- **Lemma C.** The charge depends on the type only, before x and before the polynomial. The list of levels is global (`levels` = all levels of all ladders). w is fixed per level, so the constant is max w/min w.
- **(4.2').** Lean uses only pen ≤ 0.9 κ for the type "all digits 0"; R's claim is the same.
- **BT Prop. 5, 7, gluing.** Only constants change. All of it was adapted from the finished Lean proofs, so nothing here rests on reading alone.
- **Automaton.** Forward reachability from (0,0) inside |c|,|r| ≤ 6 gives exactly the 19 states, so the 8 → 14 edit of the old C02 proof works (installed).
- **Numerical tests** (`scripts/sanity.py`, float or brute force, all passed): expUp/expLo; charge ≥ ln(spectral radius of A_β) for sampled β; the conclusion of the ladder for 1750 sampled β (not adversarial); Lemma C with exact row sums for random types, κ = 3..5; C09, C12; the sizes N10, K02, K03, K06-K08.
- **Small corrections to R.** The "1175 ladder functionals" of the verifier's last line counts repetitions in the negative controls; the real number is 350 (R says so too). R's C_w = 1.4·10⁶ is correct.

Not checked: R section 1 (what the sieve needs) and section 7 (numerical suprema). Neither is used here.

## 3. How the certificate is checked
`Cert.lean` (59 KB) holds integers only: the universal level, and for each of the seven polynomials z, bounds for ln|z_k|, the interval [p0,p1] and the ladder.
`certOK`, `levelOK`, `uniOK` (Defs section 2) are Bool functions on ℕ and ℤ, evaluated by `decide +kernel`. No ℚ, no `norm_num`, no `native_decide`.
exp is computed in fixed point (2⁻⁴⁰): exp(-y) ≤ 1/(1+t+t²/2+t³/6)^256 with t = y/256. Soundness is L01-L04, C10 and `SkelLad.lean`.
**Kernel time: about 5 s for all certificates together** (largest: D07, 2 s). The Bernstein certificates AP1-AP7 take 1 to 25 s each.
Only a_k = sω_k/2 is stored per functional; the partner s²/(4a_k) is recomputed and rounded up, so the AM-GM condition holds by construction.
Negative controls in `TestStatements.lean`: six falsified certificates are rejected by the kernel.

## 4. Structure
| File | Content | Origin |
|---|---|---|
| `SkelBase` | `I : B3Block.AllItems`, all 75 finished items | new |
| `SkelPoly` | `|P|² = Q(cos θ)` at degree 14 | new (generated part) |
| `SkelLad` | charge, Lemma L, `ladHyp` ((P1), (P2) for every p in [1,2]) | new |
| `SkelFar` | Lemma P (`one_block`), selection, Prop. 5 | adapted from `B3Block.SkelFar`, the weight vector may depend on the type |
| `SkelCarry` | BT Lemma 0, Lemma C (`rowSum_type`), far and near row sums | adapted |
| `SkelNear` | tile of length 400 | adapted |
| `Skeleton` | gluing, size of K, rate | adapted |

Reused from `B3Block` without copying: section 1 of Defs (target), all generic items (P*, T*, S*, A01, B01, N01, N03-N09, C01, C03, C06, C07, C13, K01, K04, K05) and the generic skeleton lemmas
(`holder_weighted`, `select`, the mixture lemmas, `farT_near_one`, `far_functional`, `typeMu_le`, `tile_log_gen`, averages).
Copied because `B3Block.runW` is tied to the seven states of degree 8: C02, C04, C05, C14-C17 (installed).

## 5. Items
Installed: AP1-AP7 (Bernstein), D01-D08 (kernel), D09, C02, C04, C05, C14-C17, K08. Open:

| Item | Tag | Lines | Content | Hypotheses |
|---|---|---|---|---|
| L01 | M | 80 | the fixed-point upper bound for exp |  |
| L02 | M | 60 | the fixed-point lower bound for exp |  |
| L03 | M | 110 | soundness of `normOK` | L01, L02 |
| L04 | M | 110 | the AM-GM bound for rho |  |
| C09 | M | 130 | the transitions of the automaton |  |
| C10 | M | 120 | soundness of `levelOK` | C09 |
| C12 | M | 70 | digits at most 2 |  |
| N02 | M | 130 | the tile on one coordinate |  |
| N10 | E | 30 | the tile entropy |  |
| K02 | M | 60 | a largest type class |  |
| K03 | E | 35 | numerical part of BT Lemma 4 |  |
| K06 | E | 60 | size of K, far part |  |
| K07 | E | 50 | size of K, polynomial factors |  |

Order of risk: **C10**, **L03**, **L04**, **C09**, then L01, N02, C12, K02, L02. The four E items are copies of `../main` with other numbers.
