# Blueprint: the base-2 level 0.314 (package `B2Level`)

Design 2026-12-07. PF = r1a PROOF.txt, R = r10a REPORT.txt, BT = BLOCK_THEOREM.md.

## 1. Critical reading of PF: the proof survived
No step is wrong. The skeleton derives `TL1B2` from the items by machine, so what rests on reading alone is only the 10 open items, all elementary.
- **Claim (3.2)** (the author's request). Correct. For τ ≥ τ₁ the key inequality (P), squared, gives s_i(τ) ≥ τκη - 2 ln V. For τ ≤ τ₁ the constant types have T = 1 and a_m ≥ -κ(h₁ + g_min), so s ≥ -ln F_u - τ n (h₁ + g_min).
  Then min over τ of max over M, plus one exchange, gives min(1, e^{a_M}) T_M ≥ F_u e^{c₁n - 2R ln V - C(κ)}. This is now `far_select` in `SkelFar.lean`, proved.
- **The split at F_u = 2^(-cN)** is right: J (the positions of the large sieve, j ≤ 0.628 N + 1) lies inside the used positions because these miss at most κ of the outer ones. Item K04.
- **[V4]** is the only place where 0.47 and θ₂ = log₂(4/3) enter: 0.47 ln(4/3)/3 = 0.04507 against τ₁(h₁ + g_min) = 0.0436 with τ₁ = 1/10.
- **3.3**: the coefficients of T_M are ≥ 0 and sum to 1, so dropping the phase e(βW) is legitimate; the number of q in [R0, 2R0] is ≤ 2R0.
- **2.1**: confirmed by brute force (n = 4, N = 4 and 6, all 21⁴ words). The relevant states have a closed form: |c|, |r| ≤ 9, 3 ∣ c + r, not ±(9,-9).
- **Numerical tests** (`scripts/sanity.py`): (P) with charges at κ = 1..4, Lemma C with exact row sums at κ = 2..4, F03, X02, K01 to K05. No violation. The tests of (P) and Lemma C at such small κ are weak: the factors V dominate.
- The verifier was rerun: 48 checks, PASS.

Differences of the Lean route from PF (none is a repair):
1. The cut is τ = R0^(-θ₂/3) Y^(2κ₀) instead of 2^(-cN): then `Palprimes.ls_bound` and `inner_term_le` apply unchanged.
2. h₁ = 0.43536 instead of 0.4354351, common end points of the p-intervals, p₀ = 1.0520 and τ₁ = 1/10 (p = 20/19).
3. (A) is checked as Q(s) ≥ s for s = cos(θ/2) in [0,1]: one polynomial of degree ≤ 20, 5 to 11 Bernstein cells; no square, no Sturm sequence.

## 2. Numbers and margins
| Quantity | Value | Margin |
|---|---|---|
| norm inequalities (P2), 1136 functionals × 2 ends + 16 | `normOK` | 2.5·10⁻⁵ in the logarithm (smallest) |
| K02: h₁ - η against 2θ ln 2 | 0.43534 against 0.435296 | 4.4·10⁻⁵ |
| farData, gain2: 0.045 against (h₁ + 0.01)/10 | 0.045 against 0.044536 | 4.6·10⁻⁴ |
| K05: 0.47 ln(4/3)/3 - 2·10⁻⁸ ln 2 against 0.045 | 0.045070 | 7.0·10⁻⁵ |
| K03: rates per N against -0.7·10⁻⁸ | -9.9·10⁻⁷, -4.2·10⁻⁸ | factor 6 |
| level inequalities, 143 + 1 levels × 60 rows | `levelOK` | 4·10⁻⁷, exact integers |
| thresholds never exceeded | `vacOK` | 2·10⁻⁶, exact integers |

The last two are integer comparisons decided by the kernel, so the 10⁻⁵ aim does not matter there. The paper certificate allows every θ < 0.31405, but with margins far below 10⁻⁵; 0.314 was kept (not explored further).
Parameters: η = 2·10⁻⁵, c₁ = 2·10⁻⁶, d = 0.045, g0 = 0.01, κ₀ = 10⁻⁸, C_w ≤ 3·10⁶, k = 10^10 (any k satisfying K01).
**Kernel time of the certificates: about 41 s in all** (largest: D07, 15 s). The Bernstein items AP1 to AP8 take 15 to 61 s each (elaboration by `ring`).

## 3. Structure
| File | Content | Origin |
|---|---|---|
| `Defs`, `Cert`, `Cert/P1..P8`, `Data`, `Statements` | definitions, integer certificate, statements | new, format of `B3High` |
| `SkelPoly` | |P|² = Q(cos(θ/2)) | adapted from `B3High.SkelPoly` |
| `SkelLad` | charge, Lemma L, constant types, `ladHyp` for p in [20/19, 2] | adapted from `B3High.SkelLad` |
| `SkelFar` | Lemma P (`one_block`), claim (3.2) (`far_select`) | adapted from `B3High.SkelFar`; case (ii) new |
| `SkelCarry` | relation → automaton, Lemma C (`rowSum_type`) | adapted from `B3High.SkelCarry` |
| `SkelTL` | one point, sum over points, `tl1 : AllItems → TL1B2` | new |
| `Skeleton` | `skeleton : AllItems → LevelB2`, `skeleton_elem : AllItems → LevelElem` | new |

Reused without copying: `B3Block` (type-class laws, key inequality, selection, Lemma 9, row of generic skeleton lemmas), `B3High` (`expUp`, `expLo`, items L01, L02, the value `I` of all B3Block items),
`Palprimes` (`level_theta`, `ls_bound`, `inner_term_le`, `card_divisors_le_rpow`). No `_dep_` copies: nothing is written into the dependencies.

## 4. Items (40: 30 installed, 10 open)
Installed: AP1 to AP8, D01 to D10 (generated), L03, L04, C01, C02, C04, C05, C10, C14 to C17, F01 (ported mechanically from the twins).

| Open item | Tag | Lines | Content | Hypotheses |
|---|---|---|---|---|
| C09 | M | 120 | rows of the one-digit operator from the table | D10 |
| F03 | M | 110 | sum over the Farey points: diagonal + divisors | F01, F02 |
| K03 | M | 90 | final asymptotics | |
| X02 | M | 70 | F ≤ F_u, F_u² ≤ Π_J | X01 |
| F02 | M | 60 | |W(u)| ≤ H x | |
| K05 | E | 45 | below the cut: e^(-0.045 N) | |
| X01 | E | 35 | √ψ(t) = |cos πt| | |
| K02 | E | 35 | R0 e^(-0.43534 n) bounded | |
| K04 | E | 30 | j + k ≤ N | |
| K01 | E | 20 | the block length k | |

About 615 lines. Order of risk: C09, K03, F03, then the rest.

## 5. Integration into the public repository
Module names and namespace `B2Level` collide with nothing. No absolute path in any Lean file. Import chain: `Palprimes.TL1.LevelTheta` and `B3High.SkelBase` → 5 skeleton files → `Final`. With `allowNonModules = true` for the whole package (as there) lake builds it.
The library needs `roots = ["B2Level.Final"]`, `globs = ["B2Level.+"]`. The `#print axioms` lines are in `TestStatements.lean` only.
