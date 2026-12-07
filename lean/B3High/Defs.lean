import B3Block.Statements

/-!
# Definitions (frozen)

Section 1: the carry automaton at `H = 14` (`B3Block.relStates` is the one of `H = 8`, so `runW` and `rowSum` are redefined).
Section 2: the certificate format and the checker, integers only, evaluated by the Lean kernel.
Section 3: what the certificate means in real numbers.
Sources: R = `b3_block_2026-12-06/r10a_block_above_068/REPORT.txt`, BT = `.../r8a_block_theorem_writeup/BLOCK_THEOREM.md`.
The target (`IsBlock`, `carryNu`, `digitF`) uses the definitions of `B3Block` unchanged.
-/

set_option linter.style.longLine false

open Finset

namespace B3High

/-! ## 1. The automaton at `H = 14` -/

/-- The 19 relevant states (R 4.1). -/
def relStates : Finset (ℤ × ℤ) :=
  {(0, 0), (1, -5), (-1, 5), (1, 3), (-1, -3), (2, -2), (-2, 2), (2, 6), (-2, -6), (3, 1), (-3, -1), (4, -4), (-4, 4),
   (4, 4), (-4, -4), (5, -1), (-5, 1), (6, 2), (-6, -2)}

/-- `runW g s l = g (end of the run)` if the word `l` can be read from `s` inside `relStates`, and `0` otherwise
(the states after each letter must be relevant, `s` itself is not tested). -/
noncomputable def runW (g : ℤ × ℤ → ℝ) : ℤ × ℤ → List ℤ → ℝ
  | s, [] => g s
  | s, d :: l =>
    if 3 ∣ s.1 + d ∧ ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates then runW g ((s.1 + d) / 3, 3 * s.2 + d) l else 0

/-- Row sum of the carry operator `B_μ` at the state `s`. -/
noncomputable def rowSum (H : ℕ) {n : ℕ} (μ : (Fin n → ℤ) → ℝ) (s : ℤ × ℤ) : ℝ :=
  ∑ v ∈ B3Block.box H n, μ v * runW (fun _ => 1) s (List.ofFn v)

/-! ## 2. The certificate and its checker (integers only)

Units: `g`, `tau`: 10⁻⁷. `z`: 10⁻⁶. `lz`, `a`, the charges `phi`: 10⁻¹⁰. `s`: 10⁻³. `p0`, `p1`, `P`: 10⁻⁴. -/

/-- A level `(g, τ, w)` (R 2.1). `tau = [τ_1, ..., τ_14]`; `w` is listed along `repStates` and extended by `w_{-s} = w_s`. -/
structure Level where
  g : ℕ
  tau : List ℕ
  w : List ℕ

/-- An AM-GM functional for `ϱ(d)` (R 2.4): `s ≥ 0` and `a_k = s ω_k / 2`. The other half `s/(2 ω_k)` is recomputed. -/
structure Fn where
  s : ℕ
  a : List ℕ

/-- One step of a ladder: a level, and for `d = 1..14` the functional used if `ϱ(d)` exceeds `τ_d` of this level. -/
structure Rung where
  lev : Level
  fns : List Fn

/-- A polynomial with its ladder (top first): `z = [z_0, ..., z_14]`, `|z_k| ≤ exp(-lz_k)`, the interval `[p0, p1]`. -/
structure PCert where
  z : List ℤ
  lz : List ℕ
  p0 : ℕ
  p1 : ℕ
  rungs : List Rung

/-- `k` is in the support `D` of the polynomial. -/
def inD (z : List ℤ) (k : ℕ) : Bool := z.getD k 0 != 0

/-- `τ_d`, in 10⁻⁷. -/
def tauN (L : Level) (d : ℕ) : ℕ := if d = 0 then 10 ^ 7 else L.tau.getD (d - 1) 0

/-- `l_k`, the coefficient of `β_k` in the AM-GM bound `s ϱ_β(d) ≤ ∑ β_k l_k`, in 10⁻¹⁰:
the pair `(k, k+d)` contributes `a_k` to `l_k` and `s²/(4 a_k)` (rounded up) to `l_{k+d}`. -/
def ellN (z : List ℤ) (f : Fn) (d k : ℕ) : ℕ :=
  (if inD z k && inD z (k + d) then f.a.getD k 0 else 0) +
  (if decide (d ≤ k) && inD z k && inD z (k - d) then f.s ^ 2 * 10 ^ 14 / (4 * f.a.getD (k - d) 0) + 1 else 0)

/-- `s > 0`, and `a_k > 0` for every pair `(k, k+d)` in the support. -/
def posOK (z : List ℤ) (f : Fn) (d : ℕ) : Bool :=
  decide (0 < f.s) && (List.range 15).all fun k => !(inD z k && inD z (k + d)) || decide (0 < f.a.getD k 0)

/-- `l_k ≤ s τ_d` on the support: `ϱ_β(d)` never exceeds `τ_d`. -/
def vacOK (z : List ℤ) (f : Fn) (d t : ℕ) : Bool :=
  (List.range 15).all fun k => !inD z k || decide (ellN z f d k ≤ f.s * t)

/-- `t ↦ ⌊t²⌋` in units of 2⁻⁴⁰. -/
def sq40 (t : ℕ) : ℕ := t * t / 2 ^ 40

/-- Eight squarings: the power 256. -/
def pow256 (t : ℕ) : ℕ := sq40 (sq40 (sq40 (sq40 (sq40 (sq40 (sq40 (sq40 t)))))))

/-- Upper bound for `2⁴⁰ exp(-Y/10¹⁴)`: the inverse of `(1 + t + t²/2 + t³/6)^256`, `t = Y/(256·10¹⁴)`. -/
def expUp (Y : ℕ) : ℕ :=
  let u := Y * 2 ^ 40 / (10 ^ 14 * 256)
  2 ^ 80 / pow256 (2 ^ 40 + u + u * u / 2 ^ 41 + u * u * u / (6 * 2 ^ 80)) + 1

/-- Lower bound for `2⁴⁰ exp(-Y/10¹⁰)`: `((2 - t)/(2 + t))^1024`, `t = u/2⁴⁰ ≥ Y/(1024·10¹⁰)`. -/
def expLo (Y : ℕ) : ℕ :=
  let u := Y * 2 ^ 40 / (10 ^ 10 * 1024) + 1
  sq40 (sq40 (pow256 (2 ^ 40 * (2 ^ 41 - u) / (2 ^ 41 + u))))

/-- `|z_k| ≤ exp(-lz_k)` on the support. -/
def lzOK (z : List ℤ) (lz : List ℕ) : Bool :=
  (List.range 15).all fun k => !inD z k || decide ((z.getD k 0).natAbs * 2 ^ 40 ≤ expLo (lz.getD k 0) * 10 ^ 6)

/-- `h₁ = 0.7472`, in 10⁻¹⁰. -/
def h1N : ℤ := 7472000000

/-- The exponent `p ln|z_k| + (p-1)(φ_k + h₁)` with `ln|z_k|` replaced by `-lz_k`, in 10⁻¹⁴. -/
def expoZ (lz : List ℕ) (P : ℕ) (phi : ℕ → ℤ) (k : ℕ) : ℤ :=
  ((P : ℤ) - 10000) * (phi k + h1N) - (P : ℤ) * (lz.getD k 0 : ℤ)

/-- The norm condition (P2) of R 2.3 at `p = P/10⁴`: all exponents are `≤ 0`, and `∑ exp(exponent) ≤ 1`. -/
def normOK (z : List ℤ) (lz : List ℕ) (P : ℕ) (phi : ℕ → ℤ) : Bool :=
  ((List.range 15).all fun k => !inD z k || decide (expoZ lz P phi k ≤ 0)) &&
  decide (((List.range 15).map fun k => if inD z k then expUp (-expoZ lz P phi k).toNat else 0).sum ≤ 2 ^ 40)

/-- The vector `φ^(j,d)` of R 2.4: `g + (l_k - s τ_d)`, `g` the charge of the level above. -/
def phiZ (z : List ℤ) (f : Fn) (g d t k : ℕ) : ℤ := (g : ℤ) * 1000 + (ellN z f d k : ℤ) - (f.s : ℤ) * (t : ℤ)

/-- One functional: `ϱ(d)` never exceeds `τ_d`, or (P2) holds for `φ^(j,d)` at both ends. -/
def fnOK (C : PCert) (g : ℕ) (L : Level) (d : ℕ) (f : Fn) : Bool :=
  posOK C.z f d && (vacOK C.z f d (tauN L d) ||
    (normOK C.z C.lz C.p0 (phiZ C.z f g d (tauN L d)) && normOK C.z C.lz C.p1 (phiZ C.z f g d (tauN L d))))

/-- The ladder (R 2.4); `g` is the charge of the level above. -/
def ladOK (C : PCert) : ℕ → List Rung → Bool
  | g, [] => normOK C.z C.lz C.p0 (fun _ => (g : ℤ) * 1000) && normOK C.z C.lz C.p1 (fun _ => (g : ℤ) * 1000)
  | g, r :: rs =>
    ((List.range 14).all fun i => fnOK C g r.lev (i + 1) (r.fns.getD i ⟨0, []⟩)) && ladOK C r.lev.g rs

/-- The whole certificate of one polynomial; `gU` is the charge of the universal level. -/
def certOK (gU : ℕ) (C : PCert) : Bool :=
  decide (10000 < C.p0) && decide (C.p0 ≤ C.p1) && lzOK C.z C.lz && ladOK C gU C.rungs

/-- Representatives of the relevant states up to sign. -/
def repStates : List (ℤ × ℤ) :=
  [(0, 0), (1, -5), (1, 3), (2, -2), (2, 6), (3, 1), (4, -4), (4, 4), (5, -1), (6, 2)]

/-- The transitions, up to sign: entry `i` lists the pairs `(|d|, j)` with `repStates[i] --d--> ± repStates[j]`. -/
def rowsN : List (List (ℕ × ℕ)) :=
  [[(0, 0), (3, 2), (3, 2), (6, 4), (6, 4)],
   [(11, 6), (14, 8)],
   [(4, 1), (7, 3), (10, 5), (13, 7)],
   [(1, 1), (4, 3), (7, 5), (10, 7)],
   [(14, 6)],
   [(0, 2), (3, 0), (3, 4), (6, 2), (9, 4)],
   [(8, 6), (11, 8), (14, 9)],
   [(7, 1), (10, 3), (13, 5)],
   [(1, 3), (2, 1), (4, 5), (7, 7)],
   [(0, 4), (3, 2), (6, 0), (9, 2), (12, 4)]]

/-- Numerator of `∑_{k ≤ 8} g^k/k!` over the denominator `10⁵⁶·8!` (`g` in 10⁻⁷). -/
def expNum (g : ℕ) : ℕ :=
  ((List.range 9).map fun k => g ^ k * 10 ^ (7 * (8 - k)) * (40320 / Nat.factorial k)).sum

/-- A level is correct (R (2.1)): `1 ≤ w ≤ 2·10⁶` up to a common factor `10⁷`, and `A(τ) w ≤ e^g w`. -/
def levelOK (L : Level) : Bool :=
  ((List.range 10).all fun i => decide (10 ^ 7 ≤ L.w.getD i 0) && decide (L.w.getD i 0 ≤ 2 * 10 ^ 13)) &&
  (List.range 10).all fun i => decide
    (((rowsN.getD i []).map fun e => tauN L e.1 * L.w.getD e.2 0).sum * (10 ^ 56 * 40320) ≤
      expNum L.g * (L.w.getD i 0 * 10 ^ 7))

/-- The universal level fits every probability vector. -/
def uniOK (L : Level) (fns : List Fn) : Bool :=
  (List.range 14).all fun i =>
    posOK (List.replicate 15 1) (fns.getD i ⟨0, []⟩) (i + 1) &&
    vacOK (List.replicate 15 1) (fns.getD i ⟨0, []⟩) (i + 1) (tauN L (i + 1))

/-! ## 3. Real meaning -/

/-- `θ₁ = e^{-h₁}`, `h₁ = 0.7472`. -/
@[irreducible] noncomputable def th1 : ℝ := Real.exp (-(7472 / 10000))

/-- The charge of a level. -/
noncomputable def gR (L : Level) : ℝ := (L.g : ℝ) / 10 ^ 7

/-- `τ_d` of a level. -/
noncomputable def tauR (L : Level) (d : ℕ) : ℝ := (tauN L d : ℝ) / 10 ^ 7

/-- The weight vector of a level. -/
noncomputable def wR (L : Level) (s : ℤ × ℤ) : ℝ :=
  (L.w.getD (if s ∈ repStates then repStates.idxOf s else repStates.idxOf (-s)) 0 : ℝ) / 10 ^ 7

/-- `ϱ_β ≤ τ`. -/
def Fits (β : Fin 15 → ℝ) (L : Level) : Prop := ∀ d : ℕ, 1 ≤ d → d ≤ 14 → B3Block.rho (H := 14) β (d : ℤ) ≤ tauR L d

open Classical in
/-- The charge `φ(β)` (R 2.1) over a list of levels, `gmax` if none fits. -/
noncomputable def chargeL (gmax : ℝ) (β : Fin 15 → ℝ) : List Level → ℝ
  | [] => gmax
  | L :: Ls => if Fits β L then min (gR L) (chargeL gmax β Ls) else chargeL gmax β Ls

/-- The coefficients of a polynomial as real numbers. -/
noncomputable def zR (z : List ℤ) (k : Fin 15) : ℝ := ((z.getD (k : ℕ) 0 : ℤ) : ℝ) / 10 ^ 6

/-- A probability vector. -/
def Prob (β : Fin 15 → ℝ) : Prop := (∀ k, 0 ≤ β k) ∧ ∑ k, β k = 1

/-- The support of `β` lies in the support of `z`. -/
def SuppIn (z : List ℤ) (β : Fin 15 → ℝ) : Prop := ∀ k : Fin 15, inD z (k : ℕ) = false → β k = 0

/-! ## 4. The tile (length 400) -/

/-- The tile type: digits 0, 1, 2 in the numbers 54, 292, 54. -/
def tileM : Fin (2 + 1) → ℕ := ![54, 292, 54]

/-- `η₀ = 10⁻¹³⁰`. -/
@[irreducible] noncomputable def eta0 : ℝ := 1 / 10 ^ 130

/-- `δ = η₀²/1021440`. -/
@[irreducible] noncomputable def dlt : ℝ := eta0 ^ 2 / 1021440

/-- The tile law `(1 - η₀) T₁ + η₀`. -/
noncomputable def tileT (x : Fin 400 → ℝ) : ℝ := (1 - eta0) * B3Block.signAvg (B3Block.typeT 400 tileM) x + eta0

/-- Its coefficients. -/
noncomputable def tileMu (v : Fin 400 → ℤ) : ℝ :=
  (1 - eta0) * B3Block.signAvgMu (B3Block.typeMu 400 tileM) v + eta0 * (if v = 0 then 1 else 0)

/-- `ρ` as a function of the angle. -/
noncomputable def rhoT (θ : ℝ) : ℝ := (1 - eta0) * (1 - 27 / 100 * (1 - Real.cos θ)) ^ 2 + eta0

end B3High
