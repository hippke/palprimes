import B3High.Defs
import Palprimes.TL1.LevelTheta

/-!
# Definitions (frozen)

Section 1: what the target statements mention. Section 2: the digit function and the Farey points. Section 3: the carry
automaton of base 2 at `H = 10`. Section 4: the certificate format and its checker, integers only, evaluated by the Lean kernel.
Section 5: what the certificate means in real numbers.
Source: PF = `b2_o3_2026-12-07/r1a_b2_level/PROOF.txt`; R = `b3_block_2026-12-06/r10a_block_above_068/REPORT.txt` (the ladder).
The type-class machinery (`types`, `cls`, `typeT`, `typeMu`, `IsPair`, `NormCond`, `rho`, ...) is that of `B3Block`, unchanged;
`expUp`, `expLo` (fixed-point bounds for `exp`) are those of `B3High`, unchanged.
-/

set_option linter.style.longLine false

open Finset

namespace B2Level

/-! ## 1. The targets -/

/-- The binary palindromes with exactly `2N+1` digits that are coprime to 6. -/
def palSet (N : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6

/-- `x = 2^(2N+1)`. -/
noncomputable def xN (N : ℕ) : ℝ := (2 : ℝ) ^ (2 * N + 1)

/-- Level of distribution `θ` with weights `3^ω` and saving `(log x)³`: all moduli `q ≤ x^θ` coprime to 6, squarefree or not. -/
def LevelAt (θ : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ q ∈ (Finset.Icc 1 ⌊xN N ^ θ⌋₊).filter (fun q => Nat.Coprime q 6),
        (3 : ℝ) ^ q.primeFactors.card * |(((palSet N).filter fun n => q ∣ n).card : ℝ) - ((palSet N).card : ℝ) / q| ≤
      ((palSet N).card : ℝ) / Real.log (xN N) ^ 3

/-! ## 2. The digit function and the points -/

/-- `f(t) = |cos(t/2)| = |1 + e^{it}|/2`. -/
noncomputable def f2 (t : ℝ) : ℝ := |Real.cos (t / 2)|

/-- `c_k = 2^k + 2^(2N-k)`, the coefficient of digit `k < N` of a binary palindrome with `2N+1` digits. -/
def palC (N k : ℕ) : ℤ := 2 ^ k + 2 ^ (2 * N - k)

/-- `W(u)` for the `n` innermost positions below the middle: coordinate `j` sits at position `N - n + j`. Used for `n ≤ N`. -/
def Wn (N n : ℕ) (u : Fin n → ℤ) : ℤ := ∑ j, u j * palC N (N - n + j)

/-- The angles `2π c_k α` at these positions. -/
noncomputable def ang (N n : ℕ) (α : ℝ) (j : Fin n) : ℝ := 2 * Real.pi * ((palC N (N - n + j) : ℤ) : ℝ) * α

/-- The carry quantity `ν = ∑_{W(u) = 0} μ(u)`. -/
noncomputable def nuW (H N n : ℕ) (μ : (Fin n → ℤ) → ℝ) : ℝ := ∑ u ∈ (B3Block.box H n).filter (fun u => Wn N n u = 0), μ u

/-- `κ₀ = 10⁻⁸`, the exponent of the saving. -/
noncomputable def kap0 : ℝ := 1 / 10 ^ 8

/-! ## 3. The automaton (PF 2.1) at `H = 10` -/

/-- Reading a digit `d` in state `(c, r)`: allowed iff `2 ∣ c + d`, then `((c+d)/2, 2r+d)`. -/
def step (s : ℤ × ℤ) (d : ℤ) : Option (ℤ × ℤ) :=
  if 2 ∣ s.1 + d then some ((s.1 + d) / 2, 2 * s.2 + d) else none

/-- Reading a word. -/
def run : ℤ × ℤ → List ℤ → Option (ℤ × ℤ)
  | s, [] => some s
  | s, d :: l => (step s d).bind fun s' => run s' l

/-- Accepting states: `c + 2r = 0`. -/
def Accepting (s : ℤ × ℤ) : Prop := s.1 + 2 * s.2 = 0

/-- The relevant states, as a test: `|c|, |r| ≤ 9`, `3 ∣ c + r`, and not `±(9,-9)`. -/
def relB (s : ℤ × ℤ) : Bool :=
  decide (-9 ≤ s.1) && decide (s.1 ≤ 9) && decide (-9 ≤ s.2) && decide (s.2 ≤ 9) && decide ((s.1 + s.2) % 3 = 0) &&
    !(decide (s.1 = 9) && decide (s.2 = -9)) && !(decide (s.1 = -9) && decide (s.2 = 9))

/-- The 119 relevant states. -/
def relStates : Finset (ℤ × ℤ) := (Finset.Icc (-9 : ℤ) 9 ×ˢ Finset.Icc (-9 : ℤ) 9).filter fun s => relB s = true

/-- `runW g s l = g (end of the run)` if the word `l` can be read from `s` inside `relStates`, and `0` otherwise
(the states after each letter must be relevant, `s` itself is not tested). -/
noncomputable def runW (g : ℤ × ℤ → ℝ) : ℤ × ℤ → List ℤ → ℝ
  | s, [] => g s
  | s, d :: l =>
    if 2 ∣ s.1 + d ∧ ((s.1 + d) / 2, 2 * s.2 + d) ∈ relStates then runW g ((s.1 + d) / 2, 2 * s.2 + d) l else 0

/-- Row sum of the carry operator `B_μ` at the state `s`. -/
noncomputable def rowSum (H : ℕ) {n : ℕ} (μ : (Fin n → ℤ) → ℝ) (s : ℤ × ℤ) : ℝ :=
  ∑ v ∈ B3Block.box H n, μ v * runW (fun _ => 1) s (List.ofFn v)

/-! ## 4. The certificate and its checker (integers only)

Units: `g`, `tau`: 10⁻⁷. `w`: 10⁻⁸. `z`: 10⁻⁶. `lz`, `a`, the charges `phi`: 10⁻¹⁰. `s`: 10⁻³. `p0`, `p1`, `P`: 10⁻⁴. -/

/-- A level `(g, τ, w)` (R 2.1). `tau = [τ_1, ..., τ_10]`; `w` is listed along `repStates` and extended by `w_{-s} = w_s`. -/
structure Level where
  g : ℕ
  tau : List ℕ
  w : List ℕ

/-- An AM-GM functional for `ϱ(d)` (R 2.4): `s ≥ 0` and `a_k = s ω_k / 2`. The other half `s/(2 ω_k)` is recomputed. -/
structure Fn where
  s : ℕ
  a : List ℕ

/-- One step of a ladder: a level, and for `d = 1..10` the functional used if `ϱ(d)` exceeds `τ_d` of this level. -/
structure Rung where
  lev : Level
  fns : List Fn

/-- A polynomial with its ladder (top first): `z = [z_0, ..., z_10]`, `|z_k| ≤ exp(-lz_k)`, the interval `[p0, p1]`. -/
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
  decide (0 < f.s) && (List.range 11).all fun k => !(inD z k && inD z (k + d)) || decide (0 < f.a.getD k 0)

/-- `l_k ≤ s τ_d` on the support: `ϱ_β(d)` never exceeds `τ_d`. -/
def vacOK (z : List ℤ) (f : Fn) (d t : ℕ) : Bool :=
  (List.range 11).all fun k => !inD z k || decide (ellN z f d k ≤ f.s * t)

/-- `|z_k| ≤ exp(-lz_k)` on the support. -/
def lzOK (z : List ℤ) (lz : List ℕ) : Bool :=
  (List.range 11).all fun k => !inD z k || decide ((z.getD k 0).natAbs * 2 ^ 40 ≤ B3High.expLo (lz.getD k 0) * 10 ^ 6)

/-- `h₁ = 0.43536`, in 10⁻¹⁰. -/
def h1N : ℤ := 4353600000

/-- The exponent `p ln|z_k| + (p-1)(φ_k + h₁)` with `ln|z_k|` replaced by `-lz_k`, in 10⁻¹⁴. -/
def expoZ (lz : List ℕ) (P : ℕ) (phi : ℕ → ℤ) (k : ℕ) : ℤ :=
  ((P : ℤ) - 10000) * (phi k + h1N) - (P : ℤ) * (lz.getD k 0 : ℤ)

/-- The norm condition (P2) of R 2.3 at `p = P/10⁴`: all exponents are `≤ 0`, and `∑ exp(exponent) ≤ 1`. -/
def normOK (z : List ℤ) (lz : List ℕ) (P : ℕ) (phi : ℕ → ℤ) : Bool :=
  ((List.range 11).all fun k => !inD z k || decide (expoZ lz P phi k ≤ 0)) &&
  decide (((List.range 11).map fun k => if inD z k then B3High.expUp (-expoZ lz P phi k).toNat else 0).sum ≤ 2 ^ 40)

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
    ((List.range 10).all fun i => fnOK C g r.lev (i + 1) (r.fns.getD i ⟨0, []⟩)) && ladOK C r.lev.g rs

/-- The whole certificate of one polynomial; `gU` is the charge of the universal level. -/
def certOK (gU : ℕ) (C : PCert) : Bool :=
  decide (10000 < C.p0) && decide (C.p0 ≤ C.p1) && lzOK C.z C.lz && ladOK C gU C.rungs

/-- Representatives of the relevant states up to sign (60 of them). -/
def repStates : List (ℤ × ℤ) :=
  [(0, 0), (0, 3), (0, 6), (0, 9), (1, -7), (1, -4), (1, -1), (1, 2), (1, 5), (1, 8), (2, -8), (2, -5),
   (2, -2), (2, 1), (2, 4), (2, 7), (3, -9), (3, -6), (3, -3), (3, 0), (3, 3), (3, 6), (3, 9), (4, -7),
   (4, -4), (4, -1), (4, 2), (4, 5), (4, 8), (5, -8), (5, -5), (5, -2), (5, 1), (5, 4), (5, 7), (6, -9),
   (6, -6), (6, -3), (6, 0), (6, 3), (6, 6), (6, 9), (7, -7), (7, -4), (7, -1), (7, 2), (7, 5), (7, 8),
   (8, -8), (8, -5), (8, -2), (8, 1), (8, 4), (8, 7), (9, -6), (9, -3), (9, 0), (9, 3), (9, 6), (9, 9)]

/-- The index of a relevant state or of its negative in `repStates`. -/
def idxS (s : ℤ × ℤ) : ℕ := if s ∈ repStates then repStates.idxOf s else repStates.idxOf (-s)

/-- The transitions, up to sign: entry `i` lists, for `d = -10, ..., 10`, the pairs `(|d|, j)` with
`repStates[i] --d--> ± repStates[j]` (319 in all). -/
def rowsN : List (List (ℕ × ℕ)) :=
  [[(8, 28), (6, 21), (4, 14), (2, 7), (0, 0), (2, 7), (4, 14), (6, 21), (8, 28)],
   [(10, 33), (8, 26), (6, 19), (4, 12), (2, 5), (0, 2), (2, 9)],
   [(10, 31), (8, 24), (6, 17), (4, 10)],
   [(10, 29)],
   [(5, 16), (7, 23), (9, 30)],
   [(1, 3), (1, 4), (3, 11), (5, 18), (7, 25), (9, 32)],
   [(7, 22), (5, 15), (3, 8), (1, 1), (1, 6), (3, 13), (5, 20), (7, 27), (9, 34)],
   [(9, 27), (7, 20), (5, 13), (3, 6), (1, 1), (1, 8), (3, 15), (5, 22)],
   [(9, 25), (7, 18), (5, 11), (3, 4), (1, 3)],
   [(9, 23), (7, 16)],
   [(8, 29), (10, 36)],
   [(2, 10), (4, 17), (6, 24), (8, 31), (10, 38)],
   [(4, 9), (2, 2), (0, 5), (2, 12), (4, 19), (6, 26), (8, 33), (10, 40)],
   [(10, 28), (8, 21), (6, 14), (4, 7), (2, 0), (0, 7), (2, 14), (4, 21), (6, 28)],
   [(10, 26), (8, 19), (6, 12), (4, 5), (2, 2), (0, 9)],
   [(10, 24), (8, 17), (6, 10)],
   [(9, 35)],
   [(3, 16), (5, 23), (7, 30), (9, 37)],
   [(3, 3), (1, 4), (1, 11), (3, 18), (5, 25), (7, 32), (9, 39)],
   [(9, 22), (7, 15), (5, 8), (3, 1), (1, 6), (1, 13), (3, 20), (5, 27), (7, 34), (9, 41)],
   [(9, 20), (7, 13), (5, 6), (3, 1), (1, 8), (1, 15), (3, 22)],
   [(9, 18), (7, 11), (5, 4), (3, 3)],
   [(9, 16)],
   [(6, 29), (8, 36), (10, 43)],
   [(0, 10), (2, 17), (4, 24), (6, 31), (8, 38), (10, 45)],
   [(6, 9), (4, 2), (2, 5), (0, 12), (2, 19), (4, 26), (6, 33), (8, 40), (10, 47)],
   [(10, 21), (8, 14), (6, 7), (4, 0), (2, 7), (0, 14), (2, 21), (4, 28)],
   [(10, 19), (8, 12), (6, 5), (4, 2), (2, 9)],
   [(10, 17), (8, 10)],
   [(7, 35), (9, 42)],
   [(1, 16), (3, 23), (5, 30), (7, 37), (9, 44)],
   [(5, 3), (3, 4), (1, 11), (1, 18), (3, 25), (5, 32), (7, 39), (9, 46)],
   [(9, 15), (7, 8), (5, 1), (3, 6), (1, 13), (1, 20), (3, 27), (5, 34), (7, 41)],
   [(9, 13), (7, 6), (5, 1), (3, 8), (1, 15), (1, 22)],
   [(9, 11), (7, 4), (5, 3)],
   [(10, 48)],
   [(4, 29), (6, 36), (8, 43), (10, 50)],
   [(2, 10), (0, 17), (2, 24), (4, 31), (6, 38), (8, 45), (10, 52)],
   [(8, 9), (6, 2), (4, 5), (2, 12), (0, 19), (2, 26), (4, 33), (6, 40), (8, 47)],
   [(10, 14), (8, 7), (6, 0), (4, 7), (2, 14), (0, 21), (2, 28)],
   [(10, 12), (8, 5), (6, 2), (4, 9)],
   [(10, 10)],
   [(5, 35), (7, 42), (9, 49)],
   [(1, 16), (1, 23), (3, 30), (5, 37), (7, 44), (9, 51)],
   [(7, 3), (5, 4), (3, 11), (1, 18), (1, 25), (3, 32), (5, 39), (7, 46), (9, 53)],
   [(9, 8), (7, 1), (5, 6), (3, 13), (1, 20), (1, 27), (3, 34), (5, 41)],
   [(9, 6), (7, 1), (5, 8), (3, 15), (1, 22)],
   [(9, 4), (7, 3)],
   [(8, 48), (10, 54)],
   [(2, 29), (4, 36), (6, 43), (8, 50), (10, 56)],
   [(4, 10), (2, 17), (0, 24), (2, 31), (4, 38), (6, 45), (8, 52), (10, 58)],
   [(10, 9), (8, 2), (6, 5), (4, 12), (2, 19), (0, 26), (2, 33), (4, 40), (6, 47)],
   [(10, 7), (8, 0), (6, 7), (4, 14), (2, 21), (0, 28)],
   [(10, 5), (8, 2), (6, 9)],
   [(3, 35), (5, 42), (7, 49), (9, 55)],
   [(3, 16), (1, 23), (1, 30), (3, 37), (5, 44), (7, 51), (9, 57)],
   [(9, 3), (7, 4), (5, 11), (3, 18), (1, 25), (1, 32), (3, 39), (5, 46), (7, 53), (9, 59)],
   [(9, 1), (7, 6), (5, 13), (3, 20), (1, 27), (1, 34), (3, 41)],
   [(9, 1), (7, 8), (5, 15), (3, 22)],
   [(9, 3)]]

/-- The same table computed from the automaton. -/
def rowsC : List (List (ℕ × ℕ)) :=
  repStates.map fun s => (List.range 21).filterMap fun t =>
    let d : ℤ := (t : ℤ) - 10
    if decide ((s.1 + d) % 2 = 0) && relB ((s.1 + d) / 2, 2 * s.2 + d) then
      some (d.natAbs, idxS ((s.1 + d) / 2, 2 * s.2 + d)) else none

/-- Numerator of `∑_{k ≤ 12} g^k/k!` over the denominator `10⁸⁴·12!` (`g` in 10⁻⁷). -/
def expNum (g : ℕ) : ℕ :=
  ((List.range 13).map fun k => g ^ k * 10 ^ (7 * (12 - k)) * (479001600 / Nat.factorial k)).sum

/-- A level is correct (R (2.1)): `1 ≤ w ≤ 3·10⁶` in units of `10⁸`, and `A(τ) w ≤ e^g w`. -/
def levelOK (L : Level) : Bool :=
  ((List.range 60).all fun i => decide (10 ^ 8 ≤ L.w.getD i 0) && decide (L.w.getD i 0 ≤ 3 * 10 ^ 14)) &&
  (List.range 60).all fun i => decide
    (((rowsN.getD i []).map fun e => tauN L e.1 * L.w.getD e.2 0).sum * (10 ^ 84 * 479001600) ≤
      expNum L.g * (L.w.getD i 0 * 10 ^ 7))

/-- The universal level fits every probability vector. -/
def uniOK (L : Level) (fns : List Fn) : Bool :=
  (List.range 10).all fun i =>
    posOK (List.replicate 11 1) (fns.getD i ⟨0, []⟩) (i + 1) &&
    vacOK (List.replicate 11 1) (fns.getD i ⟨0, []⟩) (i + 1) (tauN L (i + 1))

/-- All levels of one ladder are correct, and no charge exceeds the universal one. -/
def levsOK (gU : ℕ) (C : PCert) : Bool := C.rungs.all fun r => levelOK r.lev && decide (r.lev.g ≤ gU)

/-! ## 5. Real meaning -/

/-- `θ₁ = e^{-h₁}`, `h₁ = 0.43536`. -/
@[irreducible] noncomputable def th1 : ℝ := Real.exp (-(43536 / 100000))

/-- The charge of a level. -/
noncomputable def gR (L : Level) : ℝ := (L.g : ℝ) / 10 ^ 7

/-- `τ_d` of a level. -/
noncomputable def tauR (L : Level) (d : ℕ) : ℝ := (tauN L d : ℝ) / 10 ^ 7

/-- The weight vector of a level. -/
noncomputable def wR (L : Level) (s : ℤ × ℤ) : ℝ := (L.w.getD (idxS s) 0 : ℝ) / 10 ^ 8

/-- `ϱ_β ≤ τ`. -/
def Fits (β : Fin 11 → ℝ) (L : Level) : Prop := ∀ d : ℕ, 1 ≤ d → d ≤ 10 → B3Block.rho (H := 10) β (d : ℤ) ≤ tauR L d

open Classical in
/-- The charge `φ(β)` (R 2.1) over a list of levels, `gmax` if none fits. -/
noncomputable def chargeL (gmax : ℝ) (β : Fin 11 → ℝ) : List Level → ℝ
  | [] => gmax
  | L :: Ls => if Fits β L then min (gR L) (chargeL gmax β Ls) else chargeL gmax β Ls

/-- The coefficients of a polynomial as real numbers. -/
noncomputable def zR (z : List ℤ) (k : Fin 11) : ℝ := ((z.getD (k : ℕ) 0 : ℤ) : ℝ) / 10 ^ 6

/-- A probability vector. -/
def Prob (β : Fin 11 → ℝ) : Prop := (∀ k, 0 ≤ β k) ∧ ∑ k, β k = 1

/-- The support of `β` lies in the support of `z`. -/
def SuppIn (z : List ℤ) (β : Fin 11 → ℝ) : Prop := ∀ k : Fin 11, inD z (k : ℕ) = false → β k = 0

end B2Level
