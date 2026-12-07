import Mathlib

/-!
# Definitions (frozen)

Section 1 is what the main theorems (and the later Theorem A package) need. Sections 2 to 5 are used only inside the
proof. Source: `b3_block_2026-12-06/r8a_block_theorem_writeup/BLOCK_THEOREM.md` (BT) and
`b3_o3_night_2026-12-05/it02c_transfer_h7/TRANSFER.txt` (TR).
-/

set_option linter.style.longLine false

open Finset

namespace B3Block

/-! ## 1. Blocks and the carry quantity -/

/-- The integer box `[-H, H]^n`. -/
def box (H n : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(H : ℤ)) (H : ℤ)

/-- The scalar product of an integer vector and a vector of angles. -/
noncomputable def dot {n : ℕ} (v : Fin n → ℤ) (x : Fin n → ℝ) : ℝ := ∑ j, (v j : ℝ) * x j

/-- `f θ = |2/5 + (3/5) cos θ|`, the modulus of the digit transform of the weights `(3/10, 2/5, 3/10)` (BT 1.1). -/
noncomputable def digitF (θ : ℝ) : ℝ := |2 / 5 + 3 / 5 * Real.cos θ|

/-- `F_n(x) = ∏ f(x_j)`. -/
noncomputable def Fprod (f : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ := ∏ j, f (x j)

/-- A block of degree `H` and length `K` for the digit function `f` (BT 1.2, TR (B1)-(B4)): `μ v` is the coefficient
`T^(v)`. `symm` says that the transform is real (its sine part vanishes), `major` is (B3) for the cosine part. -/
structure IsBlock (f : ℝ → ℝ) (H K : ℕ) (μ : (Fin K → ℤ) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ μ v
  supp : ∀ v, v ∉ box H K → μ v = 0
  mass : ∑ v ∈ box H K, μ v = 1
  symm : ∀ v, μ (-v) = μ v
  major : ∀ x : Fin K → ℝ, ∏ j, f (x j) ≤ ∑ v ∈ box H K, μ v * Real.cos (∑ j, (v j : ℝ) * x j)

/-- `c_k = 3^k + 3^(2N-k)`, the coefficient of digit `k < N` of a base-3 palindrome with `2N+1` digits. -/
def palCoeff (N k : ℕ) : ℤ := 3 ^ k + 3 ^ (2 * N - k)

/-- `W(u)` for `M` consecutive blocks of length `K` flush against the centre (TR section 1): coordinate `i` of block `m`
(both counted from 0) sits at position `N - M K + m K + i`. Used only for `M K ≤ N`. -/
def carryW (K N M : ℕ) (u : Fin M → Fin K → ℤ) : ℤ :=
  ∑ m, ∑ i, u m i * palCoeff N (N - M * K + m * K + i)

/-- The carry quantity `ν(M) = ∑_{u : W(u) = 0} ∏_m T^(u^(m))` (BT 1.3, TR section 1), for palindromes with `2N+1` digits. -/
noncomputable def carryNu (H K : ℕ) (μ : (Fin K → ℤ) → ℝ) (N M : ℕ) : ℝ :=
  ∑ u ∈ (Fintype.piFinset fun _ : Fin M => box H K) with carryW K N M u = 0, ∏ m, μ (u m)

/-! ### The automaton (TR section 3, BT 1.3) -/

/-- Reading a digit `d` in state `(c, r)`: allowed iff `3 ∣ c + d`, then `((c+d)/3, 3r+d)`. -/
def step (s : ℤ × ℤ) (d : ℤ) : Option (ℤ × ℤ) :=
  if 3 ∣ s.1 + d then some ((s.1 + d) / 3, 3 * s.2 + d) else none

/-- Reading a word. -/
def run : ℤ × ℤ → List ℤ → Option (ℤ × ℤ)
  | s, [] => some s
  | s, d :: l => (step s d).bind fun s' => run s' l

/-- Accepting states: `c + 3r = 0`. -/
def Accepting (s : ℤ × ℤ) : Prop := s.1 + 3 * s.2 = 0

/-- The relevant states at `H = 8` (BT Lemma 8): `O, ±A, ±C, ±D`. -/
def relStates : Finset (ℤ × ℤ) := {(0, 0), (1, 3), (-1, -3), (-2, 2), (2, -2), (-3, -1), (3, 1)}

/-- `runW g s l = g (end of the run)` if the word `l` can be read from `s` inside `relStates`, and `0` otherwise
(the states after each letter must be relevant, `s` itself is not tested). -/
noncomputable def runW (g : ℤ × ℤ → ℝ) : ℤ × ℤ → List ℤ → ℝ
  | s, [] => g s
  | s, d :: l =>
    if 3 ∣ s.1 + d ∧ ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates then runW g ((s.1 + d) / 3, 3 * s.2 + d) l else 0

/-- Row sum of the carry operator `B_μ` at the state `s`. -/
noncomputable def rowSum (H : ℕ) {n : ℕ} (μ : (Fin n → ℤ) → ℝ) (s : ℤ × ℤ) : ℝ :=
  ∑ v ∈ box H n, μ v * runW (fun _ => 1) s (List.ofFn v)

/-! ## 2. Laws with their transforms -/

/-- `μ` is a symmetric probability law on `[-H,H]^n` with (real) transform `T`. -/
structure IsPair (H n : ℕ) (μ : (Fin n → ℤ) → ℝ) (T : (Fin n → ℝ) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ μ v
  supp : ∀ v, v ∉ box H n → μ v = 0
  symm : ∀ v, μ (-v) = μ v
  one : T 0 = 1
  char : ∀ x, ∑ v ∈ box H n, (μ v : ℂ) * Complex.exp ((dot v x : ℂ) * Complex.I) = (T x : ℂ)

/-- Sub-block `i` of a vector of length `∑ κ_i`. -/
def restr {α : Type} {R : ℕ} (κ : Fin R → ℕ) (v : Fin (∑ i, κ i) → α) (i : Fin R) : Fin (κ i) → α :=
  fun j => v (finSigmaFinEquiv ⟨i, j⟩)

/-- Product law over sub-blocks. -/
noncomputable def prodMu {R : ℕ} (κ : Fin R → ℕ) (μ : ∀ i, (Fin (κ i) → ℤ) → ℝ) (v : Fin (∑ i, κ i) → ℤ) : ℝ :=
  ∏ i, μ i (restr κ v i)

/-- Product transform over sub-blocks. -/
noncomputable def prodT {R : ℕ} (κ : Fin R → ℕ) (T : ∀ i, (Fin (κ i) → ℝ) → ℝ) (x : Fin (∑ i, κ i) → ℝ) : ℝ :=
  ∏ i, T i (restr κ x i)

/-! ## 3. Type classes (BT section 3); digits `0..H` -/

/-- Types of length `n`: digit counts `(m_0, ..., m_H)` with sum `n`. Irreducible, because otherwise the elaborator tries
to evaluate `types 2 200`; use `simp [types]` or `unfold types`. -/
@[irreducible] def types (H n : ℕ) : Finset (Fin (H + 1) → ℕ) := Finset.piAntidiag Finset.univ n

/-- The type class `C_m`: digit vectors with exactly `m k` entries equal to `k`. -/
def cls {H : ℕ} (n : ℕ) (m : Fin (H + 1) → ℕ) : Finset (Fin n → Fin (H + 1)) :=
  Finset.univ.filter fun ζ => ∀ k, (Finset.univ.filter fun j => ζ j = k).card = m k

/-- `N_m = |C_m|`, as a real number. -/
noncomputable def clsN {H : ℕ} (n : ℕ) (m : Fin (H + 1) → ℕ) : ℝ := ((cls n m).card : ℝ)

/-- `S_m(x)`, the transform of the uniform law on `C_m`. -/
noncomputable def typeS {H : ℕ} (n : ℕ) (m : Fin (H + 1) → ℕ) (x : Fin n → ℝ) : ℂ :=
  (clsN n m : ℂ)⁻¹ * ∑ ζ ∈ cls n m, Complex.exp (((∑ j, ((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I)

/-- `T_m = |S_m|²`. -/
noncomputable def typeT {H : ℕ} (n : ℕ) (m : Fin (H + 1) → ℕ) (x : Fin n → ℝ) : ℝ := ‖typeS n m x‖ ^ 2

/-- The law of `ζ - ζ'`, with `ζ, ζ'` independent and uniform on `C_m`. -/
noncomputable def typeMu {H : ℕ} (n : ℕ) (m : Fin (H + 1) → ℕ) (v : Fin n → ℤ) : ℝ :=
  (((cls n m ×ˢ cls n m).filter fun q => ∀ j, ((q.1 j : ℕ) : ℤ) - ((q.2 j : ℕ) : ℤ) = v j).card : ℝ) / clsN n m ^ 2

/-- `P(θ) = ∑ z_k e^{ikθ}`. -/
noncomputable def trigP {H : ℕ} (z : Fin (H + 1) → ℝ) (θ : ℝ) : ℂ :=
  ∑ k, (z k : ℂ) * Complex.exp (((((k : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)

/-- Condition (B) of BT 4.1 at the exponent `p`, with `θ₁ = q₀ e^{ε₁}` (real powers). -/
def NormCond {H : ℕ} (z φ : Fin (H + 1) → ℝ) (θ₁ p : ℝ) : Prop :=
  ∑ k, |z k| ^ p * Real.exp ((p - 1) * φ k) ≤ θ₁ ^ (p - 1)

/-- The polynomial hypothesis of BT 4.1: (A) and (B) for every `p ∈ [1, 2]`. -/
def PolyHyp (H : ℕ) (f : ℝ → ℝ) (φ : Fin (H + 1) → ℝ) (θ₁ : ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → p ≤ 2 → ∃ z : Fin (H + 1) → ℝ, (∀ θ, f θ ≤ ‖trigP z θ‖ ^ 2) ∧ NormCond z φ θ₁ p

/-- `N^eff_m = N_m e^{-pen m}` (BT 3.3). -/
noncomputable def Neff {H : ℕ} (pen : (Fin (H + 1) → ℕ) → ℝ) (n : ℕ) (m : Fin (H + 1) → ℕ) : ℝ :=
  clsN n m * Real.exp (-pen m)

/-! ## 4. The far part (BT section 5) -/

/-- Tuples of types, one for each sub-block. -/
def tuples (H : ℕ) {R : ℕ} (κ : Fin R → ℕ) : Finset (Fin R → Fin (H + 1) → ℕ) :=
  Fintype.piFinset fun i => types H (κ i)

/-- `w_M = min(1, e^{a_M})`, `e^{a_M} = ∏ N^eff θ^κ_i`, `θ = q₀ e^ε`. -/
noncomputable def farW {H R : ℕ} (pen : (Fin (H + 1) → ℕ) → ℝ) (θ : ℝ) (κ : Fin R → ℕ)
    (M : Fin R → Fin (H + 1) → ℕ) : ℝ :=
  min 1 (∏ i, (Neff pen (κ i) (M i) * θ ^ κ i))

/-- `W = ∑ w_M`. -/
noncomputable def farTot {H R : ℕ} (pen : (Fin (H + 1) → ℕ) → ℝ) (θ : ℝ) (κ : Fin R → ℕ) : ℝ :=
  ∑ M ∈ tuples H κ, farW pen θ κ M

/-- The law of `T_far`. -/
noncomputable def farMu {H R : ℕ} (pen : (Fin (H + 1) → ℕ) → ℝ) (θ : ℝ) (κ : Fin R → ℕ)
    (v : Fin (∑ i, κ i) → ℤ) : ℝ :=
  ∑ M ∈ tuples H κ, farW pen θ κ M / farTot pen θ κ * prodMu κ (fun i => typeMu (κ i) (M i)) v

/-- `T_far`. -/
noncomputable def farT {H R : ℕ} (pen : (Fin (H + 1) → ℕ) → ℝ) (θ : ℝ) (κ : Fin R → ℕ)
    (x : Fin (∑ i, κ i) → ℝ) : ℝ :=
  ∑ M ∈ tuples H κ, farW pen θ κ M / farTot pen θ κ * prodT κ (fun i => typeT (κ i) (M i)) x

/-- `M` picks, in every sub-block `i`, an element of `t i` that maximises `b + τ a` (BT 5.2, "active at τ"). -/
def Active {ι α : Type} (t : ι → Finset α) (a b : ι → α → ℝ) (τ : ℝ) (M : ι → α) : Prop :=
  (∀ i, M i ∈ t i) ∧ ∀ i, ∀ m ∈ t i, b i m + τ * a i m ≤ b i (M i) + τ * a i (M i)

/-! ## 5. Carry weights (BT section 8) -/

/-- `ϱ(d) = ∑_{k - l = d} √(β_k β_l)` (BT Lemma 9). -/
noncomputable def rho {H : ℕ} (β : Fin (H + 1) → ℝ) (d : ℤ) : ℝ :=
  ∑ k : Fin (H + 1), ∑ l : Fin (H + 1),
    if ((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) = d then Real.sqrt (β k * β l) else 0

/-- The weight vector on the relevant states (BT 8.4): 1 at `O`, `wA` at `±A`, `wC` at `±C`, `wD` elsewhere. -/
noncomputable def wvec (wA wC wD : ℝ) (s : ℤ × ℤ) : ℝ :=
  if s = (0, 0) then 1 else if s = (1, 3) ∨ s = (-1, -3) then wA
  else if s = (-2, 2) ∨ s = (2, -2) then wC else wD

/-- `r₇(y) = √(y(1-y))`. -/
noncomputable def r7 (y : ℝ) : ℝ := Real.sqrt (y * (1 - y))

/-- `r₄(y) = min(1/√2, 1/2 + r₇(y))`. -/
noncomputable def r4 (y : ℝ) : ℝ := min (1 / Real.sqrt 2) (1 / 2 + r7 y)

/-! ## 6. The near-origin part (BT section 6) -/

/-- Average over all sign changes of the coordinates. -/
noncomputable def signAvg {n : ℕ} (T : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ e : Fin n → ℤˣ, ((2 : ℝ) ^ n)⁻¹ * T fun j => (((e j : ℤˣ) : ℤ) : ℝ) * x j

/-- The same for laws. -/
noncomputable def signAvgMu {n : ℕ} (μ : (Fin n → ℤ) → ℝ) (v : Fin n → ℤ) : ℝ :=
  ∑ e : Fin n → ℤˣ, ((2 : ℝ) ^ n)⁻¹ * μ fun j => ((e j : ℤˣ) : ℤ) * v j

/-- Average over all permutations of the coordinates. -/
noncomputable def permAvg {n : ℕ} (T : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((n.factorial : ℝ))⁻¹ * T (x ∘ σ)

/-- The same for laws. -/
noncomputable def permAvgMu {n : ℕ} (μ : (Fin n → ℤ) → ℝ) (v : Fin n → ℤ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((n.factorial : ℝ))⁻¹ * μ (v ∘ σ)

/-- `S(x) = ∑ (1 - cos x_j)` (BT section 6). -/
noncomputable def Sx {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ j, (1 - Real.cos (x j))

end B3Block
