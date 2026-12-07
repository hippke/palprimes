import B3High.Skeleton

/-! # Small tests of the definitions and of the main statement (no item is used) -/

set_option linter.style.longLine false

open Finset

namespace B3High

/-! ## The target -/

set_option exponentiation.threshold 2000 in
/-- What the level package consumes: some `K ≥ 1`, a block, and a rate strictly above `17/25`. -/
theorem consumer (h : MainTheorem) : ∃ (K : ℕ) (μ : (Fin K → ℤ) → ℝ) (ρ : ℝ), 1 ≤ K ∧ 17 / 25 < ρ ∧
    B3Block.IsBlock B3Block.digitF 14 K μ ∧
    ∀ N M : ℕ, M * K ≤ N → B3Block.carryNu 14 K μ N M ≤ (3 : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ))) := by
  obtain ⟨μ, h1, h2⟩ := h (400 * 10 ^ 556) (dvd_mul_right _ _) (by norm_num)
  exact ⟨_, μ, 6801 / 10000, by norm_num, by norm_num, h1, h2⟩

/-- `M = 0`: both sides are 1. -/
example (K N : ℕ) (μ : (Fin K → ℤ) → ℝ) : B3Block.carryNu 14 K μ N 0 = 1 := by
  simp [B3Block.carryNu, B3Block.carryW]

/-- New relations at degree 14 (R 4.4): `(3, -10, 3)` and `(3, -4, -14, -4, 3)`. -/
example : B3Block.carryW 3 3 1 ![![3, -10, 3]] = 0 := by decide
example : B3Block.carryW 5 5 1 ![![3, -4, -14, -4, 3]] = 0 := by decide

/-! ## The automaton -/

example : relStates.card = 19 := by decide +kernel

/-- 67 transitions between relevant states. -/
example : ((relStates ×ˢ Finset.Icc (-14 : ℤ) 14).filter fun q =>
    3 ∣ q.1.1 + q.2 ∧ ((q.1.1 + q.2) / 3, 3 * q.1.2 + q.2) ∈ relStates).card = 67 := by decide +kernel

/-- The relevant states are the representatives and their negatives; the table `rowsN` has 36 entries: 5 for the state O and 31 = 62/2 for the pairs ±s. -/
example : relStates = repStates.toFinset ∪ (repStates.map fun s => -s).toFinset := by decide +kernel
example : (rowsN.map List.length).sum = 36 := by decide

/-- `(0,0)` is the only relevant accepting state. -/
example : ∀ s ∈ relStates, s.1 + 3 * s.2 = 0 → s = (0, 0) := by decide +kernel

example : runW (fun _ => 1) (0, 0) [3, -10, 3] = 1 := by norm_num [runW, relStates]
example : runW (fun _ => 1) (0, 0) [3, 0] = 0 := by norm_num [runW, relStates]

/-! ## The checker: negative controls (each certificate is wrong and must be rejected) -/

example : levels.length = 32 := by decide +kernel

/-- The interval of P7 extended below 1.9295. -/
example : certOK uniL.g { cert7 with p0 := 18500 } = false := by decide +kernel
/-- P7 with its lowest level removed. -/
example : certOK uniL.g { cert7 with rungs := cert7.rungs.dropLast } = false := by decide +kernel
/-- P7 with one level in the middle removed. -/
example : certOK uniL.g { cert7 with rungs := cert7.rungs.eraseIdx 5 } = false := by decide +kernel
/-- P7 with a coefficient 0.2 % too large. -/
example : certOK uniL.g { cert7 with z := cert7.z.set 1 625000 } = false := by decide +kernel
/-- P4 with a forged bound for `ln|z_6|`. -/
example : certOK uniL.g { cert4 with lz := cert4.lz.map (· + 10 ^ 7) } = false := by decide +kernel
/-- The levels of P7 with the charge reduced by 10 %. -/
example : (cert7.rungs.map fun r => levelOK { r.lev with g := r.lev.g * 9 / 10 }).any id = false := by decide +kernel

/-- `exp 0` and a value: `e^{-1} = 0.36787944...`. -/
example : expUp 0 = 2 ^ 40 + 1 := by decide +kernel
example : 36787944 * 2 ^ 40 < expUp (10 ^ 14) * 10 ^ 8 ∧ expUp (10 ^ 14) * 10 ^ 8 < 36787945 * 2 ^ 40 := by decide +kernel
example : 36787930 * 2 ^ 40 < expLo (10 ^ 10) * 10 ^ 8 ∧ expLo (10 ^ 10) * 10 ^ 8 < 36787945 * 2 ^ 40 := by decide +kernel


end B3High
