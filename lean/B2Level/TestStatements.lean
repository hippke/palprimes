import B2Level.Skeleton

/-! # Small tests of the definitions and of the target statements (no item is used) -/

set_option linter.style.longLine false

open Finset

namespace B2Level

/-! ## The targets -/

example : Palprimes.bigB 2 = 6 := rfl
example (N : ℕ) : palSet N = Palprimes.piStar 2 N := rfl
example (N q : ℕ) : ((palSet N).filter fun n => q ∣ n).card = Palprimes.countDvd (Palprimes.piStar 2 N) q := rfl
example (q : ℕ) : ArithmeticFunction.cardDistinctFactors q = q.primeFactors.card := rfl

/-- 101 = 5, 111 = 7; of 10001 = 17, 10101 = 21, 11011 = 27, 11111 = 31 two are coprime to 6. -/
example : palSet 1 = {5, 7} := by decide +kernel
example : palSet 2 = {17, 31} := by decide +kernel
example : palSet 3 = {65, 73, 85, 107, 119, 127} := by decide +kernel

/-- The two forms at `157/500` are equivalent. -/
example : LevelB2 ↔ LevelAt (157 / 500) :=
  ⟨levelAt_of, fun ⟨N₀, h⟩ => ⟨N₀, fun N hN => by rw [Nat.cast_ofNat]; exact h N hN⟩⟩

/-- `LevelElem` covers every `θ < 0.314`, and improves the old `0.2608`. -/
example (h : LevelElem) : ∀ θ < (314 / 1000 : ℝ), LevelAt θ := fun θ hθ => h θ (by linarith)
example (h : LevelElem) : LevelAt (2608 / 10000) := h _ (by norm_num)

/-- `TL1B2` is literally the hypothesis of `level_theta`. -/
example (h : TL1B2) : LevelB2 :=
  Palprimes.level_theta 2 le_rfl (157 / 500) kap0 (by norm_num) (by norm_num) (by unfold kap0; norm_num)
    (by unfold kap0; norm_num) h

/-! ## Relations and the automaton -/

example : Wn 4 4 ![2, -3, -3, 2] = 0 := by decide
example : Wn 7 4 ![2, -3, -3, 2] = 0 := by decide
example : Wn 3 3 ![2, -5, 2] = 0 := by decide
/-- No relation with coefficients `≤ 2` at length 4. -/
example : ∀ u ∈ B3Block.box 2 4, Wn 4 4 u = 0 → u = 0 := by decide +kernel

example : relStates.card = 119 := by decide +kernel
example : ((relStates ×ˢ Finset.Icc (-10 : ℤ) 10).filter fun q =>
    2 ∣ q.1.1 + q.2 ∧ ((q.1.1 + q.2) / 2, 2 * q.1.2 + q.2) ∈ relStates).card = 629 := by decide +kernel
example : relStates = repStates.toFinset ∪ (repStates.map fun s => -s).toFinset := by decide +kernel
example : relStates.filter (fun s => s.1 + 2 * s.2 = 0) = {(0, 0), (6, -3), (-6, 3)} := by decide +kernel
example : (rowsN.map List.length).sum = 319 ∧ rowsN.length = 60 := by decide +kernel
example : run (0, 0) [2, -3, -3, 2] = some (0, 0) := by decide
example : run (0, 0) [1] = none := by decide

/-! ## The checker: negative controls (each certificate is wrong and must be rejected) -/

example : levels.length = 143 := by decide +kernel

/-- The interval of P1 extended to 1.04. -/
example : certOK uniL.g { cert1 with p0 := 10400 } = false := by decide +kernel
/-- The interval of P8 extended to 1.7. -/
example : certOK uniL.g { cert8 with p0 := 17000 } = false := by decide +kernel
/-- P8 without its lowest level; without a middle one. -/
example : certOK uniL.g { cert8 with rungs := cert8.rungs.dropLast } = false := by decide +kernel
example : certOK uniL.g { cert8 with rungs := cert8.rungs.eraseIdx 8 } = false := by decide +kernel
/-- P8 with a coefficient 0.2 % too large. -/
example : certOK uniL.g { cert8 with z := cert8.z.set 5 770000 } = false := by decide +kernel
/-- P4 with forged bounds for `ln|z_k|`. -/
example : certOK uniL.g { cert4 with lz := cert4.lz.map (· + 10 ^ 7) } = false := by decide +kernel
/-- The levels of P8 with the charge reduced by 10 %. -/
example : (cert8.rungs.map fun r => levelOK { r.lev with g := r.lev.g * 9 / 10 }).any id = false := by decide +kernel


end B2Level
