import KappaP.Statements

/-! Tests of the frozen statements (nothing here is used by the proof). -/

set_option linter.style.longLine false

open Finset

namespace KappaP

/-- T1 contains the published theorem at `κ = 7/10`. -/
example (h : MainTheoremK) : KappaOmega2.MainTheoremK := by
  intro b hb
  refine (h b hb).mono ?_
  rintro n ⟨h1, h2⟩
  exact ⟨fun i hi => h1 i (by omega), h2⟩

/-- `PalExcept b 0 n` says that `n` is a palindrome. -/
example (b n : ℕ) : PalExcept b 0 n ↔ (Nat.digits b n).reverse = Nat.digits b n := by
  simp [PalExcept]

/-- `bigB`, `xx`, `WK` mean what the review says. -/
example (b N : ℕ) : KappaOmega2.xx b N = (b : ℝ) ^ (2 * N + 1) ∧ Palprimes.bigB b = b ^ 3 - b ∧
    WK b N = b ^ (2 * N + 1 - 2 * (37 * (2 * N + 1) / 100)) := ⟨rfl, rfl, rfl⟩

/-- A small κ-palindrome that is not a palindrome: 15 digits, `⌊37·15/100⌋ = 5` mirrored pairs. -/
example : IsKappaPal 10 123451236754321 ∧ (Nat.digits 10 123451236754321).reverse ≠ Nat.digits 10 123451236754321 := by
  unfold IsKappaPal; norm_num; decide

/-- The free middle block is not empty, and at `N = 50` there are 37 mirrored pairs and 27 free digits. -/
example : mK 50 = 37 ∧ ellK 50 = 27 ∧ fN 50 = 13 ∧ nN 50 = 37 := by decide

/-- `CosMaj` is satisfiable (the trivial majorant 1) and not trivial: the zero-mass `V` is at least 1 for it. -/
example (x : ℝ) (hx : 0 ≤ x) (F : ℝ → ℂ) (hF : ∀ α, ‖F α‖ ≤ 1) (p : ℝ) (hp : 0 ≤ p) : CosMaj x F p 1 1 :=
  ⟨Unit, univ, fun _ => 1, fun _ => 0, by simp, fun α => by simpa using Real.rpow_le_one (norm_nonneg _) (hF α) hp,
    by simp, by simp, by simpa using hx⟩

example (X : ℕ) (a : ℕ → ℝ) : KappaOmega2.mw4 X a = ∑ s ∈ range (2 * X - 1), conv2 X a s ^ 2 := rfl

/-- A digit law in the simplest case: one digit. -/
example (B : ℕ) (g : ℕ → ℝ) (n : ℕ) (hn : n < B) : dlaw 1 (fun _ => B) (fun _ => 1) (fun _ => g) n = g n := by
  unfold dlaw dbox dval
  rw [Finset.sum_eq_single (fun _ => n)]
  · simp
  · intro t _ ht
    rw [ite_eq_right]
    intro h
    apply ht
    funext i
    rw [Subsingleton.elim i 0]
    simpa using h
  · intro h
    exact absurd (by simpa [Fintype.mem_piFinset] using hn) h

end KappaP
