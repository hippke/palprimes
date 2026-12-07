import KappaP.Statements

namespace KappaP.K07
open Finset

/-- Bound on a weighted digit sum: `(b-1)|Σ tᵢ bⁱ| ≤ H (bᵐ - 1)` for digits `|tᵢ| ≤ H`. -/
lemma abs_digit_bound (B : ℤ) (hB : 2 ≤ B) (m : ℕ) (t : ℕ → ℤ) (H : ℤ) (hbox : ∀ i, |t i| ≤ H) :
    (B - 1) * |∑ i ∈ range m, t i * B ^ i| ≤ H * (B ^ m - 1) := by
  have h1 : |∑ i ∈ range m, t i * B ^ i| ≤ ∑ i ∈ range m, H * B ^ i := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have hB0 : (0 : ℤ) < B := by linarith
    rw [abs_mul, abs_of_pos (pow_pos hB0 i)]
    exact mul_le_mul_of_nonneg_right (hbox i) (pow_pos hB0 i).le
  have h2 : (B - 1) * ∑ i ∈ range m, H * B ^ i = H * (B ^ m - 1) := by
    rw [← Finset.mul_sum]
    have := geom_sum_mul B m
    linear_combination H * this
  calc (B - 1) * |∑ i ∈ range m, t i * B ^ i|
      ≤ (B - 1) * ∑ i ∈ range m, H * B ^ i := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = H * (B ^ m - 1) := h2

/-- Splitting the sum of Lemma R' into the bottom value and the reversed value. -/
lemma split_sum (B : ℤ) (n ℓ : ℕ) (t : ℕ → ℤ) :
    ∑ i ∈ range n, t i * (B ^ i + B ^ (ℓ + 2 * n - 1 - i)) =
      ∑ i ∈ range n, t i * B ^ i + B ^ ℓ * B ^ n * ∑ i ∈ range n, t i * B ^ (n - 1 - i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show ℓ + 2 * n - 1 - i = ℓ + n + (n - 1 - i) by omega]
  ring

/-- For `i < n`: `B² - 1` divides `Bⁱ - Bⁿ · B · B^(n-1-i)`. -/
lemma pair_dvd (B : ℤ) (n i : ℕ) (hi : i < n) :
    (B ^ 2 - 1) ∣ B ^ i - B ^ n * (B * B ^ (n - 1 - i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
  rw [show i + 1 + m - 1 - i = m by omega]
  have h := sub_dvd_pow_sub_pow (B ^ 2) 1 (m + 1)
  rw [one_pow] at h
  have e : B ^ i - B ^ (i + 1 + m) * (B * B ^ m) = -(B ^ i * ((B ^ 2) ^ (m + 1) - 1)) := by ring
  rw [e]
  exact dvd_neg.mpr (h.mul_left _)

/-- The congruence `B² - 1 ∣ Σ tᵢ Bⁱ - Bⁿ · B · Σ tᵢ B^(n-1-i)`. -/
lemma mod_dvd (B : ℤ) (n : ℕ) (t : ℕ → ℤ) :
    (B ^ 2 - 1) ∣ (∑ i ∈ range n, t i * B ^ i) - B ^ n * (B * ∑ i ∈ range n, t i * B ^ (n - 1 - i)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  convert (pair_dvd B n i hi').mul_left (t i) using 1
  ring

/-- Pure arithmetic core of Lemma R'. -/
lemma core (B W H s A As P : ℤ) (hB : 3 ≤ B) (hH : H ≤ (B - 1) ^ 2 * (B + 1)) (hP : 1 ≤ P)
    (hbnd : (B - 1) * |A| ≤ H * (P - 1)) (hW : 2 * (B ^ 2 - 1) < W) (hs : 2 * |s| ≤ W)
    (hcop : IsCoprime (B ^ 2 - 1) P) (hmod : (B ^ 2 - 1) ∣ A - P * (B * As))
    (hE : A + W * P * As + s * P = 0) :
    s = 0 ∧ A = 0 ∧ As = 0 := by
  have hBpos : 0 < B := by linarith
  have hWpos : 0 < W := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, k = -(W * As + s) := ⟨_, rfl⟩
  have e : k + s = -(W * As) := by rw [hk]; ring
  have hAk : A = k * P := by rw [hk]; linear_combination hE
  -- |k| < B² - 1
  have hkabs : |k| < B ^ 2 - 1 := by
    have h1 : (B - 1) * (|k| * P) ≤ H * (P - 1) := by
      have habs : |A| = |k| * P := by rw [hAk, abs_mul, abs_of_pos (by linarith : (0:ℤ) < P)]
      rw [← habs]; exact hbnd
    have h2 : H * (P - 1) ≤ (B - 1) ^ 2 * (B + 1) * (P - 1) :=
      mul_le_mul_of_nonneg_right hH (by linarith)
    have h3 : (B ^ 2 - 1) * (P - 1) < (B ^ 2 - 1) * P :=
      mul_lt_mul_of_pos_left (by linarith) (by nlinarith)
    have h4 : (B - 1) * (|k| * P) < (B - 1) * ((B ^ 2 - 1) * P) := by
      calc (B - 1) * (|k| * P) ≤ H * (P - 1) := h1
        _ ≤ (B - 1) ^ 2 * (B + 1) * (P - 1) := h2
        _ = (B - 1) * ((B ^ 2 - 1) * (P - 1)) := by ring
        _ < (B - 1) * ((B ^ 2 - 1) * P) := mul_lt_mul_of_pos_left h3 (by linarith)
    have h5 : |k| * P < (B ^ 2 - 1) * P := lt_of_mul_lt_mul_left h4 (by linarith)
    exact lt_of_mul_lt_mul_right h5 (by linarith)
  -- |k + s| < W, hence A* = 0
  have hks : |k + s| < W := lt_of_le_of_lt (abs_add_le k s) (by linarith)
  rw [e, abs_neg, abs_mul, abs_of_pos hWpos] at hks
  have hAs1 : |As| < 1 := lt_of_mul_lt_mul_left (by linarith : W * |As| < W * 1) hWpos.le
  have hAs0 : As = 0 := Int.abs_lt_one_iff.mp hAs1
  -- (B² - 1) ∣ k, hence k = 0
  have hD : (B ^ 2 - 1) ∣ k * P := by
    rw [← hAk]
    have := hmod
    rw [hAs0] at this
    simpa using this
  have hkd : (B ^ 2 - 1) ∣ k := hcop.dvd_of_dvd_mul_right hD
  have hk0 : k = 0 := Int.eq_zero_of_abs_lt_dvd hkd hkabs
  refine ⟨?_, ?_, hAs0⟩
  · rw [hAs0, hk0] at e; linarith
  · rw [hAk, hk0]; ring

end KappaP.K07

open Finset in
open KappaP KappaP.K07 in
theorem KappaP.itemK07 : KappaP.ItemK07 := by
  intro b n ℓ H t s hb hH ht hW hs hE
  have hB : (3 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hP : (1 : ℤ) ≤ (b : ℤ) ^ n := one_le_pow₀ (by linarith)
  have hcop0 : IsCoprime ((b : ℤ) ^ 2 - 1) (b : ℤ) := ⟨-1, (b : ℤ), by ring⟩
  have hE' : (∑ i ∈ range n, t i * (b : ℤ) ^ i) + (b : ℤ) ^ ℓ * (b : ℤ) ^ n *
      (∑ i ∈ range n, t i * (b : ℤ) ^ (n - 1 - i)) + s * (b : ℤ) ^ n = 0 := by
    have := split_sum (b : ℤ) n ℓ t
    linarith [this, hE]
  obtain ⟨h1, h2, h3⟩ := core (b : ℤ) ((b : ℤ) ^ ℓ) H s _ _ ((b : ℤ) ^ n) hB hH hP
    (abs_digit_bound (b : ℤ) (by linarith) n t H ht) hW hs (hcop0.pow_right) (mod_dvd (b : ℤ) n t) hE'
  exact ⟨h1, h2, h3⟩
