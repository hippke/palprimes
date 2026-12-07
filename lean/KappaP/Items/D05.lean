import KappaP.Statements

namespace KappaP.D05

lemma D05_bigB_pos (b : ℕ) (hb : 2 ≤ b) : 1 ≤ Palprimes.bigB b := by
  unfold Palprimes.bigB
  have h4 : b * 4 ≤ b ^ 3 := by
    have e : b ^ 3 = b * (b * b) := by ring
    rw [e]; nlinarith
  generalize b ^ 3 = c at *
  omega

lemma D05_bigB_dvd (b : ℕ) : b ∣ Palprimes.bigB b := by
  unfold Palprimes.bigB
  exact Nat.dvd_sub (dvd_pow_self b (by norm_num)) dvd_rfl

lemma D05_Mmid_eq (W : ℕ) (β : ℝ) : ‖KappaOmega2.Mmid W β‖ = ‖Palprimes.dirK W β‖ / W := by
  unfold KappaOmega2.Mmid Palprimes.dirK
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  ring

lemma D05_Mmid_le (W : ℕ) (hW : 1 ≤ W) (β : ℝ) (hβ : 0 < Palprimes.distZ β) :
    ‖KappaOmega2.Mmid W β‖ ≤ 1 / (2 * (W : ℝ) * Palprimes.distZ β) := by
  rw [D05_Mmid_eq]
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hd : Palprimes.distZ β ≠ 0 := ne_of_gt hβ
  have hW' : (W : ℝ) ≠ 0 := ne_of_gt hW0
  have h := Palprimes.norm_dirK_le W β hβ
  rw [div_le_iff₀ hW0]
  calc ‖Palprimes.dirK W β‖ ≤ 1 / (2 * Palprimes.distZ β) := h
    _ = 1 / (2 * (W : ℝ) * Palprimes.distZ β) * W := by field_simp

end KappaP.D05

open Finset in
theorem KappaP.itemD05 : KappaP.ItemD05 := by
  unfold KappaP.ItemD05
  intro b W e q h k hb hW hq hqB hhq
  have hr1 : 0 < Palprimes.bigB b := KappaP.D05.D05_bigB_pos b hb
  have hqb : Nat.Coprime q b := Nat.Coprime.coprime_dvd_right (KappaP.D05.D05_bigB_dvd b) hqB
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < (Palprimes.bigB b : ℝ) := by exact_mod_cast hr1
  have hqr0 : 0 < q * Palprimes.bigB b := Nat.mul_pos (by omega) hr1
  set n : ℕ := b ^ e * (h * Palprimes.bigB b + k * q) with hn
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq0
  have hrne : (Palprimes.bigB b : ℝ) ≠ 0 := ne_of_gt hr0
  have hα : (b : ℝ) ^ e * ((h : ℝ) / q + (k : ℝ) / (Palprimes.bigB b : ℝ))
      = ((n : ℤ) : ℝ) / ((q * Palprimes.bigB b : ℕ) : ℝ) := by
    rw [hn]; push_cast; field_simp
  have hnd : ¬ ((q * Palprimes.bigB b : ℕ) : ℤ) ∣ (n : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    intro hd
    have h1 : q ∣ n := dvd_trans (dvd_mul_right q _) hd
    have h2 : q ∣ b ^ e * h * Palprimes.bigB b := by
      have e' : n = b ^ e * h * Palprimes.bigB b + q * (b ^ e * k) := by rw [hn]; ring
      rw [e'] at h1
      exact (Nat.dvd_add_left (dvd_mul_right q _)).1 h1
    have hc : Nat.Coprime q (b ^ e * h * Palprimes.bigB b) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hqb) hhq.symm) hqB
    have := Nat.Coprime.eq_one_of_dvd hc h2
    omega
  have hdist := Palprimes.distZ_div_ge n (q * Palprimes.bigB b) hqr0 hnd
  have hdpos : 0 < Palprimes.distZ (((n : ℤ) : ℝ) / ((q * Palprimes.bigB b : ℕ) : ℝ)) :=
    lt_of_lt_of_le (by positivity) hdist
  calc ‖KappaOmega2.Mmid W ((b : ℝ) ^ e * ((h : ℝ) / q + (k : ℝ) / (Palprimes.bigB b : ℝ)))‖
      ≤ 1 / (2 * (W : ℝ) * Palprimes.distZ (((n : ℤ) : ℝ) / ((q * Palprimes.bigB b : ℕ) : ℝ))) := by
        rw [hα]; exact KappaP.D05.D05_Mmid_le W hW _ hdpos
    _ ≤ 1 / (2 * (W : ℝ) * (1 / ((q * Palprimes.bigB b : ℕ) : ℝ))) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = (q : ℝ) * Palprimes.bigB b / (2 * W) := by push_cast; field_simp
    _ ≤ (q : ℝ) * Palprimes.bigB b / W := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith
