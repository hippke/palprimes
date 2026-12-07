import B3Block.Statements

namespace B3Block.C07
open B3Block Finset

lemma factorial_mul_pow_le (r t : ℕ) : Nat.factorial t * t ^ r ≤ Nat.factorial r * t ^ t := by
  rcases le_or_gt t r with htr | hrt
  · have h1 : Nat.factorial t * t ^ (r - t) ≤ Nat.factorial r :=
      Nat.factorial_mul_pow_sub_le_factorial htr
    calc
      Nat.factorial t * t ^ r = Nat.factorial t * t ^ (r - t + t) := by rw [Nat.sub_add_cancel htr]
      _ = (Nat.factorial t * t ^ (r - t)) * t ^ t := by rw [pow_add, Nat.mul_assoc]
      _ ≤ Nat.factorial r * t ^ t := Nat.mul_le_mul_right _ h1
  · have hrt' : r ≤ t := Nat.le_of_lt hrt
    have h1 : Nat.factorial t = Nat.factorial r * t.descFactorial (t - r) := by
      have h := Nat.factorial_mul_descFactorial (Nat.sub_le t r)
      rwa [Nat.sub_sub_self hrt', Eq.comm] at h
    calc
      Nat.factorial t * t ^ r = Nat.factorial r * t.descFactorial (t - r) * t ^ r := by rw [h1]
      _ ≤ Nat.factorial r * t ^ (t - r) * t ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow t (t - r)))
      _ = Nat.factorial r * t ^ t := by rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hrt']

lemma multinomial_prob_le {H n : ℕ} (m m' : Fin (H + 1) → ℕ)
    (hm : ∑ k, m k = n) (hm' : ∑ k, m' k = n) :
    Nat.multinomial Finset.univ m' * ∏ k, m k ^ m' k ≤
      Nat.multinomial Finset.univ m * ∏ k, m k ^ m k := by
  have hprod :
      (∏ k : Fin (H + 1), Nat.factorial (m k) * m k ^ m' k) ≤
        ∏ k : Fin (H + 1), Nat.factorial (m' k) * m k ^ m k :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun k _ => factorial_mul_pow_le (m' k) (m k)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  have hspec_m : (∏ k, Nat.factorial (m k)) * Nat.multinomial Finset.univ m = Nat.factorial n := by
    simpa [hm] using Nat.multinomial_spec Finset.univ m
  have hspec_m' : (∏ k, Nat.factorial (m' k)) * Nat.multinomial Finset.univ m' = Nat.factorial n := by
    simpa [hm'] using Nat.multinomial_spec Finset.univ m'
  have hmul :
      (Nat.factorial n * (Nat.multinomial Finset.univ m' * ∏ k, m k ^ m' k)) ≤
        Nat.factorial n * (Nat.multinomial Finset.univ m * ∏ k, m k ^ m k) := by
    calc
      Nat.factorial n * (Nat.multinomial Finset.univ m' * ∏ k, m k ^ m' k)
        = ((∏ k, Nat.factorial (m k)) * Nat.multinomial Finset.univ m) *
            (Nat.multinomial Finset.univ m' * ∏ k, m k ^ m' k) := by rw [hspec_m]
      _ = (Nat.multinomial Finset.univ m * Nat.multinomial Finset.univ m') *
            ((∏ k, Nat.factorial (m k)) * ∏ k, m k ^ m' k) := by ring
      _ ≤ (Nat.multinomial Finset.univ m * Nat.multinomial Finset.univ m') *
            ((∏ k, Nat.factorial (m' k)) * ∏ k, m k ^ m k) := Nat.mul_le_mul_left _ hprod
      _ = ((∏ k, Nat.factorial (m' k)) * Nat.multinomial Finset.univ m') *
            (Nat.multinomial Finset.univ m * ∏ k, m k ^ m k) := by ring
      _ = Nat.factorial n * (Nat.multinomial Finset.univ m * ∏ k, m k ^ m k) := by rw [hspec_m']
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos n)

end B3Block.C07

theorem B3Block.itemC07 : B3Block.ItemC07 := by
  intro H n m hn hm
  unfold types at hm ⊢
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_sum : ∑ k, m k = n := (Finset.mem_piAntidiag.mp hm).1
  let β : Fin (H + 1) → ℝ := fun k => (m k : ℝ) / (n : ℝ)
  have hβ_sum : ∑ k, β k = 1 := by
    simp only [β, ← Finset.sum_div]
    have hnum : (∑ k : Fin (H + 1), (m k : ℝ)) = (n : ℝ) := by
      exact_mod_cast hm_sum
    rw [hnum, div_self hn_pos.ne']
  have hsum_P :
      (∑ m' ∈ Finset.piAntidiag Finset.univ n,
          (Nat.multinomial Finset.univ m' : ℝ) * ∏ k, β k ^ m' k) = 1 := by
    have hpow := Finset.sum_pow_eq_sum_piAntidiag Finset.univ β n
    rw [hβ_sum, one_pow] at hpow
    exact hpow.symm
  have hle_P : ∀ m' ∈ Finset.piAntidiag Finset.univ n,
      (Nat.multinomial Finset.univ m' : ℝ) * ∏ k, β k ^ m' k ≤
        (Nat.multinomial Finset.univ m : ℝ) * ∏ k, β k ^ m k := by
    intro m' hm'
    have hm'_sum : ∑ k, m' k = n := (Finset.mem_piAntidiag.mp hm').1
    have hnat : (Nat.multinomial Finset.univ m' : ℝ) * ∏ k, (m k : ℝ) ^ m' k ≤
        (Nat.multinomial Finset.univ m : ℝ) * ∏ k, (m k : ℝ) ^ m k := by
      exact_mod_cast B3Block.C07.multinomial_prob_le m m' hm_sum hm'_sum
    have hrew : ∀ (f : Fin (H + 1) → ℕ), ∑ k, f k = n →
        ∏ k, β k ^ f k = (∏ k, (m k : ℝ) ^ f k) / (n : ℝ) ^ n := by
      intro f hf
      simp only [β, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hf]
    rw [hrew m' hm'_sum, hrew m hm_sum, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnat (pow_nonneg hn_pos.le n)
  have hsum_le := Finset.sum_le_card_nsmul (Finset.piAntidiag Finset.univ n)
    (fun m' => (Nat.multinomial Finset.univ m' : ℝ) * ∏ k, β k ^ m' k)
    ((Nat.multinomial Finset.univ m : ℝ) * ∏ k, β k ^ m k) hle_P
  rw [hsum_P, nsmul_eq_mul] at hsum_le
  exact hsum_le
