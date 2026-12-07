import B2Cons.Statements
import Palprimes.Level.Level

open Finset

theorem B2Cons.itemE04 : B2Cons.ItemE04 := by
  intro N q hN hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- the count of palindromes divisible by q is at most the count of the orthogonality set
  have hcount : ((B2Level.palSet N).filter fun n => q ∣ n).card ≤
      ((Palprimes.D0 2 N).filter fun d => 1 ∣ Palprimes.palVal 2 N d ∧ q ∣ Palprimes.palVal 2 N d).card := by
    have h1 : Palprimes.countDvd (Palprimes.piStar 2 N) q =
        ((B2Level.palSet N).filter fun n => q ∣ n).card := rfl
    rw [← h1]
    unfold Palprimes.countDvd
    rw [Palprimes.piStar_eq_image 2 N le_rfl, Finset.filter_image]
    refine le_trans Finset.card_image_le (Finset.card_le_card ?_)
    intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1.1, one_dvd _, hd.2⟩
  have hsum := Palprimes.sum_Ssum_pair 2 N 1 q one_pos hq
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, zero_add, Nat.one_mul] at hsum
  -- norm of the orthogonality sum
  have hnorm : (q : ℝ) * ((Palprimes.D0 2 N).filter fun d => 1 ∣ Palprimes.palVal 2 N d ∧ q ∣ Palprimes.palVal 2 N d).card ≤
      ∑ h ∈ range q, ‖Palprimes.Ssum 2 N ((h : ℝ) / q)‖ := by
    have h2 : ‖∑ h ∈ range q, Palprimes.Ssum 2 N ((h : ℝ) / q)‖ =
        (q : ℝ) * ((Palprimes.D0 2 N).filter fun d => 1 ∣ Palprimes.palVal 2 N d ∧ q ∣ Palprimes.palVal 2 N d).card := by
      rw [hsum, norm_mul]
      simp
    calc (q : ℝ) * ((Palprimes.D0 2 N).filter fun d => 1 ∣ Palprimes.palVal 2 N d ∧ q ∣ Palprimes.palVal 2 N d).card
        = ‖∑ h ∈ range q, Palprimes.Ssum 2 N ((h : ℝ) / q)‖ := h2.symm
      _ ≤ ∑ h ∈ range q, ‖Palprimes.Ssum 2 N ((h : ℝ) / q)‖ := norm_sum_le _ _
  -- each term is bounded by the product
  have hterm : ∀ h ∈ range q, ‖Palprimes.Ssum 2 N ((h : ℝ) / q)‖ ≤
      (2 : ℝ) ^ (N + 1) * Palprimes.Fprod 2 N ((h : ℝ) / q) := by
    intro h _
    have := Palprimes.Ssum_le 2 N le_rfl hN ((h : ℝ) / q)
    simpa [Palprimes.Fprod] using this
  have hsumle : ∑ h ∈ range q, ‖Palprimes.Ssum 2 N ((h : ℝ) / q)‖ ≤
      (2 : ℝ) ^ (N + 1) * ∑ h ∈ range q, Palprimes.Fprod 2 N ((h : ℝ) / q) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  -- conclude
  have hcountR : (((B2Level.palSet N).filter fun n => q ∣ n).card : ℝ) ≤
      (((Palprimes.D0 2 N).filter fun d => 1 ∣ Palprimes.palVal 2 N d ∧ q ∣ Palprimes.palVal 2 N d).card : ℝ) := by
    exact_mod_cast hcount
  have hmain : (((B2Level.palSet N).filter fun n => q ∣ n).card : ℝ) * q ≤
      (2 : ℝ) ^ (N + 1) * ∑ h ∈ range q, Palprimes.Fprod 2 N ((h : ℝ) / q) := by
    calc (((B2Level.palSet N).filter fun n => q ∣ n).card : ℝ) * q
        ≤ (((Palprimes.D0 2 N).filter fun d => 1 ∣ Palprimes.palVal 2 N d ∧ q ∣ Palprimes.palVal 2 N d).card : ℝ) * q :=
          mul_le_mul_of_nonneg_right hcountR hqR.le
      _ = (q : ℝ) * ((Palprimes.D0 2 N).filter fun d => 1 ∣ Palprimes.palVal 2 N d ∧ q ∣ Palprimes.palVal 2 N d).card := by
          ring
      _ ≤ _ := hnorm.trans hsumle
  have e : (2 : ℝ) ^ (N + 1) * ((q : ℝ)⁻¹ * ∑ h ∈ range q, Palprimes.Fprod 2 N ((h : ℝ) / q)) =
      ((2 : ℝ) ^ (N + 1) * ∑ h ∈ range q, Palprimes.Fprod 2 N ((h : ℝ) / q)) / q := by
    ring
  rw [e, le_div_iff₀ hqR]
  exact hmain
