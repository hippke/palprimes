import B2Cons.Statements

open Finset

namespace B2Cons.E02

/-- The number of indices whose value is divisible by both `r` and `q`. -/
def cc {ι : Type} [Fintype ι] (v : ι → ℕ) (r q : ℕ) : ℕ :=
  (univ.filter fun t => r ∣ v t ∧ q ∣ v t).card

/-- The part of the exponential sum over `h ∈ [1, q)`, with `r ∈ {1, 3}` fixed. -/
noncomputable def Ecx {ι : Type} [Fintype ι] (v : ι → ℕ) (r q : ℕ) : ℂ :=
  ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 q, expS v ((h1 : ℝ) / r + (h2 : ℝ) / q)

/-- The same with norms. -/
noncomputable def Enm {ι : Type} [Fintype ι] (v : ι → ℕ) (r q : ℕ) : ℝ :=
  ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 q, ‖expS v ((h1 : ℝ) / r + (h2 : ℝ) / q)‖

lemma Ecx_norm_le {ι : Type} [Fintype ι] (v : ι → ℕ) (r q : ℕ) : ‖Ecx v r q‖ ≤ Enm v r q :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun h1 _ => norm_sum_le _ _)

lemma sum_ee_nat (a q : ℕ) (hq : 0 < q) :
    ∑ h ∈ range q, Palprimes.ee ((a : ℝ) * ((h : ℝ) / q)) = if q ∣ a then (q : ℂ) else 0 := by
  have hterm : ∀ h : ℕ, Palprimes.ee ((a : ℝ) * ((h : ℝ) / q))
      = Palprimes.ee ((((a : ℕ) : ℤ) : ℝ) * (h : ℝ) / q) := by
    intro h
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun h _ => hterm h), Palprimes.sum_ee_root q hq (a : ℤ)]
  by_cases h : q ∣ a
  · rw [ite_eq_left (Int.natCast_dvd_natCast.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (Int.natCast_dvd_natCast.mp h')), ite_eq_right h]

lemma ee_add_mul (a x y : ℝ) :
    Palprimes.ee (a * (x + y)) = Palprimes.ee (a * x) * Palprimes.ee (a * y) := by
  unfold Palprimes.ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Orthogonality over the pairs `(h1 / r, h2 / q)`: the count of `v` divisible by `r` and `q`. -/
lemma pair {ι : Type} [Fintype ι] (v : ι → ℕ) (r q : ℕ) (hr : 0 < r) (hq : 0 < q) :
    ∑ h1 ∈ range r, ∑ h2 ∈ range q, expS v ((h1 : ℝ) / r + (h2 : ℝ) / q)
      = ((r : ℂ) * (q : ℂ)) * (cc v r q : ℂ) := by
  have step : ∀ h1 h2 : ℕ, expS v ((h1 : ℝ) / r + (h2 : ℝ) / q)
      = ∑ t, Palprimes.ee ((v t : ℝ) * ((h1 : ℝ) / r))
          * Palprimes.ee ((v t : ℝ) * ((h2 : ℝ) / q)) := by
    intro h1 h2
    unfold expS
    apply Finset.sum_congr rfl
    intro t _
    rw [← ee_add_mul]
  have fac : ∀ t : ι,
      ∑ h1 ∈ range r, ∑ h2 ∈ range q, Palprimes.ee ((v t : ℝ) * ((h1 : ℝ) / r))
          * Palprimes.ee ((v t : ℝ) * ((h2 : ℝ) / q))
        = (∑ h1 ∈ range r, Palprimes.ee ((v t : ℝ) * ((h1 : ℝ) / r)))
          * (∑ h2 ∈ range q, Palprimes.ee ((v t : ℝ) * ((h2 : ℝ) / q))) := by
    intro t
    rw [Finset.sum_mul_sum]
  have per : ∀ t : ι,
      (∑ h1 ∈ range r, Palprimes.ee ((v t : ℝ) * ((h1 : ℝ) / r)))
          * (∑ h2 ∈ range q, Palprimes.ee ((v t : ℝ) * ((h2 : ℝ) / q)))
        = if r ∣ v t ∧ q ∣ v t then ((r : ℂ) * (q : ℂ)) else 0 := by
    intro t
    rw [sum_ee_nat (v t) r hr, sum_ee_nat (v t) q hq]
    by_cases h1 : r ∣ v t <;> by_cases h2 : q ∣ v t <;> simp [h1, h2]
  simp only [step]
  rw [Finset.sum_congr rfl (fun h1 _ => Finset.sum_comm), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun t _ => fac t), Finset.sum_congr rfl (fun t _ => per t)]
  unfold cc
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h1 : r ∣ v t ∧ q ∣ v t <;> simp [h1]

/-- Splitting off `h2 = 0` in the sum over `h2 ∈ [0, q)`. -/
lemma rec_id {ι : Type} [Fintype ι] (v : ι → ℕ) (r q : ℕ) (hr : 0 < r) (hq : 0 < q) :
    ((r : ℂ) * (q : ℂ)) * (cc v r q : ℂ) = (r : ℂ) * (cc v r 1 : ℂ) + Ecx v r q := by
  have hsplit : ∀ h1 : ℕ, ∑ h2 ∈ range q, expS v ((h1 : ℝ) / r + (h2 : ℝ) / q)
      = expS v ((h1 : ℝ) / r) + ∑ h2 ∈ Ico 1 q, expS v ((h1 : ℝ) / r + (h2 : ℝ) / q) := by
    intro h1
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq]
    simp
  have P1 := pair v r 1 hr one_pos
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, add_zero, Nat.cast_one, div_one,
    mul_one] at P1
  rw [← pair v r q hr hq, Finset.sum_congr rfl (fun h1 _ => hsplit h1), Finset.sum_add_distrib, P1]
  rfl

/-- The count splits: `cnt v q + #{3 ∣ v, q ∣ v} = #{q ∣ v}`. -/
lemma cnt_split {ι : Type} [Fintype ι] (v : ι → ℕ) (q : ℕ) :
    cnt v q + cc v 3 q = cc v 1 q := by
  unfold cnt cc
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h1 : q ∣ v t <;> by_cases h2 : 3 ∣ v t <;> simp [h1, h2]

lemma cnt_C {ι : Type} [Fintype ι] (v : ι → ℕ) (q : ℕ) :
    (cnt v q : ℂ) = (cc v 1 q : ℂ) - (cc v 3 q : ℂ) := by
  have h : ((cnt v q + cc v 3 q : ℕ) : ℂ) = ((cc v 1 q : ℕ) : ℂ) := by
    rw [cnt_split]
  push_cast at h
  linear_combination h

end B2Cons.E02

theorem B2Cons.itemE02 : B2Cons.ItemE02 := by
  intro ι _ v q hq _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hr1 := B2Cons.E02.rec_id v 1 q one_pos hq
  have hr3 := B2Cons.E02.rec_id v 3 q (by norm_num) hq
  push_cast at hr3
  simp only [Nat.cast_one, one_mul, mul_one] at hr1
  have hA : (cnt v q : ℂ) - (cnt v 1 : ℂ) / q = B2Cons.E02.Ecx v 1 q / q - B2Cons.E02.Ecx v 3 q / (3 * q) := by
    rw [B2Cons.E02.cnt_C v q, B2Cons.E02.cnt_C v 1]
    field_simp
    linear_combination (3 : ℂ) * hr1 - hr3
  have hbound : ‖B2Cons.E02.Ecx v 1 q / q - B2Cons.E02.Ecx v 3 q / (3 * q)‖
      ≤ (q : ℝ)⁻¹ * (B2Cons.E02.Enm v 1 q + B2Cons.E02.Enm v 3 q) := by
    have h1 : ‖B2Cons.E02.Ecx v 1 q / q‖ ≤ (q : ℝ)⁻¹ * B2Cons.E02.Enm v 1 q := by
      rw [norm_div, Complex.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (B2Cons.E02.Ecx_norm_le v 1 q) (by positivity)
    have h3 : ‖B2Cons.E02.Ecx v 3 q / (3 * q)‖ ≤ (q : ℝ)⁻¹ * B2Cons.E02.Enm v 3 q := by
      have h3n : ‖((3 : ℂ) * (q : ℂ))‖ = 3 * (q : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        norm_num
      rw [norm_div, h3n]
      calc ‖B2Cons.E02.Ecx v 3 q‖ / (3 * (q : ℝ)) ≤ ‖B2Cons.E02.Ecx v 3 q‖ / q :=
            div_le_div_of_nonneg_left (norm_nonneg _) hq0 (by linarith)
        _ = (q : ℝ)⁻¹ * ‖B2Cons.E02.Ecx v 3 q‖ := div_eq_inv_mul _ _
        _ ≤ (q : ℝ)⁻¹ * B2Cons.E02.Enm v 3 q :=
            mul_le_mul_of_nonneg_left (B2Cons.E02.Ecx_norm_le v 3 q) (by positivity)
    calc ‖B2Cons.E02.Ecx v 1 q / q - B2Cons.E02.Ecx v 3 q / (3 * q)‖
        ≤ ‖B2Cons.E02.Ecx v 1 q / q‖ + ‖B2Cons.E02.Ecx v 3 q / (3 * q)‖ := norm_sub_le _ _
      _ ≤ (q : ℝ)⁻¹ * B2Cons.E02.Enm v 1 q + (q : ℝ)⁻¹ * B2Cons.E02.Enm v 3 q := add_le_add h1 h3
      _ = (q : ℝ)⁻¹ * (B2Cons.E02.Enm v 1 q + B2Cons.E02.Enm v 3 q) := by ring
  have habs : |(cnt v q : ℝ) - (cnt v 1 : ℝ) / q| = ‖(((cnt v q : ℝ) - (cnt v 1 : ℝ) / q : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hC : (((cnt v q : ℝ) - (cnt v 1 : ℝ) / q : ℝ) : ℂ)
      = B2Cons.E02.Ecx v 1 q / q - B2Cons.E02.Ecx v 3 q / (3 * q) := by
    push_cast
    exact hA
  rw [habs, hC, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3)]
  exact hbound
