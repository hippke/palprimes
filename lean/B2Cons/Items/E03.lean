import B2Cons.Statements

open Finset

namespace B2Cons.E03

lemma key_term {ι : Type} [Fintype ι] (v : ι → ℕ) (q : ℕ) (hq : 0 < q) (t : ι) :
    ∑ h ∈ range q, Palprimes.ee ((v t : ℝ) * ((h : ℝ) / q)) = if q ∣ v t then (q : ℂ) else 0 := by
  have hterm : ∀ h : ℕ, Palprimes.ee ((v t : ℝ) * ((h : ℝ) / q))
      = Palprimes.ee ((((v t : ℕ) : ℤ) : ℝ) * (h : ℝ) / q) := by
    intro h
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun h _ => hterm h), Palprimes.sum_ee_root q hq (v t : ℤ)]
  by_cases h : q ∣ v t
  · rw [ite_eq_left (Int.natCast_dvd_natCast.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (Int.natCast_dvd_natCast.mp h')), ite_eq_right h]

lemma sum_expS_eq {ι : Type} [Fintype ι] (v : ι → ℕ) (q : ℕ) (hq : 0 < q) :
    ∑ h ∈ range q, expS v ((h : ℝ) / q) = (q : ℂ) * ((univ.filter fun t => q ∣ v t).card : ℂ) := by
  unfold expS
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun t _ => key_term v q hq t)]
  have hb : ∀ t : ι, (if q ∣ v t then (q : ℂ) else 0) = (q : ℂ) * (if q ∣ v t then 1 else 0) := by
    intro t
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun t _ => hb t), ← Finset.mul_sum, Finset.sum_boole]

end B2Cons.E03

theorem B2Cons.itemE03 : B2Cons.ItemE03 := by
  intro ι _ v q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq' : (q : ℝ) ≠ 0 := ne_of_gt hq0
  have hsum := B2Cons.E03.sum_expS_eq v q hq
  have h1 : ‖∑ h ∈ range q, expS v ((h : ℝ) / q)‖ ≤ ∑ h ∈ range q, ‖expS v ((h : ℝ) / q)‖ :=
    norm_sum_le _ _
  rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h1
  calc ((univ.filter fun t => q ∣ v t).card : ℝ)
      = (q : ℝ)⁻¹ * ((q : ℝ) * ((univ.filter fun t => q ∣ v t).card : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hq', one_mul]
    _ ≤ (q : ℝ)⁻¹ * ∑ h ∈ range q, ‖expS v ((h : ℝ) / q)‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
