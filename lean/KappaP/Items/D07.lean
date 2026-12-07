import KappaP.Statements

namespace KappaP.D07
open Finset

/-- Replacing the digit `t i₀` by `w` changes the weight of a digit vector by the ratio of two digit weights. -/
theorem prod_swap_D07 {j : ℕ} (g : ℕ → ℕ → ℝ) (i₀ : Fin j) (t : Fin j → ℕ) (w : ℕ) :
    (∏ i : Fin j, g i (t i)) * g i₀ w =
      (∏ i : Fin j, g i (Function.update t i₀ w i)) * g i₀ (t i₀) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin j => g i (t i)) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin j => g i (Function.update t i₀ w i)) (Finset.mem_univ i₀)]
  have h : ∏ i ∈ Finset.univ.erase i₀, g i (t i) =
      ∏ i ∈ Finset.univ.erase i₀, g i (Function.update t i₀ w i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h, Function.update_self]
  ring

end KappaP.D07

open KappaP KappaP.D07 Finset in
theorem KappaP.itemD07 : KappaP.ItemD07 := by
  unfold KappaP.ItemD07
  intro j B c g i₀ S ρ₀ T hg hT hclosed hρ
  have hpos : ∀ t : Fin j → ℕ, 0 ≤ ∏ i : Fin j, g i (t i) := fun t =>
    Finset.prod_nonneg fun i _ => (hg i.1 i.isLt).1 (t i)
  have hsum : ∑ w ∈ range (B i₀), g i₀ w = 1 := (hg i₀.1 i₀.isLt).2
  -- step 1: the mass of `S` dominates the sum over `T`
  have h1 : ∑ t ∈ T, (if dval j c t ∈ S then ∏ i : Fin j, g i (t i) else 0) ≤
      ∑ n ∈ S, dlaw j B c g n := by
    have hA : ∑ n ∈ S, dlaw j B c g n =
        ∑ t ∈ dbox j B, (if dval j c t ∈ S then ∏ i : Fin j, g i (t i) else 0) := by
      unfold dlaw
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_ite_eq]
    rw [hA]
    refine Finset.sum_le_sum_of_subset_of_nonneg hT fun t _ _ => ?_
    by_cases h : dval j c t ∈ S <;> simp [h, hpos t]
  -- step 2: the sum over `T` is the sum over `T ×ˢ range (B i₀)` with the digit `i₀` varied
  have hσ : ∀ p ∈ T ×ˢ range (B i₀),
      (Function.update p.1 i₀ p.2, p.1 i₀) ∈ T ×ˢ range (B i₀) := by
    rintro ⟨t, w⟩ hp
    rw [Finset.mem_product] at hp ⊢
    obtain ⟨ht, hw⟩ := hp
    refine ⟨hclosed t ht w hw, ?_⟩
    have := Fintype.mem_piFinset.1 (hT ht) i₀
    simpa using this
  have hG : ∑ t ∈ T, (if dval j c t ∈ S then ∏ i : Fin j, g i (t i) else 0) =
      ∑ p ∈ T ×ˢ range (B i₀),
        (if dval j c p.1 ∈ S then (∏ i : Fin j, g i (p.1 i)) * g i₀ p.2 else 0) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : dval j c t ∈ S
    · simp [h, ← Finset.mul_sum, hsum]
    · simp [h]
  have hF : ∑ t ∈ T, (∏ i : Fin j, g i (t i)) *
      ∑ w ∈ range (B i₀), (if dval j c (Function.update t i₀ w) ∈ S then g i₀ w else 0) =
      ∑ p ∈ T ×ˢ range (B i₀), (∏ i : Fin j, g i (p.1 i)) *
        (if dval j c (Function.update p.1 i₀ p.2) ∈ S then g i₀ p.2 else 0) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
  have hsw : ∑ p ∈ T ×ˢ range (B i₀),
        (if dval j c p.1 ∈ S then (∏ i : Fin j, g i (p.1 i)) * g i₀ p.2 else 0) =
      ∑ p ∈ T ×ˢ range (B i₀), (∏ i : Fin j, g i (p.1 i)) *
        (if dval j c (Function.update p.1 i₀ p.2) ∈ S then g i₀ p.2 else 0) := by
    refine Finset.sum_nbij' (fun p => (Function.update p.1 i₀ p.2, p.1 i₀))
      (fun p => (Function.update p.1 i₀ p.2, p.1 i₀)) hσ hσ ?_ ?_ ?_
    · rintro ⟨t, w⟩ _
      simp [Function.update_idem]
    · rintro ⟨t, w⟩ _
      simp [Function.update_idem]
    · rintro ⟨t, w⟩ _
      simp only [Function.update_idem, Function.update_eq_self]
      by_cases h : dval j c t ∈ S
      · simp only [h, ite_true]
        exact prod_swap_D07 g i₀ t w
      · simp [h]
  have h2 : ∑ t ∈ T, (if dval j c t ∈ S then ∏ i : Fin j, g i (t i) else 0) =
      ∑ t ∈ T, (∏ i : Fin j, g i (t i)) *
        ∑ w ∈ range (B i₀), (if dval j c (Function.update t i₀ w) ∈ S then g i₀ w else 0) :=
    hG.trans (hsw.trans hF.symm)
  -- step 3: the hypothesis on each `t ∈ T`, weighted by the nonnegative `∏ g`
  have h3 : ∑ t ∈ T, ρ₀ * (∏ i : Fin j, g i (t i)) ≤
      ∑ t ∈ T, (∏ i : Fin j, g i (t i)) *
        ∑ w ∈ range (B i₀), (if dval j c (Function.update t i₀ w) ∈ S then g i₀ w else 0) := by
    refine Finset.sum_le_sum fun t ht => ?_
    exact le_trans (le_of_eq (mul_comm _ _)) (mul_le_mul_of_nonneg_left (hρ t ht) (hpos t))
  rw [Finset.mul_sum]
  linarith [h1, h2, h3]
