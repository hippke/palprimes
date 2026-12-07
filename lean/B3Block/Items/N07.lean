import B3Block.Statements

namespace B3Block.N07
open B3Block Finset

end B3Block.N07

theorem B3Block.itemN07 : B3Block.ItemN07 := by
  intro hT13 n s p q hpq hs
  have hn2 : 2 ≤ n := by
    have hp := p.isLt
    have hq := q.isLt
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    omega
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  let Φ : Fin n → Fin n → ℝ := fun p' q' =>
    ∑ σ : Equiv.Perm (Fin n), s (σ p') * s (σ q')
  have hΦ_eq : ∀ p' q' : Fin n, p' ≠ q' → Φ p' q' = Φ p q := by
    intro p' q' hp'q'
    obtain ⟨τ, hτp, hτq⟩ := hT13 n p q p' q' hpq hp'q'
    dsimp [Φ]
    rw [← hτp, ← hτq]
    have hcomp := Equiv.sum_comp (Equiv.mulRight τ)
      (fun σ : Equiv.Perm (Fin n) => s (σ p) * s (σ q))
    simpa [Equiv.Perm.mul_apply] using hcomp
  have hcard_off : ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have hle : n ≤ n * n := Nat.le_mul_self n
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hsum_off : ((n : ℝ) * ((n : ℝ) - 1)) * Φ p q =
      ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, Φ x.1 x.2 := by
    have hcongr : ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, Φ x.1 x.2 =
        ∑ _x ∈ (Finset.univ : Finset (Fin n)).offDiag, Φ p q := by
      refine Finset.sum_congr rfl fun x hx => ?_
      exact hΦ_eq x.1 x.2 (Finset.mem_offDiag.mp hx).2.2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_off]
  have hsum_le : ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, Φ x.1 x.2 ≤
      (n.factorial : ℝ) * (∑ j, s j) ^ 2 := by
    calc ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, Φ x.1 x.2
        = ∑ σ : Equiv.Perm (Fin n),
            ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, s (σ x.1) * s (σ x.2) := by
              dsimp [Φ]
              exact Finset.sum_comm
      _ ≤ ∑ σ : Equiv.Perm (Fin n),
            ∑ x : Fin n × Fin n, s (σ x.1) * s (σ x.2) := by
              refine Finset.sum_le_sum fun σ _ => ?_
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
              intro x _ _
              exact mul_nonneg (hs _) (hs _)
      _ = ∑ σ : Equiv.Perm (Fin n), (∑ j, s j) ^ 2 := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Fintype.sum_prod_type]
              have hcomp : ∑ j : Fin n, s (σ j) = ∑ j : Fin n, s j :=
                Equiv.sum_comp σ s
              have hprod : (∑ p' : Fin n, ∑ q' : Fin n, s (σ p') * s (σ q')) =
                  (∑ p' : Fin n, s (σ p')) * (∑ q' : Fin n, s (σ q')) := by
                rw [Finset.sum_mul_sum]
              rw [hprod, hcomp, sq]
      _ = (n.factorial : ℝ) * (∑ j, s j) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                nsmul_eq_mul]
  have hmain : Φ p q * ((n : ℝ) * ((n : ℝ) - 1)) ≤ (∑ j, s j) ^ 2 * (n.factorial : ℝ) := by
    linarith
  have hlhs : ∑ σ : Equiv.Perm (Fin n), ((n.factorial : ℝ))⁻¹ * (s (σ p) * s (σ q)) =
      Φ p q / (n.factorial : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hlhs, div_le_div_iff₀ hfact_pos hden_pos]
  exact hmain
