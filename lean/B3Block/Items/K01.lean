import B3Block.Statements

namespace B3Block.K01
open B3Block Finset

end B3Block.K01

theorem B3Block.itemK01 : B3Block.ItemK01 := by
  intro K hK
  set k := K.sqrt
  have hk_pos : 0 < k := Nat.sqrt_pos.mpr hK
  set R := K / k
  set ρ := K % k
  have hk_sq : k * k ≤ K := Nat.sqrt_le K
  have hk_add : K ≤ k * k + k + k := Nat.sqrt_le_add K
  have hdiv_mod : k * R + ρ = K := Nat.div_add_mod K k
  have hk_le_R : k ≤ R := (Nat.le_div_iff_mul_le hk_pos).mpr hk_sq
  have hR_le : R ≤ k + 2 := by
    have hlt : K < (k + 3) * k := by
      have : k * k + k + k < (k + 3) * k := by nlinarith
      omega
    have hdiv_lt : R < k + 3 := (Nat.div_lt_iff_lt_mul hk_pos).mpr hlt
    omega
  have hρ_lt : ρ < k := Nat.mod_lt K hk_pos
  have hρ_le_R : ρ ≤ R := by omega
  let κ : Fin R → ℕ := fun i => if (i : ℕ) < ρ then k + 1 else k
  refine ⟨R, κ, ?_, ?_, ?_, hR_le⟩
  · have hsum_κ : ∑ i : Fin R, κ i =
        ∑ i ∈ Finset.range R, (k + if i < ρ then 1 else 0) := by
      calc ∑ i : Fin R, κ i
          = ∑ i : Fin R, (k + if (i : ℕ) < ρ then 1 else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp [κ]
              split_ifs <;> omega
        _ = ∑ i ∈ Finset.range R, (k + if i < ρ then 1 else 0) :=
              Fin.sum_univ_eq_sum_range (fun i => k + if i < ρ then 1 else 0) R
    rw [hsum_κ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsum_ite : ∑ i ∈ Finset.range R, (if i < ρ then 1 else 0) = ρ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : (Finset.range R).filter (· < ρ) = Finset.range ρ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.card_range]
    rw [hsum_ite]
    nlinarith
  · intro i
    dsimp [κ]
    split_ifs <;> omega
  · nlinarith
