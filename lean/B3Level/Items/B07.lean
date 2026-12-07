import B3Level.Statements

namespace B3Level.B07
open B3Level B3Block Finset

end B3Level.B07

theorem B3Level.itemB07 : B3Level.ItemB07 := by
  intro hB05 hB06 H K N M μ hMK hμ Qs β Td hQs hTd0 hTd
  classical
  have h05 : ∀ (q : ℕ) (w : ℤ) (β : ℝ), 1 ≤ q →
      ∑ h ∈ Finset.range q, Real.cos (2 * Real.pi * (w : ℝ) * ((h : ℝ) / q + β)) =
        if (q : ℤ) ∣ w then (q : ℝ) * Real.cos (2 * Real.pi * (w : ℝ) * β) else 0 := hB05
  have h06 : ∀ (H K N M : ℕ) (u : Fin M → Fin K → ℤ), M * K ≤ N →
      (∀ m, u m ∈ B3Block.box H K) → |B3Block.carryW K N M u| ≤ (H : ℤ) * 3 ^ (2 * N + 1) :=
    hB06
  unfold B3Level.blockP B3Block.carryNu
  have hm0 : ∀ u : Fin M → Fin K → ℤ, 0 ≤ ∏ i, μ (u i) := fun u =>
    Finset.prod_nonneg (fun i _ => hμ.nonneg (u i))
  have hmass : ∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K), ∏ i, μ (u i) = 1 := by
    calc ∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K), ∏ i, μ (u i)
        = ∏ _i : Fin M, ∑ j ∈ B3Block.box H K, μ j := (Finset.prod_univ_sum _ _).symm
      _ = 1 := by simp [hμ.mass]
  have hq : ∀ q ∈ Qs,
      ∑ h ∈ Finset.range q, ∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K),
        (∏ i, μ (u i)) * Real.cos (2 * Real.pi * (B3Block.carryW K N M u : ℝ) * ((h : ℝ) / q + β))
      ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K),
        (∏ i, μ (u i)) * (if (q : ℤ) ∣ B3Block.carryW K N M u then (q : ℝ) else 0) := by
    intro q hq'
    have hq1 : 1 ≤ q := hQs q hq'
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro u _
    rw [← Finset.mul_sum, h05 q (B3Block.carryW K N M u) β hq1]
    refine mul_le_mul_of_nonneg_left ?_ (hm0 u)
    split_ifs
    · exact mul_le_of_le_one_right (Nat.cast_nonneg q) (Real.cos_le_one _)
    · exact le_rfl
  have hpt : ∀ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K),
      ∑ q ∈ Qs, (if (q : ℤ) ∣ B3Block.carryW K N M u then (q : ℝ) else 0)
        ≤ (if B3Block.carryW K N M u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0)
          + ((Qs.sup id : ℕ) : ℝ) * Td := by
    intro u hu
    have hWle := h06 H K N M u hMK (fun i => Fintype.mem_piFinset.1 hu i)
    have hSTd : (0 : ℝ) ≤ ((Qs.sup id : ℕ) : ℝ) * Td := mul_nonneg (Nat.cast_nonneg _) hTd0
    by_cases hW : B3Block.carryW K N M u = 0
    · rw [ite_eq_left hW]
      have e : ∑ q ∈ Qs, (if (q : ℤ) ∣ B3Block.carryW K N M u then (q : ℝ) else 0)
          = ∑ q ∈ Qs, (q : ℝ) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [hW]
        simp
      rw [e]
      linarith
    · rw [ite_eq_right hW, zero_add]
      have e1 : ∑ q ∈ Qs, (if (q : ℤ) ∣ B3Block.carryW K N M u then (q : ℝ) else 0)
          = ∑ q ∈ Qs.filter (fun q : ℕ => (q : ℤ) ∣ B3Block.carryW K N M u), (q : ℝ) := by
        rw [Finset.sum_filter]
      rw [e1]
      calc ∑ q ∈ Qs.filter (fun q : ℕ => (q : ℤ) ∣ B3Block.carryW K N M u), (q : ℝ)
          ≤ ∑ q ∈ Qs.filter (fun q : ℕ => (q : ℤ) ∣ B3Block.carryW K N M u),
              ((Qs.sup id : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro q hq'
            have hqS : q ≤ Qs.sup id := Finset.le_sup (f := id) (Finset.mem_filter.1 hq').1
            exact_mod_cast hqS
        _ = ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ B3Block.carryW K N M u)).card : ℝ)
              * ((Qs.sup id : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Td * ((Qs.sup id : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (hTd _ hW hWle) (Nat.cast_nonneg _)
        _ = ((Qs.sup id : ℕ) : ℝ) * Td := mul_comm _ _
  have hA : ∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K),
        (∏ i, μ (u i)) * (if B3Block.carryW K N M u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0)
      = (∑ q ∈ Qs, (q : ℝ)) * ∑ u ∈ (Fintype.piFinset (fun _ : Fin M => B3Block.box H K)).filter
          (fun u => B3Block.carryW K N M u = 0), ∏ i, μ (u i) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> ring
  calc _ ≤ ∑ q ∈ Qs, ∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K),
        (∏ i, μ (u i)) * (if (q : ℤ) ∣ B3Block.carryW K N M u then (q : ℝ) else 0) :=
          Finset.sum_le_sum hq
    _ = ∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K),
        ∑ q ∈ Qs, (∏ i, μ (u i)) * (if (q : ℤ) ∣ B3Block.carryW K N M u then (q : ℝ) else 0) :=
          Finset.sum_comm
    _ = ∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K),
        (∏ i, μ (u i)) * ∑ q ∈ Qs, (if (q : ℤ) ∣ B3Block.carryW K N M u then (q : ℝ) else 0) :=
          Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum])
    _ ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K),
        (∏ i, μ (u i)) * ((if B3Block.carryW K N M u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0)
          + ((Qs.sup id : ℕ) : ℝ) * Td) :=
          Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (hm0 u))
    _ = (∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K),
          (∏ i, μ (u i)) * (if B3Block.carryW K N M u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0))
        + (∑ u ∈ Fintype.piFinset (fun _ : Fin M => B3Block.box H K), ∏ i, μ (u i))
          * (((Qs.sup id : ℕ) : ℝ) * Td) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun u _ => by ring)
    _ = (∑ q ∈ Qs, (q : ℝ)) * ∑ u ∈ (Fintype.piFinset (fun _ : Fin M => B3Block.box H K)).filter
          (fun u => B3Block.carryW K N M u = 0), ∏ i, μ (u i) + ((Qs.sup id : ℕ) : ℝ) * Td := by
          rw [hA, hmass, one_mul]
