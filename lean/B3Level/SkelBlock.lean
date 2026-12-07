import B3Level.Statements

/-! # Skeleton, part 1: a block gives the majorant statement `MajStmt` -/

set_option linter.style.longLine false

open Finset

namespace B3Level

open B3Block

theorem digitF_nonneg (t : ℝ) : 0 ≤ digitF t := abs_nonneg _

/-- The majorant. -/
theorem maj_pointwise (A : AllItems) (H K N M : ℕ) (μ : (Fin K → ℤ) → ℝ) (p : ℝ) (hB : IsBlock digitF H K μ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hM : M * K ≤ N) (α : ℝ) :
    ‖Omega3.fg 3 g3 N α‖ ^ p ≤ blockP H K (flat p μ) N M α := by
  obtain ⟨hL, hmaj⟩ := A.B02 H K μ p hB hp0 hp1
  set x : Fin M → Fin K → ℝ := fun m i => 2 * Real.pi * (palCoeff N (N - M * K + m * K + i) : ℝ) * α with hx
  have h1 := A.G03 A.G01 A.G02 K M N α hM
  have h2 : blockP H K (flat p μ) N M α = ∏ m, ∑ v ∈ box H K, flat p μ v * Real.cos (∑ j, (v j : ℝ) * x m j) := by
    rw [A.B04 H K M (flat p μ) hL x]
    unfold blockP
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 2
    unfold carryW
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx]; ring
  have hnn : ∀ m : Fin M, 0 ≤ ∏ i : Fin K, digitF (x m i) := fun m => Finset.prod_nonneg fun i _ => digitF_nonneg _
  calc ‖Omega3.fg 3 g3 N α‖ ^ p ≤ (∏ m : Fin M, ∏ i : Fin K, digitF (x m i)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
    _ = ∏ m : Fin M, (∏ i : Fin K, digitF (x m i)) ^ p := (Real.finsetProd_rpow _ _ (fun m _ => hnn m) _).symm
    _ ≤ ∏ m, ∑ v ∈ box H K, flat p μ v * Real.cos (∑ j, (v j : ℝ) * x m j) :=
        Finset.prod_le_prod₀ (fun m _ => Real.rpow_nonneg (hnn m) _) (fun m _ => hmaj (x m))
    _ = _ := h2.symm

/-- **The block gives the majorant.** -/
theorem maj_of_block (A : AllItems) (H K : ℕ) (ρ ψ : ℝ) (hK : 1 ≤ K) (hψ0 : 0 < ψ) (hψ : ψ < ρ)
    (hB : BlockHyp H K ρ) : ∃ p C : ℝ, 0 < p ∧ p < 1 ∧ 0 ≤ C ∧ MajStmt H p ψ C := by
  obtain ⟨μ, hμ, hν⟩ := hB
  have hτ := A.B01 H K μ hμ
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨p, hp0, hp1, hp⟩ := A.B08 (μ 0) (K * (ρ - ψ)) hτ (by have := sub_pos.2 hψ; positivity)
  refine ⟨p, (3 : ℝ) ^ (ψ * (K : ℝ)), hp0, hp1, by positivity, fun N => ?_⟩
  set M := N / K with hM
  have hMK : M * K ≤ N := Nat.div_mul_le_self N K
  have hL := (A.B02 H K μ p hμ hp0 hp1.le).1
  refine ⟨blockP H K (flat p μ) N M, fun α => maj_pointwise A H K N M μ p hμ hp0 hp1.le hMK α, ?_⟩
  intro Qs β Td hQ hTd hw
  refine (A.B07 A.B05 A.B06 H K N M (flat p μ) hMK hL Qs β Td hQ hTd hw).trans ?_
  have hbase : 0 ≤ 1 + (1 - p) / μ 0 := by
    have : 0 ≤ (1 - p) / μ 0 := div_nonneg (by linarith) hτ.le
    linarith
  have hdiag : carryNu H K (flat p μ) N M ≤ (3 : ℝ) ^ (ψ * (K : ℝ)) * (3 : ℝ) ^ (-ψ * (N : ℝ)) := by
    calc carryNu H K (flat p μ) N M ≤ (1 + (1 - p) / μ 0) ^ M * carryNu H K μ N M :=
          A.B03 H K μ p hμ.nonneg hτ hp0.le hp1.le N M
      _ ≤ (1 + (1 - p) / μ 0) ^ M * (3 : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (hν N M hMK) (pow_nonneg hbase _)
      _ ≤ ((3 : ℝ) ^ (K * (ρ - ψ))) ^ M * (3 : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase hp M) (by positivity)
      _ = (3 : ℝ) ^ (-ψ * ((K : ℝ) * (M : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ _ := A.B09 K N ψ hK hψ0.le
  have := mul_le_mul_of_nonneg_left hdiag (show 0 ≤ ∑ q ∈ Qs, (q : ℝ) from Finset.sum_nonneg fun q _ => by positivity)
  linarith

end B3Level
