import B3Block.Statements

namespace B3Block.N08
open B3Block Finset

end B3Block.N08

theorem B3Block.itemN08 : B3Block.ItemN08 := by
  intro hN06 hPP n b tT lr C hb hn hC htT hlog x
  let κ : Fin n → ℕ := fun _ => b
  let K : ℕ := ∑ _i : Fin n, b
  have hK_eq : K = n * b := by
    simp [K]
  have hK_ge : 2 ≤ K := by
    rw [hK_eq]
    nlinarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (by omega : 0 < K)
  have hK_sub_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
    linarith
  have hK_cast : (K : ℝ) = (n : ℝ) * (b : ℝ) := by
    exact_mod_cast hK_eq
  have hfact_pos : (0 : ℝ) < (K.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos K
  let Z : Equiv.Perm (Fin K) → ℝ := fun σ =>
    B3Block.prodT κ (fun _ => tT) (x ∘ σ)
  have hZ_pos : ∀ σ, 0 < Z σ := by
    intro σ
    dsimp [Z, B3Block.prodT]
    exact Finset.prod_pos fun i _ => htT _
  have hperm_pos : 0 < B3Block.permAvg (B3Block.prodT κ (fun _ => tT)) x := by
    unfold B3Block.permAvg
    refine Finset.sum_pos (fun σ _ => mul_pos (inv_pos.mpr hfact_pos) (hZ_pos σ))
      Finset.univ_nonempty
  refine ⟨hperm_pos, ?_⟩
  have hjensen := hN06 (Equiv.Perm (Fin K)) Z hZ_pos
  rw [Fintype.card_perm, Fintype.card_fin] at hjensen
  have hperm_eq : ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ * Z σ =
      B3Block.permAvg (B3Block.prodT κ (fun _ => tT)) x := rfl
  rw [hperm_eq] at hjensen
  let s : Fin K → ℝ := fun k => 1 - Real.cos (x k)
  have hs_nonneg : ∀ k, 0 ≤ s k := fun k => by
    dsimp [s]
    linarith [Real.cos_le_one (x k)]
  have hs_sum : ∑ k : Fin K, s k = B3Block.Sx x := rfl
  have hlog_σ : ∀ σ : Equiv.Perm (Fin K),
      (∑ k : Fin K, lr (x k)) -
        C * ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
          s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩)) ≤
        Real.log (Z σ) := by
    intro σ
    have hZ_log : Real.log (Z σ) =
        ∑ i : Fin n, Real.log (tT (B3Block.restr κ (x ∘ σ) i)) := by
      dsimp [Z, B3Block.prodT]
      exact Real.log_prod (fun i _ => (htT _).ne')
    rw [hZ_log]
    have hsum_le : ∑ i : Fin n, (∑ j : Fin b, lr (B3Block.restr κ (x ∘ σ) i j) -
        C * ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
          (1 - Real.cos (B3Block.restr κ (x ∘ σ) i q.1)) *
            (1 - Real.cos (B3Block.restr κ (x ∘ σ) i q.2))) ≤
        ∑ i : Fin n, Real.log (tT (B3Block.restr κ (x ∘ σ) i)) :=
      Finset.sum_le_sum fun i _ => hlog (B3Block.restr κ (x ∘ σ) i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
    have hmain_eq : ∑ i : Fin n, ∑ j : Fin b, lr (B3Block.restr κ (x ∘ σ) i j) =
        ∑ k : Fin K, lr (x k) := by
      have h1 : ∑ i : Fin n, ∑ j : Fin b, lr (B3Block.restr κ (x ∘ σ) i j) =
          ∑ p : Σ i : Fin n, Fin (κ i), lr (x (σ (finSigmaFinEquiv p))) := by
        symm
        exact Fintype.sum_sigma (fun p : Σ i : Fin n, Fin (κ i) => lr (x (σ (finSigmaFinEquiv p))))
      have h2 : ∑ p : Σ i : Fin n, Fin (κ i), lr (x (σ (finSigmaFinEquiv p))) =
          ∑ k : Fin K, lr (x (σ k)) :=
        Equiv.sum_comp finSigmaFinEquiv (fun k : Fin K => lr (x (σ k)))
      have h3 : ∑ k : Fin K, lr (x (σ k)) = ∑ k : Fin K, lr (x k) :=
        Equiv.sum_comp σ (fun k : Fin K => lr (x k))
      rw [h1, h2, h3]
    have herr_eq : ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
          (1 - Real.cos (B3Block.restr κ (x ∘ σ) i q.1)) *
            (1 - Real.cos (B3Block.restr κ (x ∘ σ) i q.2)) =
        ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
          s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩)) := rfl
    rw [hmain_eq, herr_eq] at hsum_le
    exact hsum_le
  have havg_le : ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
      ((∑ k : Fin K, lr (x k)) -
        C * ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
          s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩))) ≤
      ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ * Real.log (Z σ) := by
    refine Finset.sum_le_sum fun σ _ => ?_
    exact mul_le_mul_of_nonneg_left (hlog_σ σ) (inv_nonneg.mpr hfact_pos.le)
  have havg_split : ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
      ((∑ k : Fin K, lr (x k)) -
        C * ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
          s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩))) =
      (∑ k : Fin K, lr (x k)) -
        C * ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
          ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
            (s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩))) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hfact_pos.ne', one_mul]
    · calc ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
              (C * ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
                s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩)))
          = C * ∑ σ : Equiv.Perm (Fin K), ∑ i : Fin n,
              ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
                ((K.factorial : ℝ))⁻¹ *
                  (s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩))) := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun q _ => ?_
              ring
        _ = C * ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin K),
              ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
                ((K.factorial : ℝ))⁻¹ *
                  (s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩))) := by
              rw [Finset.sum_comm]
        _ = C * ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
              ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
                (s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩))) := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have herr_bound : ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
      ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
        (s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩))) ≤
      ((b : ℝ) - 1) / ((n : ℝ) * (b : ℝ) - 1) * B3Block.Sx x ^ 2 := by
    have htriple : ∀ (i : Fin n) (q : Fin b × Fin b),
        q ∈ (Finset.univ : Finset (Fin b)).offDiag →
        ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
          (s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩))) ≤
        B3Block.Sx x ^ 2 / ((K : ℝ) * ((K : ℝ) - 1)) := by
      intro i q hq
      have hq_ne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
      have hp_ne : finSigmaFinEquiv (⟨i, q.1⟩ : Σ i : Fin n, Fin (κ i)) ≠
          finSigmaFinEquiv (⟨i, q.2⟩ : Σ i : Fin n, Fin (κ i)) := by
        intro heq
        have hinj := finSigmaFinEquiv.injective heq
        have hqeq : q.1 = q.2 := eq_of_heq (Sigma.ext_iff.mp hinj).2
        exact hq_ne hqeq
      simpa [hs_sum] using hPP K s _ _ hp_ne hs_nonneg
    calc ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
          ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
            (s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩)))
        ≤ ∑ i : Fin n, ∑ _q ∈ (Finset.univ : Finset (Fin b)).offDiag,
            B3Block.Sx x ^ 2 / ((K : ℝ) * ((K : ℝ) - 1)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Finset.sum_le_sum fun q hq => htriple i q hq
      _ = (n : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * (B3Block.Sx x ^ 2 / ((K : ℝ) * ((K : ℝ) - 1))) := by
              have hcard_off : ((Finset.univ : Finset (Fin b)).offDiag.card : ℝ) =
                  (b : ℝ) * ((b : ℝ) - 1) := by
                rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
                have hle : b ≤ b * b := Nat.le_mul_self b
                rw [Nat.cast_sub hle]
                push_cast
                ring
              simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_off, Finset.card_univ,
                Fintype.card_fin]
              ring
      _ = ((b : ℝ) - 1) / ((n : ℝ) * (b : ℝ) - 1) * B3Block.Sx x ^ 2 := by
              rw [← hK_cast]
              field_simp [hK_pos.ne', hK_sub_pos.ne']
              rw [hK_cast]
              ring
  have hC_bound : C * ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
      ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
        (s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩))) ≤
      C * ((b : ℝ) - 1) / ((n : ℝ) * (b : ℝ) - 1) * B3Block.Sx x ^ 2 := by
    calc C * ∑ i : Fin n, ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag,
          ∑ σ : Equiv.Perm (Fin K), ((K.factorial : ℝ))⁻¹ *
            (s (σ (finSigmaFinEquiv ⟨i, q.1⟩)) * s (σ (finSigmaFinEquiv ⟨i, q.2⟩)))
        ≤ C * (((b : ℝ) - 1) / ((n : ℝ) * (b : ℝ) - 1) * B3Block.Sx x ^ 2) :=
              mul_le_mul_of_nonneg_left herr_bound hC
      _ = C * ((b : ℝ) - 1) / ((n : ℝ) * (b : ℝ) - 1) * B3Block.Sx x ^ 2 := by ring
  rw [havg_split] at havg_le
  linarith
