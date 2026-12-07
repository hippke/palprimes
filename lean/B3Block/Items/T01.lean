import B3Block.Statements

namespace B3Block.T01
open B3Block Finset

end B3Block.T01

theorem B3Block.itemT01 : B3Block.ItemT01 := by
  intro H n m hm
  unfold B3Block.types at hm
  rw [Finset.mem_piAntidiag] at hm
  let d : Fin (H + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm m
  have hd_coe : (d : Fin (H + 1) → ℕ) = m := rfl
  have hd_sum : d.sum (fun _ c => c) = n := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hm.1
  have h1 : ((∑ k : Fin (H + 1), (MvPolynomial.X k : MvPolynomial (Fin (H + 1)) ℕ)) ^ n).coeff d =
      Nat.multinomial Finset.univ m := by
    rw [MvPolynomial.coeff_sum_X_pow_of_fintype, ite_eq_left hd_sum,
      Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ d.support)]
    rfl
  have h2 : ((∑ k : Fin (H + 1), (MvPolynomial.X k : MvPolynomial (Fin (H + 1)) ℕ)) ^ n).coeff d =
      (B3Block.cls n m).card := by
    have hpow : (∑ k : Fin (H + 1), (MvPolynomial.X k : MvPolynomial (Fin (H + 1)) ℕ)) ^ n =
        ∏ _j : Fin n, ∑ k : Fin (H + 1), (MvPolynomial.X k : MvPolynomial (Fin (H + 1)) ℕ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, Fintype.prod_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ ζ : Fin n → Fin (H + 1),
        (∏ j : Fin n, (MvPolynomial.X (ζ j) : MvPolynomial (Fin (H + 1)) ℕ)).coeff d =
          if ζ ∈ B3Block.cls n m then 1 else 0 := by
      intro ζ
      rw [Finset.prod_comp (fun k => (MvPolynomial.X k : MvPolynomial (Fin (H + 1)) ℕ)) ζ,
        MvPolynomial.coeff_prod_X_pow]
      congr 1
      rw [propext_iff]
      simp only [B3Block.cls, Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.ext_iff,
        Finsupp.indicator_apply, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h k
        specialize h k
        rw [hd_coe] at h
        split_ifs at h with hk
        · exact h.symm
        · have hempty : (Finset.univ.filter fun j : Fin n => ζ j = k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j _ hjk
            exact hk ⟨j, hjk⟩
          rw [hempty, Finset.card_empty, h]
      · intro h k
        rw [hd_coe, ← h k]
        split_ifs with hk
        · rfl
        · have hempty : (Finset.univ.filter fun j : Fin n => ζ j = k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j _ hjk
            exact hk ⟨j, hjk⟩
          rw [hempty, Finset.card_empty]
    simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
    simp [B3Block.cls]
  exact h2.symm.trans h1
