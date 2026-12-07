import B3Block.Statements

namespace B3Block.C06
open B3Block Finset

lemma prod_comp_cls {H n : ℕ} {m : Fin (H + 1) → ℕ} {ζ : Fin n → Fin (H + 1)}
    (hζ : ζ ∈ cls n m) (β : Fin (H + 1) → ℝ) :
    ∏ j : Fin n, β (ζ j) = ∏ k : Fin (H + 1), β k ^ m k := by
  simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hζ
  rw [← Finset.prod_fiberwise' Finset.univ ζ β]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_const, hζ k]

lemma rho_nonneg {H : ℕ} (β : Fin (H + 1) → ℝ) (d : ℤ) : 0 ≤ rho β d := by
  unfold rho
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
  split_ifs <;> simp [Real.sqrt_nonneg]

end B3Block.C06

theorem B3Block.itemC06 : B3Block.ItemC06 := by
  intro H n m v _hn _hm
  let β : Fin (H + 1) → ℝ := fun k => (m k : ℝ) / (n : ℝ)
  have hβ : ∀ k, 0 ≤ β k := fun k => by positivity
  let βstar : ℝ := ∏ k : Fin (H + 1), β k ^ m k
  have hβstar : 0 ≤ βstar := Finset.prod_nonneg fun k _ => pow_nonneg (hβ k) _
  change typeMu n m v * clsN n m ^ 2 * βstar ≤ ∏ j : Fin n, rho β (v j)
  by_cases hN : clsN n m = 0
  · have hL : typeMu n m v * clsN n m ^ 2 * βstar = 0 := by
      simp [typeMu, hN]
    rw [hL]
    exact Finset.prod_nonneg fun j _ => B3Block.C06.rho_nonneg β (v j)
  · let S : Finset ((Fin n → Fin (H + 1)) × (Fin n → Fin (H + 1))) :=
      (cls n m ×ˢ cls n m).filter fun q => ∀ j, ((q.1 j : ℕ) : ℤ) - ((q.2 j : ℕ) : ℤ) = v j
    have hL : typeMu n m v * clsN n m ^ 2 * βstar = (S.card : ℝ) * βstar := by
      rw [typeMu, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    rw [hL]
    have hsumS : (S.card : ℝ) * βstar =
        ∑ q ∈ S, ∏ j : Fin n, Real.sqrt (β (q.1 j) * β (q.2 j)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' : q.1 ∈ cls n m ∧ q.2 ∈ cls n m :=
        Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have h1 : ∏ j : Fin n, β (q.1 j) = βstar := B3Block.C06.prod_comp_cls hq'.1 β
      have h2 : ∏ j : Fin n, β (q.2 j) = βstar := B3Block.C06.prod_comp_cls hq'.2 β
      calc
        βstar = Real.sqrt (βstar * βstar) := (Real.sqrt_mul_self hβstar).symm
        _ = Real.sqrt ((∏ j : Fin n, β (q.1 j)) * ∏ j : Fin n, β (q.2 j)) := by rw [h1, h2]
        _ = Real.sqrt (∏ j : Fin n, β (q.1 j) * β (q.2 j)) := by rw [Finset.prod_mul_distrib]
        _ = ∏ j : Fin n, Real.sqrt (β (q.1 j) * β (q.2 j)) :=
            Real.sqrt_prod Finset.univ fun j _ => mul_nonneg (hβ _) (hβ _)
    rw [hsumS]
    let T : Finset ((Fin n → Fin (H + 1)) × (Fin n → Fin (H + 1))) :=
      Finset.univ.filter fun q => ∀ j, ((q.1 j : ℕ) : ℤ) - ((q.2 j : ℕ) : ℤ) = v j
    have hST : S ⊆ T := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩
    have hle : ∑ q ∈ S, ∏ j : Fin n, Real.sqrt (β (q.1 j) * β (q.2 j)) ≤
        ∑ q ∈ T, ∏ j : Fin n, Real.sqrt (β (q.1 j) * β (q.2 j)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hST fun q _ _ => ?_
      exact Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _
    refine hle.trans_eq ?_
    rw [Finset.sum_filter]
    let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin (H + 1)) (fun _ => Fin (H + 1)))
    rw [← Equiv.sum_comp e]
    have hprod : ∀ p : Fin n → Fin (H + 1) × Fin (H + 1),
        (if ∀ j : Fin n, (((e p).1 j : ℕ) : ℤ) - (((e p).2 j : ℕ) : ℤ) = v j then
          ∏ j : Fin n, Real.sqrt (β ((e p).1 j) * β ((e p).2 j))
        else 0) =
        ∏ j : Fin n,
          (if (((p j).1 : ℕ) : ℤ) - (((p j).2 : ℕ) : ℤ) = v j then
            Real.sqrt (β (p j).1 * β (p j).2)
          else 0) := by
      intro p
      by_cases hp : ∀ j : Fin n, (((p j).1 : ℕ) : ℤ) - (((p j).2 : ℕ) : ℤ) = v j
      · split_ifs with hcond
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hj := hp j
          split_ifs
          rfl
        · exact absurd hp hcond
      · split_ifs with hcond
        · exact absurd hcond hp
        · push Not at hp
          rcases hp with ⟨j0, hj0⟩
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
          split_ifs with hj
          · exact absurd hj hj0
          · rfl
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun j (kl : Fin (H + 1) × Fin (H + 1)) =>
      if ((kl.1 : ℕ) : ℤ) - ((kl.2 : ℕ) : ℤ) = v j then Real.sqrt (β kl.1 * β kl.2) else 0)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
