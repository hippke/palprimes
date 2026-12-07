import B4Block.Statements

namespace B4Block.Q01
open B4Block Finset

lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s)) (Finset.prod_nonneg hs), ih hs]

end B4Block.Q01

open B4Block in
theorem B4Block.itemQ01 : B4Block.ItemQ01 := by
  intro Q a hQ ha
  classical
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQpos
  have hA : 0 ≤ ∏ r, a r := Finset.prod_nonneg (fun r _ => ha r)
  have hpt : ∀ r r₀ : Fin Q, 0 ≤ (if r = r₀ then (1 : ℝ) else a r) := by
    intro r r₀
    split_ifs
    · exact zero_le_one
    · exact ha r
  have hz0 : ∀ r₀ : Fin Q, 0 ≤ ∏ r, (if r = r₀ then (1 : ℝ) else a r) :=
    fun r₀ => Finset.prod_nonneg (fun r _ => hpt r r₀)
  -- for fixed r, the product over r₀ has one factor 1 and Q-1 factors a r
  have hper : ∀ r : Fin Q, ∏ r₀, (if r = r₀ then (1 : ℝ) else a r) = a r ^ (Q - 1) := by
    intro r
    have h2 : ∏ x ∈ Finset.univ.erase r, (if r = x then (1 : ℝ) else a r) =
        ∏ x ∈ Finset.univ.erase r, a r :=
      Finset.prod_congr rfl (fun x hx => ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hx)))
    rw [← Finset.mul_prod_erase Finset.univ (fun x => if r = x then (1 : ℝ) else a r)
        (Finset.mem_univ r), ite_eq_left rfl, h2, Finset.prod_const, one_mul,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  have hprodz : ∏ r₀, ∏ r, (if r = r₀ then (1 : ℝ) else a r) = (∏ r, a r) ^ (Q - 1) := by
    rw [Finset.prod_comm, Finset.prod_congr rfl (fun r _ => hper r)]
    exact Finset.prod_pow _ _ _
  -- AM-GM with equal weights 1/Q
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin Q))
    (fun _ => (Q : ℝ)⁻¹) (fun r₀ => ∏ r, (if r = r₀ then (1 : ℝ) else a r))
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg Q)) (by simp [hQne]) (fun r₀ _ => hz0 r₀)
  beta_reduce at hamgm
  rw [B4Block.Q01.prod_rpow_of_nonneg Finset.univ (fun r₀ => ∏ r, (if r = r₀ then (1 : ℝ) else a r))
    (fun r₀ _ => hz0 r₀) (Q : ℝ)⁻¹, hprodz] at hamgm
  have hexp : ((∏ r, a r) ^ (Q - 1)) ^ (Q : ℝ)⁻¹ = (∏ r, a r) ^ (1 - 1 / (Q : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA, Nat.cast_sub hQ, Nat.cast_one]
    congr 1
    rw [sub_mul, one_mul, mul_inv_cancel₀ hQne, one_div]
  rw [hexp] at hamgm
  exact hamgm
