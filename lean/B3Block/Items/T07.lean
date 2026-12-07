import B3Block.Statements

namespace B3Block.T07
open B3Block Finset

lemma cls_single {H : ℕ} (n : ℕ) (k : Fin (H + 1)) :
    B3Block.cls n (Pi.single k n) = {fun _ : Fin n => k} := by
  ext ζ
  simp only [B3Block.cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    have hk := h k
    rw [Pi.single_eq_same] at hk
    have huniv : (Finset.univ.filter fun j : Fin n => ζ j = k) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hk)
    funext j
    have hj : j ∈ Finset.univ.filter (fun j : Fin n => ζ j = k) := by
      rw [huniv]
      exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · rintro rfl k'
    by_cases hk' : k' = k
    · subst hk'
      simp
    · simp [Pi.single_eq_of_ne hk', Ne.symm hk']

end B3Block.T07

theorem B3Block.itemT07 : B3Block.ItemT07 := by
  intro H n k
  have hcls : B3Block.cls n (Pi.single k n) = {fun _ : Fin n => k} :=
    B3Block.T07.cls_single n k
  have hclsN : B3Block.clsN n (Pi.single k n) = 1 := by
    simp [B3Block.clsN, hcls]
  refine ⟨?_, hclsN, ?_⟩
  · unfold B3Block.types
    rw [Finset.mem_piAntidiag]
    exact ⟨by simp, fun _ _ => Finset.mem_univ _⟩
  · intro x
    unfold B3Block.typeT B3Block.typeS
    rw [hclsN, hcls]
    simp only [Complex.ofReal_one, inv_one, one_mul, Finset.sum_singleton]
    rw [Complex.norm_exp_ofReal_mul_I, one_pow]
