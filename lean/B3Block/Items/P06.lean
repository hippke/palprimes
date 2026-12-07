import B3Block.Statements

namespace B3Block.P06

open B3Block Finset

lemma box_subset {H H' n : ℕ} (hH : H ≤ H') : box H n ⊆ box H' n := by
  refine Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc ?_ ?_ <;> omega

end B3Block.P06

theorem B3Block.itemP06 : B3Block.ItemP06 := by
  intro H H' n μ T hH hP
  refine
    { nonneg := hP.nonneg
      supp := fun v hv => hP.supp v fun hvH => hv (P06.box_subset hH hvH)
      symm := hP.symm
      one := hP.one
      char := fun x => ?_ }
  rw [← Finset.sum_subset (P06.box_subset hH)]
  · exact hP.char x
  · intro v _ hv
    simp [hP.supp v hv]
