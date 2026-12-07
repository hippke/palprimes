import B3Block.Statements

namespace B3Block.P07

open B3Block Finset

lemma zero_mem_box (H n : ℕ) : (0 : Fin n → ℤ) ∈ box H n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
  intro _
  omega

end B3Block.P07

theorem B3Block.itemP07 : B3Block.ItemP07 := by
  intro H n
  refine
    { nonneg := fun v => by split_ifs <;> norm_num
      supp := fun v hv => by
        split_ifs with h
        · exfalso; exact hv (h ▸ P07.zero_mem_box H n)
        · rfl
      symm := fun v => by simp
      one := rfl
      char := fun x => ?_ }
  rw [Finset.sum_eq_single_of_mem 0 (P07.zero_mem_box H n)]
  · simp [dot]
  · intro v _ hv
    simp [hv]
