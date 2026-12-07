import B3Block.Statements

namespace B3Block.P04

open B3Block Finset

lemma comp_mem_box {H n : ℕ} (σ : Equiv.Perm (Fin n)) {v : Fin n → ℤ}
    (hv : v ∈ box H n) : v ∘ σ ∈ box H n := by
  simp only [box, Fintype.mem_piFinset, Function.comp_apply] at hv ⊢
  intro j
  exact hv (σ j)

lemma dot_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) (x : Fin n → ℝ) :
    dot (v ∘ σ) (x ∘ σ) = dot v x := by
  simpa [dot, Function.comp_apply] using Equiv.sum_comp σ (fun j => (v j : ℝ) * x j)

end B3Block.P04

theorem B3Block.itemP04 : B3Block.ItemP04 := by
  intro H n σ μ T hP
  refine
    { nonneg := fun v => hP.nonneg (v ∘ σ)
      supp := fun v hv => hP.supp (v ∘ σ) fun hmem => hv <| by
        simpa [Function.comp_assoc] using P04.comp_mem_box σ.symm hmem
      symm := fun v => hP.symm (v ∘ σ)
      one := hP.one
      char := fun x => ?_ }
  rw [← hP.char (x ∘ σ)]
  refine Finset.sum_bij' (fun v _ => v ∘ σ) (fun w _ => w ∘ σ.symm)
    (fun v hv => P04.comp_mem_box σ hv)
    (fun w hw => P04.comp_mem_box σ.symm hw)
    (fun v _ => by ext j; simp)
    (fun w _ => by ext j; simp)
    (fun v _ => by rw [P04.dot_comp σ v x])
