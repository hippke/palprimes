import B3Block.Statements

namespace B3Block.P02

open B3Block Finset

def unrestr {α : Type} {R : ℕ} (κ : Fin R → ℕ) (u : ∀ i, Fin (κ i) → α) : Fin (∑ i, κ i) → α :=
  fun p => u (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

lemma restr_unrestr {α : Type} {R : ℕ} (κ : Fin R → ℕ) (u : ∀ i, Fin (κ i) → α) :
    restr κ (unrestr κ u) = u := by
  funext i j
  have key : ∀ q : (i : Fin R) × Fin (κ i), q = ⟨i, j⟩ → u q.1 q.2 = u i j := by
    rintro _ rfl; rfl
  exact key _ (Equiv.symm_apply_apply finSigmaFinEquiv ⟨i, j⟩)

lemma unrestr_restr {α : Type} {R : ℕ} (κ : Fin R → ℕ) (v : Fin (∑ i, κ i) → α) :
    unrestr κ (restr κ v) = v := by
  funext p
  simp [restr, unrestr]

lemma mem_box {H n : ℕ} {v : Fin n → ℤ} : v ∈ box H n ↔ ∀ j, |v j| ≤ H := by
  simp [box, Fintype.mem_piFinset, abs_le]

lemma restr_mem {H R : ℕ} {κ : Fin R → ℕ} {v : Fin (∑ i, κ i) → ℤ} (hv : v ∈ box H _) (i : Fin R) :
    restr κ v i ∈ box H (κ i) :=
  mem_box.2 fun _ => mem_box.1 hv _

lemma unrestr_mem {H R : ℕ} {κ : Fin R → ℕ} {u : ∀ i, Fin (κ i) → ℤ} (hu : ∀ i, u i ∈ box H (κ i)) :
    unrestr κ u ∈ box H _ :=
  mem_box.2 fun _ => mem_box.1 (hu _) _

lemma dot_restr {R : ℕ} (κ : Fin R → ℕ) (v : Fin (∑ i, κ i) → ℤ) (x : Fin (∑ i, κ i) → ℝ) :
    dot v x = ∑ i : Fin R, dot (restr κ v i) (restr κ x i) := by
  unfold dot restr
  rw [← Equiv.sum_comp finSigmaFinEquiv (fun p => (v p : ℝ) * x p), Fintype.sum_sigma]

end B3Block.P02

theorem B3Block.itemP02 : B3Block.ItemP02 := by
  intro H R κ μ T hP
  refine
    { nonneg := fun v => Finset.prod_nonneg fun i _ => (hP i).nonneg (restr κ v i)
      supp := fun v hv => ?_
      symm := fun v => Finset.prod_congr rfl fun i _ => (hP i).symm (restr κ v i)
      one := Finset.prod_eq_one fun i _ => (hP i).one
      char := fun x => ?_ }
  · have hex : ∃ i, restr κ v i ∉ box H (κ i) := by
      by_contra hall
      push Not at hall
      apply hv
      rw [← P02.unrestr_restr κ v]
      exact P02.unrestr_mem hall
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hP i).supp _ hi)
  · have hbij :
        ∑ v ∈ box H (∑ i, κ i), (prodMu κ μ v : ℂ) * Complex.exp ((dot v x : ℂ) * Complex.I) =
          ∑ u ∈ Fintype.piFinset (fun i => box H (κ i)),
            ∏ i, (μ i (u i) : ℂ) * Complex.exp ((dot (u i) (restr κ x i) : ℂ) * Complex.I) := by
      refine Finset.sum_bij' (fun v _ => restr κ v) (fun u _ => P02.unrestr κ u)
        (fun v hv => Fintype.mem_piFinset.2 fun i => P02.restr_mem hv i)
        (fun u hu => P02.unrestr_mem (Fintype.mem_piFinset.1 hu))
        (fun v _ => P02.unrestr_restr κ v)
        (fun u _ => P02.restr_unrestr κ u)
        (fun v _ => ?_)
      unfold prodMu
      rw [Complex.ofReal_prod, P02.dot_restr κ v x, Complex.ofReal_sum, Finset.sum_mul,
        Complex.exp_sum, ← Finset.prod_mul_distrib]
    rw [hbij, ← Finset.prod_univ_sum (fun i => box H (κ i))
      (fun i u => (μ i u : ℂ) * Complex.exp ((dot u (restr κ x i) : ℂ) * Complex.I))]
    have hfac : ∀ i,
        ∑ u ∈ box H (κ i), (μ i u : ℂ) * Complex.exp ((dot u (restr κ x i) : ℂ) * Complex.I) =
          (T i (restr κ x i) : ℂ) :=
      fun i => (hP i).char (restr κ x i)
    simp_rw [hfac]
    rw [← Complex.ofReal_prod]
    rfl
