import KappaP.Statements

open Finset
open Palprimes (ee ee_sum)

namespace KappaP.D01

set_option linter.style.longLine false

lemma ee_prod_eq (j : ℕ) (c : ℕ → ℕ) (t : Fin j → ℕ) (α : ℝ) :
    ee ((dval j c t : ℝ) * α) = ∏ i : Fin j, ee ((t i : ℝ) * ((c i : ℝ) * α)) := by
  rw [← ee_sum]
  congr 1
  unfold dval
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma term_eq (j : ℕ) (c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (α : ℝ) (t : Fin j → ℕ) :
    ((∏ i : Fin j, g i (t i) : ℝ) : ℂ) * ee ((dval j c t : ℝ) * α) =
      ∏ i : Fin j, ((g i (t i) : ℝ) : ℂ) * ee ((t i : ℝ) * ((c i : ℝ) * α)) := by
  rw [ee_prod_eq, Finset.prod_mul_distrib]
  push_cast
  rfl

end KappaP.D01

open KappaP KappaP.D01 in
theorem KappaP.itemD01 : KappaP.ItemD01 := by
  intro j X B c g hX α
  unfold KappaOmega2.Gg
  have hL : ∑ n ∈ range X, ((dlaw j B c g n : ℝ) : ℂ) * ee ((n : ℝ) * α)
      = ∑ t ∈ dbox j B, ((∏ i : Fin j, g i (t i) : ℝ) : ℂ) * ee ((dval j c t : ℝ) * α) := by
    have h1 : ∀ n : ℕ, ((dlaw j B c g n : ℝ) : ℂ) * ee ((n : ℝ) * α)
        = ∑ t ∈ dbox j B, (if dval j c t = n then ((∏ i : Fin j, g i (t i) : ℝ) : ℂ) * ee ((n : ℝ) * α)
            else 0) := by
      intro n
      unfold dlaw
      rw [Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> simp
    simp only [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.sum_eq_single_of_mem (dval j c t) (Finset.mem_range.mpr (hX t ht))]
    · simp
    · intro n _ hn
      simp [Ne.symm hn]
  rw [hL, Finset.prod_range (fun i => ∑ a ∈ range (B i), ((g i a : ℝ) : ℂ) * ee ((a : ℝ) * ((c i : ℝ) * α))),
    Finset.prod_univ_sum (fun i : Fin j => range (B i))
      (fun (i : Fin j) (a : ℕ) => ((g i a : ℝ) : ℂ) * ee ((a : ℝ) * ((c i : ℝ) * α)))]
  apply Finset.sum_congr rfl
  intro t _
  exact term_eq j c g α t
