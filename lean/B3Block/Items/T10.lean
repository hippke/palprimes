import B3Block.Statements

namespace B3Block.T10
open B3Block Finset

end B3Block.T10

theorem B3Block.itemT10 : B3Block.ItemT10 := by
  intro H n x
  let x' : Fin n → ℝ := fun j => toIocMod Real.two_pi_pos (-Real.pi) (x j)
  let k : Fin n → ℤ := fun j => -toIocDiv Real.two_pi_pos (-Real.pi) (x j)
  have hx' : ∀ j, x' j = x j + (k j : ℝ) * (2 * Real.pi) := by
    intro j
    have hsub : x' j - x j = -(toIocDiv Real.two_pi_pos (-Real.pi) (x j) : ℝ) * (2 * Real.pi) := by
      simp [x']
    dsimp [k]
    push_cast
    linarith
  have hpi : ∀ j, |x' j| ≤ Real.pi := by
    intro j
    have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (x j)
    rw [Set.mem_Ioc] at hmem
    refine abs_le.mpr ⟨hmem.1.le, ?_⟩
    linarith [hmem.2]
  refine ⟨x', ?_, ?_⟩
  · intro m
    have hS : typeS n m x' = typeS n m x := by
      unfold typeS
      have hsum_exp :
          ∑ ζ ∈ cls n m, Complex.exp (((∑ j, ((ζ j : ℕ) : ℝ) * x' j : ℝ) : ℂ) * Complex.I) =
            ∑ ζ ∈ cls n m, Complex.exp (((∑ j, ((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I) := by
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨∑ j : Fin n, ((ζ j : ℕ) : ℤ) * k j, ?_⟩
        have hsum : ∑ j : Fin n, ((ζ j : ℕ) : ℝ) * x' j =
            (∑ j : Fin n, ((ζ j : ℕ) : ℝ) * x j) +
              ((∑ j : Fin n, ((ζ j : ℕ) : ℤ) * k j : ℤ) : ℝ) * (2 * Real.pi) := by
          simp_rw [hx', mul_add, Finset.sum_add_distrib]
          congr 1
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hsum]
        push_cast
        ring
      rw [hsum_exp]
    simp only [typeT, hS]
  · intro j
    have hcos : Real.cos (x' j) = Real.cos (x j) := by
      have hsub : x j = x' j - (k j : ℝ) * (2 * Real.pi) := by linarith [hx' j]
      rw [hsub, Real.cos_sub_int_mul_two_pi]
    have hbound := Real.cos_le_one_sub_mul_cos_sq (hpi j)
    rw [hcos] at hbound
    have hpi2 : Real.pi ^ 2 ≤ 10 := by
      have h1 : Real.pi < 3.15 := Real.pi_lt_d2
      have h2 : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hpi_pos2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hinv : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) hpi_pos2]
      linarith
    have hxsq : 0 ≤ x' j ^ 2 := sq_nonneg _
    have hmul : (1 : ℝ) / 5 * x' j ^ 2 ≤ 2 / Real.pi ^ 2 * x' j ^ 2 :=
      mul_le_mul_of_nonneg_right hinv hxsq
    linarith
