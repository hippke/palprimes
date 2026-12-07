import B3Block.Statements

namespace B3Block.T03
open B3Block Finset

def typeOf {H n : ℕ} (ζ : Fin n → Fin (H + 1)) : Fin (H + 1) → ℕ :=
  fun k => (Finset.univ.filter fun j => ζ j = k).card

lemma typeOf_mem_types {H n : ℕ} (ζ : Fin n → Fin (H + 1)) :
    typeOf ζ ∈ B3Block.types H n := by
  unfold B3Block.types
  rw [Finset.mem_piAntidiag]
  refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
  calc
    ∑ k : Fin (H + 1), typeOf ζ k
        = ∑ k : Fin (H + 1), ∑ _j ∈ Finset.univ with ζ _j = k, (1 : ℕ) := by
          simp [typeOf]
    _ = ∑ _j : Fin n, (1 : ℕ) := Finset.sum_fiberwise Finset.univ ζ (fun _ => 1)
    _ = n := by simp

lemma filter_typeOf_eq_cls {H n : ℕ} (m : Fin (H + 1) → ℕ) :
    (Finset.univ.filter fun ζ : Fin n → Fin (H + 1) => typeOf ζ = m) = B3Block.cls n m := by
  ext ζ
  simp [B3Block.cls, typeOf, funext_iff]

lemma prod_on_cls {H n : ℕ} (z : Fin (H + 1) → ℝ) {m : Fin (H + 1) → ℕ}
    {ζ : Fin n → Fin (H + 1)} (hζ : ζ ∈ B3Block.cls n m) :
    (∏ j : Fin n, (z (ζ j) : ℂ)) = ∏ k : Fin (H + 1), (z k : ℂ) ^ m k := by
  simp only [B3Block.cls, Finset.mem_filter, Finset.mem_univ, true_and] at hζ
  rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin n)) ζ (fun k => (z k : ℂ))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_const, hζ k]

end B3Block.T03

theorem B3Block.itemT03 : B3Block.ItemT03 := by
  intro H n z x
  have hexp :
      (∏ j : Fin n, B3Block.trigP z (x j)) =
        ∑ m ∈ B3Block.types H n,
          (∏ k : Fin (H + 1), (z k : ℂ) ^ m k) * ((B3Block.clsN n m : ℂ) * B3Block.typeS n m x) := by
    calc
      (∏ j : Fin n, B3Block.trigP z (x j))
          = ∑ ζ : Fin n → Fin (H + 1),
              ∏ j : Fin n,
                ((z (ζ j) : ℂ) * Complex.exp (((((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I)) := by
            simp only [B3Block.trigP]
            exact Fintype.prod_sum _
      _ = ∑ ζ : Fin n → Fin (H + 1),
              (∏ j : Fin n, (z (ζ j) : ℂ)) *
                Complex.exp (((∑ j : Fin n, ((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I) := by
            refine Finset.sum_congr rfl fun ζ _ => ?_
            rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
            congr 2
            simp [Finset.sum_mul, Complex.ofReal_sum]
      _ = ∑ m ∈ B3Block.types H n,
              ∑ ζ ∈ Finset.univ with B3Block.T03.typeOf ζ = m,
                (∏ j : Fin n, (z (ζ j) : ℂ)) *
                  Complex.exp (((∑ j : Fin n, ((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I) := by
            exact (Finset.sum_fiberwise_of_maps_to
              (fun ζ _ => B3Block.T03.typeOf_mem_types ζ) _).symm
      _ = ∑ m ∈ B3Block.types H n,
              (∏ k : Fin (H + 1), (z k : ℂ) ^ m k) *
                ((B3Block.clsN n m : ℂ) * B3Block.typeS n m x) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [B3Block.T03.filter_typeOf_eq_cls]
            have h1 :
                (∑ ζ ∈ B3Block.cls n m,
                  (∏ j : Fin n, (z (ζ j) : ℂ)) *
                    Complex.exp (((∑ j : Fin n, ((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I)) =
                (∏ k : Fin (H + 1), (z k : ℂ) ^ m k) *
                  ∑ ζ ∈ B3Block.cls n m,
                    Complex.exp (((∑ j : Fin n, ((ζ j : ℕ) : ℝ) * x j : ℝ) : ℂ) * Complex.I) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ζ hζ => ?_
              rw [B3Block.T03.prod_on_cls z hζ]
            rw [h1]
            congr 1
            unfold B3Block.typeS
            by_cases hN : B3Block.clsN n m = 0
            · have hcard : (B3Block.cls n m).card = 0 := by
                simpa [B3Block.clsN] using hN
              have hempty : B3Block.cls n m = ∅ := Finset.card_eq_zero.mp hcard
              simp [hN, hempty]
            · have hNc : (B3Block.clsN n m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
              rw [mul_inv_cancel_left₀ hNc]
  calc
    (∏ j : Fin n, ‖B3Block.trigP z (x j)‖)
        = ‖∏ j : Fin n, B3Block.trigP z (x j)‖ := (norm_prod _ _).symm
    _ = ‖∑ m ∈ B3Block.types H n,
            (∏ k : Fin (H + 1), (z k : ℂ) ^ m k) *
              ((B3Block.clsN n m : ℂ) * B3Block.typeS n m x)‖ := by rw [hexp]
    _ ≤ ∑ m ∈ B3Block.types H n,
            ‖(∏ k : Fin (H + 1), (z k : ℂ) ^ m k) *
              ((B3Block.clsN n m : ℂ) * B3Block.typeS n m x)‖ := norm_sum_le _ _
    _ = ∑ m ∈ B3Block.types H n,
            (∏ k : Fin (H + 1), |z k| ^ m k) * B3Block.clsN n m * ‖B3Block.typeS n m x‖ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [norm_mul, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
          congr 1
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
