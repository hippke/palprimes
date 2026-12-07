import B4Block.Statements

namespace B4Block.F01
open B4Block

lemma exp_mul_eq (n : ℕ) (y : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (((n : ℕ) : ℂ) * (y : ℂ))) =
      ↑(Real.cos ((n : ℝ) * (2 * Real.pi * y))) +
        ↑(Real.sin ((n : ℝ) * (2 * Real.pi * y))) * Complex.I := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℕ) : ℂ) * (y : ℂ)) =
      (((n : ℝ) * (2 * Real.pi * y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I]

end B4Block.F01

open B4Block in
theorem B4Block.itemF01 : B4Block.ItemF01 := by
  intro y
  set θ : ℝ := 2 * Real.pi * y
  set c : ℝ := Real.cos θ
  set t : ℝ := Real.sin θ
  have ht2 : t ^ 2 = 1 - c ^ 2 := by
    dsimp [t, c]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hGg : Gg y =
      ((1 / 5 : ℂ) * (1 : ℂ) +
       (3 / 10 : ℂ) * (↑c + ↑t * Complex.I) +
       (3 / 10 : ℂ) * (↑(Real.cos (2 * θ)) + ↑(Real.sin (2 * θ)) * Complex.I) +
       (1 / 5 : ℂ) * (↑(Real.cos (3 * θ)) + ↑(Real.sin (3 * θ)) * Complex.I)) := by
    unfold Gg
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [h3, F01.exp_mul_eq 0 y, F01.exp_mul_eq 1 y, F01.exp_mul_eq 2 y, F01.exp_mul_eq 3 y]
    simp [gW, θ, c, t]
  have hre : (Gg y).re = 1 / 5 + 3 / 10 * c + 3 / 10 * (2 * c ^ 2 - 1) + 1 / 5 * (4 * c ^ 3 - 3 * c) := by
    rw [hGg]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    norm_num [Real.cos_two_mul, Real.cos_three_mul, c]
  have him : (Gg y).im = t * (3 / 10 + 3 / 5 * c + 1 / 5 * (3 - 4 * (1 - c ^ 2))) := by
    rw [hGg]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    have hsin2 : Real.sin (2 * θ) = 2 * t * c := Real.sin_two_mul θ
    have hsin3 : Real.sin (3 * θ) = 3 * t - 4 * t ^ 3 := Real.sin_three_mul θ
    rw [hsin2, hsin3]
    have ht3 : t ^ 3 = t * (1 - c ^ 2) := by
      calc t ^ 3 = t * t ^ 2 := by ring
      _ = t * (1 - c ^ 2) := by rw [ht2]
    rw [ht3]
    norm_num
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have him2 : (t * (3 / 10 + 3 / 5 * c + 1 / 5 * (3 - 4 * (1 - c ^ 2)))) *
      (t * (3 / 10 + 3 / 5 * c + 1 / 5 * (3 - 4 * (1 - c ^ 2)))) =
      (1 - c ^ 2) * (3 / 10 + 3 / 5 * c + 1 / 5 * (3 - 4 * (1 - c ^ 2))) ^ 2 := by
    calc _ = t ^ 2 * (3 / 10 + 3 / 5 * c + 1 / 5 * (3 - 4 * (1 - c ^ 2))) ^ 2 := by ring
    _ = (1 - c ^ 2) * (3 / 10 + 3 / 5 * c + 1 / 5 * (3 - 4 * (1 - c ^ 2))) ^ 2 := by rw [ht2]
  rw [him2]
  unfold fsq
  change _ = (1 - (1 - c) / 2) * (1 - 4 / 5 * (1 - c)) ^ 2
  ring
