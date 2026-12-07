import B4Block.Skeleton

/-! # Small tests of the definitions and of the main statements (no item is used, except F01 as an explicit hypothesis) -/

set_option linter.style.longLine false

open Finset

namespace B4Block

/-! ## The digit function -/

lemma gW_vals : gW 0 = 1 / 5 ∧ gW 1 = 3 / 10 ∧ gW 2 = 3 / 10 ∧ gW 3 = 1 / 5 := ⟨rfl, rfl, rfl, rfl⟩

/-- `G_g(0) = 1`. -/
example : Gg 0 = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := gW_vals
  unfold Gg
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num

/-- `G_g(1/2) = 0` (`f` vanishes at the angle `π`). -/
example : Gg (1 / 2) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := gW_vals
  have e : ∀ d : Fin 4, Complex.exp (2 * Real.pi * Complex.I * (((d : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ))) = (-1) ^ (d : ℕ) := by
    intro d
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  unfold Gg
  simp_rw [e]
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num

/-- `|G_g| ≤ 1`. -/
theorem norm_Gg_le (y : ℝ) : ‖Gg y‖ ≤ 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := gW_vals
  have e : ∀ d : Fin 4, ‖(gW d : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((d : ℕ) : ℂ) * (y : ℂ)))‖ = |gW d| := by
    intro d
    have : (2 * Real.pi * Complex.I * (((d : ℕ) : ℂ) * (y : ℂ))) = ((2 * Real.pi * ((d : ℕ) * y) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  unfold Gg
  refine (norm_sum_le _ _).trans ?_
  simp_rw [e]
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num [abs_of_pos]

/-! ## Blocks -/

/-- The point mass at 0 is a block for every `K`, `H` and `p ≥ 0` (zero-mass 1, rate 0). -/
theorem delta_isBlock4 (p : ℝ) (hp : 0 ≤ p) (H K : ℕ) : IsBlock4 p H K (fun v => if v = 0 then 1 else 0) where
  nonneg v := by split_ifs <;> norm_num
  supp v hv := by
    rw [ite_eq_right]
    rintro rfl
    exact hv (by simp [B3Block.box, Fintype.mem_piFinset])
  mass := by
    have : (0 : Fin K → ℤ) ∈ B3Block.box H K := by simp [B3Block.box, Fintype.mem_piFinset]
    simp [this]
  symm v := by simp
  major y := by
    have : (0 : Fin K → ℤ) ∈ B3Block.box H K := by simp [B3Block.box, Fintype.mem_piFinset]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', this, ite_true]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, Real.cos_zero]
    exact Finset.prod_le_one₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) fun k _ =>
      Real.rpow_le_one (norm_nonneg _) (norm_Gg_le _) hp

/-- Its rate is 0, so `τ 0 ≤ 4^(-0.688 K)` is the content of the theorem. -/
example (K : ℕ) : psiT K (fun v : Fin K → ℤ => if v = 0 then 1 else 0) = 0 := by simp [psiT]

/-- A small explicit block that is not the point mass: `K = 1`, `H = 1`, `Ψ = 3/5 + (2/5) cos 2πy` (rate 0.368). -/
theorem small_block (hF : ItemF01) : IsBlock4 1 1 1 (fun v => if v 0 = 0 then 3 / 5 else if |v 0| = 1 then 1 / 5 else 0) := by
  have hbox : B3Block.box 1 1 = {fun _ => -1, fun _ => 0, fun _ => 1} := by decide
  have hsum : ∀ g : (Fin 1 → ℤ) → ℝ, ∑ v ∈ B3Block.box 1 1, g v = g (fun _ => -1) + g (fun _ => 0) + g (fun _ => 1) := by
    intro g
    rw [hbox, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  refine ⟨fun v => by split_ifs <;> norm_num, fun v hv => ?_, ?_, fun v => by simp, fun y => ?_⟩
  · rw [ite_eq_right, ite_eq_right]
    · intro h
      refine hv (Fintype.mem_piFinset.2 fun j => ?_)
      rw [Subsingleton.elim j 0, Finset.mem_Icc]
      have := abs_le.1 h.le
      exact_mod_cast this
    · intro h
      refine hv (Fintype.mem_piFinset.2 fun j => ?_)
      rw [Subsingleton.elim j 0, h]; decide
  · rw [hsum]; norm_num
  · rw [hsum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Finset.sum_singleton, Real.rpow_one]
    set s := 1 - Real.cos (2 * Real.pi * y 0) with hs
    have hs0 : 0 ≤ s := s_nonneg _
    have hs2 : s ≤ 2 := s_le _
    have e1 : Real.cos (2 * Real.pi * (((-1 : ℤ) : ℝ) * y 0)) = 1 - s := by
      rw [hs, ← Real.cos_neg]; simp
    have e2 : Real.cos (2 * Real.pi * (((1 : ℤ) : ℝ) * y 0)) = 1 - s := by
      rw [hs]; simp
    rw [e1, e2]
    norm_num
    refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
    rw [hF (y 0), ← hs]
    unfold fsq
    nlinarith [mul_nonneg hs0 (sq_nonneg (s - 2)), mul_nonneg hs0 (sq_nonneg (8 * s - 16)), mul_nonneg hs0 hs0]

/-- `K = 0`: the only block is the point mass (excluded in the theorems by `10^232 ≤ K`). -/
example (p : ℝ) (τ : (Fin 0 → ℤ) → ℝ) (h : IsBlock4 p 6 0 τ) : τ 0 = 1 := by
  have := h.mass
  have e : B3Block.box 6 0 = {0} := by
    ext v; simp [B3Block.box, eq_iff_true_of_subsingleton]
  rwa [e, Finset.sum_singleton] at this

/-- For a block, `Ψ(y) = ∑ τ_v e(v·y)` is the real number in `major`, as T09 writes it. -/
theorem psi_complex {p : ℝ} {H K : ℕ} {τ : (Fin K → ℤ) → ℝ} (h : IsBlock4 p H K τ) (y : Fin K → ℝ) :
    ∑ v ∈ B3Block.box H K, (τ v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((∑ k, (v k : ℝ) * y k : ℝ) : ℂ)) =
      ((∑ v ∈ B3Block.box H K, τ v * Real.cos (2 * Real.pi * ∑ k, (v k : ℝ) * y k) : ℝ) : ℂ) := by
  have hp := (pair_of_block ((isBlock4_iff p H K τ).1 h)).char fun k => 2 * Real.pi * y k
  have e : ∀ v : Fin K → ℤ, ∑ k, (v k : ℝ) * (2 * Real.pi * y k) = 2 * Real.pi * ∑ k, (v k : ℝ) * y k := fun v => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  unfold B3Block.dot at hp
  simp_rw [e] at hp
  rw [← hp]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 2; push_cast; ring

/-- `Ψ(0) = 1` and `∑ |τ| = 1`, so `lA = 0`. -/
example {p : ℝ} {H K : ℕ} {τ : (Fin K → ℤ) → ℝ} (h : IsBlock4 p H K τ) : lA H K τ = 0 := by
  unfold lA
  rw [Finset.sum_congr rfl fun v _ => abs_of_nonneg (h.nonneg v), h.mass, Real.logb_one, zero_div]

/-! ## Moments: `g*g = (4, 12, 21, 26, 21, 12, 4)/100` -/

example : conv 1 0 = 1 / 5 ∧ conv 1 3 = 1 / 5 ∧ conv 1 4 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := gW_vals
  simp [conv, Fin.sum_univ_four, h0, h1, h2, h3]

example : conv 2 0 = 4 / 100 ∧ conv 2 3 = 26 / 100 := by
  obtain ⟨h0, h1, h2, h3⟩ := gW_vals
  constructor <;> norm_num [conv, Fin.sum_univ_four, h0, h1, h2, h3]

/-! ## Carry relations: 12 is sharp (13 is not) -/

example : ∑ k : Fin 4, (![-4, 13, 13, -4] : Fin 4 → ℤ) k * (4 ^ (k : ℕ) + 4 ^ (2 * 4 - (k : ℕ))) + 0 * 4 ^ 4 = 0 := by decide
example : ∑ k : Fin 2, (![-4, 13] : Fin 2 → ℤ) k * (4 ^ (k : ℕ) + 4 ^ (2 * 2 - (k : ℕ))) + 9 * 4 ^ 2 = 0 := by decide

/-- `NoCarryB4` in the form T09 uses it (positions `k < N` only). -/
example (h : NoCarryB4) (N : ℕ) (u : Fin N → ℤ) (hu : ∀ k, |u k| ≤ 12)
    (h0 : ∑ k : Fin N, u k * (4 ^ (k : ℕ) + 4 ^ (2 * N - (k : ℕ))) = 0) : u = 0 :=
  (h N u 0 hu (by norm_num) (by simpa using h0)).1

/-! ## The hypotheses on `K` are satisfiable -/

set_option exponentiation.threshold 2000 in
example : ∃ K : ℕ, 120000 ∣ K ∧ 10 ^ 235 ≤ K := ⟨120000 * 10 ^ 235, dvd_mul_right _ _, by norm_num⟩

end B4Block
