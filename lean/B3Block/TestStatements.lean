import B3Block.Skeleton

/-! # Small tests of the definitions and of the main statement (no item is used) -/

set_option linter.style.longLine false

open Finset

namespace B3Block

/-! ## Blocks -/

/-- The point mass at 0 is a block for every `K` and `H` (zero-mass 1): `T = 1 ≥ F`. So `IsBlock` is satisfiable, and the
content of the main theorem is the bound on `ν`. -/
theorem delta_isBlock (H K : ℕ) : IsBlock digitF H K (fun v => if v = 0 then 1 else 0) where
  nonneg v := by split_ifs <;> norm_num
  supp v hv := by
    rw [ite_eq_right]
    rintro rfl
    exact hv (by simp [box, Fintype.mem_piFinset])
  mass := by
    have : (0 : Fin K → ℤ) ∈ box H K := by simp [box, Fintype.mem_piFinset]
    simp [this]
  symm v := by simp
  major x := by
    have : (0 : Fin K → ℤ) ∈ box H K := by simp [box, Fintype.mem_piFinset]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', this, ite_true]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Real.cos_zero]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    rw [digitF, abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (x j), Real.cos_le_one (x j)]

/-- `K = 0`: the empty product is 1, the only vector is `0`, the only block is the point mass. -/
example (μ : (Fin 0 → ℤ) → ℝ) (h : IsBlock digitF 8 0 μ) : μ 0 = 1 := by
  have := h.mass
  have e : box 8 0 = {0} := by
    ext v; simp [box, eq_iff_true_of_subsingleton]
  rwa [e, Finset.sum_singleton] at this

/-- Any block has `T(0) = 1`, consistent with (B4). -/
example (K : ℕ) (μ : (Fin K → ℤ) → ℝ) (h : IsBlock digitF 8 K μ) :
    ∑ v ∈ box 8 K, μ v * Real.cos (∑ j, (v j : ℝ) * (0 : Fin K → ℝ) j) = 1 := by
  simpa using h.mass

/-- The transform of a block is real: the sine part vanishes. -/
theorem sine_part (K : ℕ) (μ : (Fin K → ℤ) → ℝ) (h : IsBlock digitF 8 K μ) (x : Fin K → ℝ) :
    ∑ v ∈ box 8 K, μ v * Real.sin (∑ j, (v j : ℝ) * x j) = 0 := by
  have key : ∑ v ∈ box 8 K, μ v * Real.sin (∑ j, (v j : ℝ) * x j) =
      ∑ v ∈ box 8 K, -(μ v * Real.sin (∑ j, (v j : ℝ) * x j)) := by
    refine Finset.sum_bij' (fun v _ => -v) (fun v _ => -v) ?_ ?_ ?_ ?_ ?_
    · intro v hv; simpa [mem_box] using hv
    · intro v hv; simpa [mem_box] using hv
    · simp
    · simp
    · intro v _
      rw [h.symm]
      simp [Finset.sum_neg_distrib, Real.sin_neg]
  rw [Finset.sum_neg_distrib] at key
  linarith

/-- The digit function is 1 at 0, 1/5 at π, and the modulus of `∑ g(d) e^{idθ}`, `g = (3/10, 2/5, 3/10)`. -/
example : digitF 0 = 1 := by norm_num [digitF]
example : digitF Real.pi = 1 / 5 := by norm_num [digitF, abs_of_neg]
example (θ : ℝ) : digitF θ =
    ‖(3 / 10 : ℂ) + 2 / 5 * Complex.exp (θ * Complex.I) + 3 / 10 * Complex.exp (2 * θ * Complex.I)‖ := by
  have e : (3 / 10 : ℂ) + 2 / 5 * Complex.exp (θ * Complex.I) + 3 / 10 * Complex.exp (2 * θ * Complex.I) =
      ((2 / 5 + 3 / 5 * Real.cos θ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
    push_cast
    rw [Complex.cos, show (2 * θ * Complex.I : ℂ) = θ * Complex.I + θ * Complex.I by ring, Complex.exp_add]
    have : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (-(3 / 10 : ℂ)) * this
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  rfl

/-! ## The carry quantity -/

/-- `M = 0`: `ν(0) = 1` (empty sum, empty product), and the right side of Theorem 1 is `3^0 = 1`. -/
example (K N : ℕ) (μ : (Fin K → ℤ) → ℝ) : carryNu 8 K μ N 0 = 1 := by
  simp [carryNu, carryW]
example (K : ℕ) : (3 : ℝ) ^ (-(6739 / 10000 : ℝ) * ((K : ℝ) * ((0 : ℕ) : ℝ))) = 1 := by simp

/-- For the point mass `ν(M) = 1` for all `M`. -/
example (K N M : ℕ) : carryNu 8 K (fun v => if v = 0 then 1 else 0) N M = 1 := by
  unfold carryNu
  rw [Finset.sum_eq_single_of_mem (0 : Fin M → Fin K → ℤ)]
  · simp
  · exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ => mem_box.2 fun _ => by simp, by simp [carryW]⟩
  · intro u _ hu
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hu
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simpa using hm)

/-- `ν(M) ≥ T^(0)^M`, so `Δ ≥ 0` and `ν(M) ≤ 3^(-0.6739 K M)` gives `T^(0) ≤ 3^(-0.6739 K)`. -/
theorem nu_ge (K N M : ℕ) (μ : (Fin K → ℤ) → ℝ) (h0 : ∀ v, 0 ≤ μ v) : μ 0 ^ M ≤ carryNu 8 K μ N M := by
  have := Finset.single_le_sum (s := (Fintype.piFinset fun _ : Fin M => box 8 K).filter fun u => carryW K N M u = 0)
    (f := fun u => ∏ m, μ (u m)) (fun u _ => Finset.prod_nonneg fun m _ => h0 _)
    (a := (0 : Fin M → Fin K → ℤ)) (Finset.mem_filter.2
      ⟨Fintype.mem_piFinset.2 fun _ => mem_box.2 fun _ => by simp, by simp [carryW]⟩)
  simpa [carryNu] using this

/-- The coefficients of 5-digit palindromes: `n = 82 e₀ + 30 e₁ + 9 e₂`. -/
example : palCoeff 2 0 = 82 ∧ palCoeff 2 1 = 30 := by decide

/-- The relation `(3, -7, -7, 3)` of BT 8.1: with `N = 4` it is a nonzero vector with `W = 0`, for one block of length 4, for
four blocks of length 1, and also for `N = 5` (one unused outer position). -/
example : carryW 4 4 1 ![![3, -7, -7, 3]] = 0 := by decide
example : carryW 1 4 4 ![![3], ![-7], ![-7], ![3]] = 0 := by decide
example : carryW 4 5 1 ![![3, -7, -7, 3]] = 0 := by decide
example : carryW 2 4 2 ![![3, -7], ![-7, 3]] = 0 := by decide
example : carryW 4 4 1 ![![3, -7, 7, 3]] ≠ 0 := by decide

/-- The same word in the automaton: accepted, and it runs through relevant states. -/
example : run (0, 0) [3, -7, -7, 3] = some (0, 0) := by decide
example : run (0, 0) [1] = none := by decide
example : runW (fun _ => 1) (0, 0) [3, -7, -7, 3] = 1 := by
  norm_num [runW, relStates]
example : runW (fun _ => 1) (0, 0) [3, 0] = 0 := by
  norm_num [runW, relStates]

/-- All 15 transitions between relevant states (BT Lemma 8). -/
example : ((relStates ×ˢ Finset.Icc (-8 : ℤ) 8).filter fun q =>
    3 ∣ q.1.1 + q.2 ∧ ((q.1.1 + q.2) / 3, 3 * q.1.2 + q.2) ∈ relStates).card = 15 := by decide +kernel

/-! ## Type classes -/

example : (types 2 3).card = 10 := by unfold types; decide +kernel
example : (cls (H := 2) 4 ![1, 2, 1]).card = 12 := by decide +kernel

/-! ## The hypothesis on `K` is satisfiable -/

set_option exponentiation.threshold 2000 in
example : ∃ K : ℕ, 200 ∣ K ∧ 10 ^ 294 ≤ K := ⟨200 * 10 ^ 294, dvd_mul_right _ _, by norm_num⟩


end B3Block
