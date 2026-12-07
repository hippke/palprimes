import B3Level.Statements

namespace B3Level.B04
open B3Level B3Block Finset

/-- A finite sum of an odd function against an even weight over a set closed under negation vanishes. -/
lemma sum_odd_zero {α : Type*} [InvolutiveNeg α] (s : Finset α) (hs : ∀ a ∈ s, -a ∈ s) (μ : α → ℝ)
    (hμ : ∀ a, μ (-a) = μ a) (f : α → ℝ) (hf : ∀ a, f (-a) = -f a) :
    ∑ a ∈ s, μ a * f a = 0 := by
  have h1 : ∑ a ∈ s, μ a * f a = ∑ a ∈ s, -(μ a * f a) := by
    apply Finset.sum_nbij' (fun a => -a) (fun a => -a) hs hs (fun a _ => neg_neg a)
      (fun a _ => neg_neg a)
    intro a _
    simp only [hμ, hf]
    ring
  rw [Finset.sum_neg_distrib] at h1
  linarith

/-- One factor: the cosine sum with an even weight is the real part of the exponential sum. -/
lemma cos_sum_eq_exp {α : Type*} [InvolutiveNeg α] (s : Finset α) (hs : ∀ a ∈ s, -a ∈ s) (μ : α → ℝ)
    (hμ : ∀ a, μ (-a) = μ a) (θ : α → ℝ) (hθ : ∀ a, θ (-a) = -θ a) :
    ∑ a ∈ s, (μ a : ℂ) * Complex.exp ((θ a : ℂ) * Complex.I) =
      ((∑ a ∈ s, μ a * Real.cos (θ a) : ℝ) : ℂ) := by
  have hsin : ∑ a ∈ s, μ a * Real.sin (θ a) = 0 :=
    sum_odd_zero s hs μ hμ (fun a => Real.sin (θ a)) (fun a => by simp [hθ a])
  have hsinC : ∑ a ∈ s, ((μ a * Real.sin (θ a) : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, hsin, Complex.ofReal_zero]
  have key : ∀ a, (μ a : ℂ) * Complex.exp ((θ a : ℂ) * Complex.I) =
      ((μ a * Real.cos (θ a) : ℝ) : ℂ) + ((μ a * Real.sin (θ a) : ℝ) : ℂ) * Complex.I := by
    intro a
    rw [Complex.exp_mul_I]
    push_cast [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_add_distrib, ← Finset.sum_mul, hsinC,
    zero_mul, add_zero, Complex.ofReal_sum]

lemma box_neg (H K : ℕ) {v : Fin K → ℤ} (hv : v ∈ B3Block.box H K) : -v ∈ B3Block.box H K := by
  unfold B3Block.box at hv ⊢
  rw [Fintype.mem_piFinset] at hv ⊢
  intro j
  have h := hv j
  rw [Finset.mem_Icc] at h ⊢
  simp only [Pi.neg_apply]
  constructor <;> linarith [h.1, h.2]

lemma piBox_neg (H K M : ℕ) {u : Fin M → Fin K → ℤ}
    (hu : u ∈ Fintype.piFinset fun _ : Fin M => B3Block.box H K) :
    -u ∈ Fintype.piFinset fun _ : Fin M => B3Block.box H K := by
  rw [Fintype.mem_piFinset] at hu ⊢
  intro m
  exact box_neg H K (hu m)

end B3Level.B04

theorem B3Level.itemB04 : B3Level.ItemB04 := by
  intro H K M μ hμ x
  have hμs : ∀ v, μ (-v) = μ v := hμ.symm
  -- odd in the direction `v`: the linear phase
  have hθodd : ∀ m (v : Fin K → ℤ), (∑ j, (((-v) j : ℤ) : ℝ) * x m j) = -(∑ j, (v j : ℝ) * x m j) := by
    intro m v
    simp [Finset.sum_neg_distrib]
  have hstep : ∀ m, ((∑ v ∈ B3Block.box H K, μ v * Real.cos (∑ j, (v j : ℝ) * x m j) : ℝ) : ℂ) =
      ∑ v ∈ B3Block.box H K, (μ v : ℂ) * Complex.exp (((∑ j, (v j : ℝ) * x m j : ℝ) : ℂ) * Complex.I) := by
    intro m
    exact (B3Level.B04.cos_sum_eq_exp (B3Block.box H K) (fun v hv => B3Level.B04.box_neg H K hv) μ hμs
      (fun v => ∑ j, (v j : ℝ) * x m j) (fun v => hθodd m v)).symm
  have hPμ : ∀ u : Fin M → Fin K → ℤ, ∏ m, μ ((-u) m) = ∏ m, μ (u m) := by
    intro u
    simp only [Pi.neg_apply, hμs]
  have hPθ : ∀ u : Fin M → Fin K → ℤ,
      (∑ m, ∑ j, (((-u) m j : ℤ) : ℝ) * x m j) = -(∑ m, ∑ j, (u m j : ℝ) * x m j) := by
    intro u
    simp [Finset.sum_neg_distrib]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  simp_rw [hstep]
  rw [Finset.prod_univ_sum (fun _ : Fin M => B3Block.box H K)]
  have hC := B3Level.B04.cos_sum_eq_exp (Fintype.piFinset fun _ : Fin M => B3Block.box H K)
    (fun u hu => B3Level.B04.piBox_neg H K M hu) (fun u => ∏ m, μ (u m)) hPμ
    (fun u => ∑ m, ∑ j, (u m j : ℝ) * x m j) hPθ
  rw [← hC]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.ofReal_prod, Complex.ofReal_sum,
    Finset.sum_mul]
