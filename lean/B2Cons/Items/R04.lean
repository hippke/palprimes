import B2Cons.Statements

open Finset

namespace B2Cons.R04

/-- The phase of one end: `2π (a - b) c`. -/
noncomputable def Ya (c : ℝ) (p : ℕ × ℕ) : ℝ := 2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * c

/-- The phase of the core: `2π W(u) c`. -/
noncomputable def Zc (n k : ℕ) (c : ℝ) (u : Fin k → ℤ) : ℝ := 2 * Real.pi * (B2Level.Wn n k u : ℝ) * c

/-- Product of two cosine sums against a weighted one, when the first has vanishing sine sum. -/
lemma mulcos {ι κ : Type*} (I : Finset ι) (J : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (q : κ → ℝ)
    (hsin : ∑ i ∈ I, Real.sin (x i) = 0) :
    (∑ i ∈ I, Real.cos (x i)) * (∑ j ∈ J, q j * Real.cos (y j)) =
      ∑ i ∈ I, ∑ j ∈ J, q j * Real.cos (x i + y j) := by
  have e1 : ∑ i ∈ I, ∑ j ∈ J, q j * Real.cos (x i + y j) =
      (∑ i ∈ I, Real.cos (x i)) * (∑ j ∈ J, q j * Real.cos (y j)) -
        (∑ i ∈ I, Real.sin (x i)) * (∑ j ∈ J, q j * Real.sin (y j)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.cos_add]
    ring
  rw [e1, hsin]
  ring

/-- The sine sum of one end vanishes (swap `a ↔ b`). -/
lemma sin_sum_zero (N : ℕ) (c : ℝ) :
    ∑ p ∈ range N ×ˢ range N, Real.sin (Ya c p) = 0 := by
  simp only [Ya]
  rw [Finset.sum_product]
  have h1 : ∑ a ∈ range N, ∑ b ∈ range N, Real.sin (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * c) =
      ∑ a ∈ range N, ∑ b ∈ range N, Real.sin (2 * Real.pi * (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * c) :=
    Finset.sum_comm
  have h2 : ∑ a ∈ range N, ∑ b ∈ range N, Real.sin (2 * Real.pi * (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * c) =
      - ∑ a ∈ range N, ∑ b ∈ range N, Real.sin (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Real.sin_neg]
    congr 1
    push_cast
    ring
  linarith

/-- The total phase of one term of the sum. -/
lemma phase (n m k : ℕ) (σ : (ℕ × ℕ) × (ℕ × ℕ)) (u : Fin k → ℤ) (α : ℝ) :
    Ya (2 * α) σ.1 + (Ya (2 ^ (2 * n + m + 3) * α) σ.2 + Zc n k (2 ^ (m + 2) * α) u) =
      2 * Real.pi * (B2Cons.freq n m k σ u : ℝ) * α := by
  simp only [Ya, Zc, B2Cons.freq]
  push_cast
  ring

/-- The transform of the pair at the core phase. -/
lemma hcos_of {H k n : ℕ} (μ : (Fin k → ℤ) → ℝ) (T : (Fin k → ℝ) → ℝ) (hμ : B3Block.IsPair H k μ T) (α : ℝ) :
    T (B2Level.ang n k α) = ∑ u ∈ B3Block.box H k, μ u * Real.cos (2 * Real.pi * (B2Level.Wn n k u : ℝ) * α) := by
  have hdot : ∀ u : Fin k → ℤ, B3Block.dot u (B2Level.ang n k α) = 2 * Real.pi * (B2Level.Wn n k u : ℝ) * α := by
    intro u
    unfold B3Block.dot B2Level.ang B2Level.Wn
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h := congrArg Complex.re (hμ.char (B2Level.ang n k α))
  rw [Complex.re_sum, Complex.ofReal_re] at h
  simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
  simp only [hdot] at h
  exact h.symm

end B2Cons.R04

theorem B2Cons.itemR04 : B2Cons.ItemR04 := by
  intro hR02 n m k μ T hμ α
  have hfej : ∀ (m : ℕ) (y : ℝ), B2Cons.fej m y = ((4 : ℝ) ^ m)⁻¹ * ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m),
      Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * y) := hR02
  have hcos : T (B2Level.ang n k (2 ^ (m + 2) * α)) =
      ∑ u ∈ B3Block.box 10 k, μ u * Real.cos (B2Cons.R04.Zc n k (2 ^ (m + 2) * α) u) :=
    B2Cons.R04.hcos_of μ T hμ (2 ^ (m + 2) * α)
  rw [hfej m (2 * α), hfej m (2 ^ (2 * n + m + 3) * α), hcos]
  have E1 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m),
      Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (2 * α)) =
      ∑ p ∈ range (2 ^ m) ×ˢ range (2 ^ m), Real.cos (B2Cons.R04.Ya (2 * α) p) := by
    simp only [B2Cons.R04.Ya, Finset.sum_product]
  have E2 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m),
      Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (2 ^ (2 * n + m + 3) * α)) =
      ∑ p ∈ range (2 ^ m) ×ˢ range (2 ^ m), Real.cos (B2Cons.R04.Ya (2 ^ (2 * n + m + 3) * α) p) := by
    simp only [B2Cons.R04.Ya, Finset.sum_product]
  rw [E1, E2]
  -- step 1: the second end against the core
  have s1 : (∑ p ∈ range (2 ^ m) ×ˢ range (2 ^ m), Real.cos (B2Cons.R04.Ya (2 ^ (2 * n + m + 3) * α) p)) *
      (∑ u ∈ B3Block.box 10 k, μ u * Real.cos (B2Cons.R04.Zc n k (2 ^ (m + 2) * α) u)) =
      ∑ q ∈ (range (2 ^ m) ×ˢ range (2 ^ m)) ×ˢ B3Block.box 10 k,
        μ q.2 * Real.cos (B2Cons.R04.Ya (2 ^ (2 * n + m + 3) * α) q.1 + B2Cons.R04.Zc n k (2 ^ (m + 2) * α) q.2) := by
    rw [B2Cons.R04.mulcos _ _ _ _ _ (B2Cons.R04.sin_sum_zero _ _)]
    conv_rhs => rw [Finset.sum_product]
  -- step 2: the first end against the result
  have s2 : (∑ p ∈ range (2 ^ m) ×ˢ range (2 ^ m), Real.cos (B2Cons.R04.Ya (2 * α) p)) *
      (∑ q ∈ (range (2 ^ m) ×ˢ range (2 ^ m)) ×ˢ B3Block.box 10 k,
        μ q.2 * Real.cos (B2Cons.R04.Ya (2 ^ (2 * n + m + 3) * α) q.1 + B2Cons.R04.Zc n k (2 ^ (m + 2) * α) q.2)) =
      ∑ p ∈ range (2 ^ m) ×ˢ range (2 ^ m), ∑ q ∈ (range (2 ^ m) ×ˢ range (2 ^ m)) ×ˢ B3Block.box 10 k,
        μ q.2 * Real.cos (B2Cons.R04.Ya (2 * α) p + (B2Cons.R04.Ya (2 ^ (2 * n + m + 3) * α) q.1 +
          B2Cons.R04.Zc n k (2 ^ (m + 2) * α) q.2)) :=
    B2Cons.R04.mulcos _ _ _ _ _ (B2Cons.R04.sin_sum_zero _ _)
  have C : (∑ p ∈ range (2 ^ m) ×ˢ range (2 ^ m), Real.cos (B2Cons.R04.Ya (2 * α) p)) *
      ((∑ p ∈ range (2 ^ m) ×ˢ range (2 ^ m), Real.cos (B2Cons.R04.Ya (2 ^ (2 * n + m + 3) * α) p)) *
        (∑ u ∈ B3Block.box 10 k, μ u * Real.cos (B2Cons.R04.Zc n k (2 ^ (m + 2) * α) u))) =
      ∑ σ ∈ B2Cons.sig4 m, ∑ u ∈ B3Block.box 10 k,
        μ u * Real.cos (2 * Real.pi * (B2Cons.freq n m k σ u : ℝ) * α) := by
    rw [s1, s2, B2Cons.sig4, Finset.sum_product]
    simp only [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ =>
      Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun u _ => ?_
    have hph := B2Cons.R04.phase n m k ((a, b), (a', b')) u α
    simp only at hph
    rw [hph]
  have h16 : ((4 : ℝ) ^ m)⁻¹ * ((4 : ℝ) ^ m)⁻¹ = ((16 : ℝ) ^ m)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    norm_num
  rw [← h16]
  linear_combination ((4 : ℝ) ^ m)⁻¹ * ((4 : ℝ) ^ m)⁻¹ * C
