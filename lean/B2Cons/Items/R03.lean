import B2Cons.Statements

open Finset

namespace B2Cons.R03

/-- The transform of the pair at the core phase (copied from `B2Cons.R04`). -/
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

/-- The diagonal pairs of `range N × range N` (counting with `if a = b`). -/
lemma diag_sum (N : ℕ) : ∑ p ∈ range N ×ˢ range N, (if p.1 = p.2 then (1 : ℝ) else 0) = (N : ℝ) := by
  rw [Finset.sum_product]
  dsimp only
  rw [Finset.sum_congr rfl (fun a ha => (Finset.sum_ite_eq (range N) a (fun _ => (1 : ℝ))).trans (ite_eq_left ha))]
  simp

/-- Counting the `σ ∈ sig4 m` with both ends diagonal and a condition `c` on the core. -/
lemma count_diag (m : ℕ) (c : Prop) [Decidable c] :
    ∑ σ ∈ B2Cons.sig4 m, (if σ.1.1 = σ.1.2 ∧ σ.2.1 = σ.2.2 ∧ c then (1 : ℝ) else 0) =
      if c then ((2 : ℝ) ^ m) ^ 2 else 0 := by
  by_cases hc : c
  · simp only [hc, and_true, ite_true]
    rw [B2Cons.sig4, Finset.sum_product]
    have hfac : ∀ p q : ℕ × ℕ, (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℝ) else 0) =
        (if p.1 = p.2 then (1 : ℝ) else 0) * (if q.1 = q.2 then (1 : ℝ) else 0) := by
      intro p q
      by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]
    simp only [hfac]
    rw [← Finset.sum_mul_sum, diag_sum]
    push_cast
    ring
  · simp [hc]

end B2Cons.R03

theorem B2Cons.itemR03 : B2Cons.ItemR03 := by
  intro hF01 hF02 hR01 hR02 hR04 n m k μ T hk hμ Qs β Td hQs hTd0 hTd
  classical
  have h01 : ∀ (q : ℕ) (w : ℤ) (β : ℝ), 1 ≤ q →
      ∑ h ∈ range q, Real.cos (2 * Real.pi * (w : ℝ) * ((h : ℝ) / q + β)) =
        if (q : ℤ) ∣ w then (q : ℝ) * Real.cos (2 * Real.pi * (w : ℝ) * β) else 0 := hF01
  have h02 : ∀ (H N n : ℕ) (u : Fin n → ℤ), n ≤ N → u ∈ B3Block.box H n →
      |B2Level.Wn N n u| ≤ (H : ℤ) * 2 ^ (2 * N + 1) := hF02
  have h01R : ∀ (n m k : ℕ) (u : Fin k → ℤ) (s s' : ℤ), k + 6 ≤ n → u ∈ B3Block.box 10 k → |s| < 2 ^ m →
      |s'| < 2 ^ m → 2 * s + 2 ^ (m + 2) * B2Level.Wn n k u + 2 ^ (2 * n + m + 3) * s' = 0 →
        s = 0 ∧ s' = 0 ∧ B2Level.Wn n k u = 0 := hR01
  have h04 : ∀ α : ℝ, B2Cons.fej m (2 * α) * B2Cons.fej m (2 ^ (2 * n + m + 3) * α) *
      T (B2Level.ang n k (2 ^ (m + 2) * α)) = ((16 : ℝ) ^ m)⁻¹ * ∑ σ ∈ B2Cons.sig4 m,
        ∑ u ∈ B3Block.box 10 k, μ u * Real.cos (2 * Real.pi * (B2Cons.freq n m k σ u : ℝ) * α) :=
    fun α => hR04 hR02 n m k μ T hμ α
  -- mass
  have hmass : ∑ u ∈ B3Block.box 10 k, μ u = 1 := by
    have h := hμ.char 0
    simp [B3Block.dot, hμ.one] at h
    exact_mod_cast h
  have hcos := B2Cons.R03.hcos_of (H := 10) (n := n) μ T hμ
  -- the frequency bound: |freq| ≤ 10 · 2^(2(n+m+2)+1) when the ends are in range
  have hfreq_bd : ∀ σ ∈ B2Cons.sig4 m, ∀ u ∈ B3Block.box 10 k,
      |B2Cons.freq n m k σ u| ≤ 10 * 2 ^ (2 * (n + m + 2) + 1) := by
    intro σ hσ u hu
    have hσ' := hσ
    simp only [B2Cons.sig4, Finset.mem_product, Finset.mem_range] at hσ'
    obtain ⟨⟨ha, hb⟩, ⟨ha', hb'⟩⟩ := hσ'
    have hW := h02 10 n k u (by omega) hu
    have ha0 : (0 : ℤ) ≤ ((σ.1.1 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hb0 : (0 : ℤ) ≤ ((σ.1.2 : ℕ) : ℤ) := Nat.cast_nonneg _
    have ha0' : (0 : ℤ) ≤ ((σ.2.1 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hb0' : (0 : ℤ) ≤ ((σ.2.2 : ℕ) : ℤ) := Nat.cast_nonneg _
    have ha1 : ((σ.1.1 : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast ha
    have hb1 : ((σ.1.2 : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast hb
    have ha1' : ((σ.2.1 : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast ha'
    have hb1' : ((σ.2.2 : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast hb'
    set X : ℤ := 2 ^ m with hX
    set Y : ℤ := 2 ^ (2 * n) with hY
    have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
    have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num)
    have hp1 : (2 : ℤ) ^ (m + 2) = 4 * X := by rw [hX, pow_add]; norm_num; ring
    have hp2 : (2 : ℤ) ^ (2 * n + m + 3) = 8 * X * Y := by rw [hX, hY, show 2 * n + m + 3 = 2 * n + m + 3 from rfl]; ring
    have hp3 : (2 : ℤ) ^ (2 * (n + m + 2) + 1) = 32 * X * X * Y := by
      rw [hX, hY]; ring
    have hWY : |B2Level.Wn n k u| ≤ 20 * Y := by
      have : (2 : ℤ) ^ (2 * n + 1) = 2 * Y := by rw [hY]; ring
      calc |B2Level.Wn n k u| ≤ 10 * 2 ^ (2 * n + 1) := hW
        _ = 20 * Y := by rw [this]; ring
    have e1 : |2 * (((σ.1.1 : ℕ) : ℤ) - ((σ.1.2 : ℕ) : ℤ))| ≤ 2 * X := by
      rw [abs_mul, abs_two]
      have : |((σ.1.1 : ℕ) : ℤ) - ((σ.1.2 : ℕ) : ℤ)| ≤ X := by
        rw [abs_le]; constructor <;> linarith
      linarith
    have e2 : |(2 : ℤ) ^ (m + 2) * B2Level.Wn n k u| ≤ 80 * X * Y := by
      rw [abs_mul, hp1, abs_of_nonneg (by linarith : (0 : ℤ) ≤ 4 * X)]
      nlinarith
    have e3 : |(2 : ℤ) ^ (2 * n + m + 3) * (((σ.2.1 : ℕ) : ℤ) - ((σ.2.2 : ℕ) : ℤ))| ≤ 8 * X * Y * X := by
      rw [abs_mul, hp2, abs_of_nonneg (by nlinarith : (0 : ℤ) ≤ 8 * X * Y)]
      have : |((σ.2.1 : ℕ) : ℤ) - ((σ.2.2 : ℕ) : ℤ)| ≤ X := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_left this (by nlinarith)
    unfold B2Cons.freq
    have t := abs_add_le (2 * (((σ.1.1 : ℕ) : ℤ) - ((σ.1.2 : ℕ) : ℤ)) + (2 : ℤ) ^ (m + 2) * B2Level.Wn n k u)
      ((2 : ℤ) ^ (2 * n + m + 3) * (((σ.2.1 : ℕ) : ℤ) - ((σ.2.2 : ℕ) : ℤ)))
    have t2 := abs_add_le (2 * (((σ.1.1 : ℕ) : ℤ) - ((σ.1.2 : ℕ) : ℤ))) ((2 : ℤ) ^ (m + 2) * B2Level.Wn n k u)
    rw [hp3]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ X) (by linarith : (0 : ℤ) ≤ Y)]
  -- the main counts
  have hM1 : ∑ σ ∈ B2Cons.sig4 m, ∑ u ∈ B3Block.box 10 k,
      μ u * (if σ.1.1 = σ.1.2 ∧ σ.2.1 = σ.2.2 ∧ B2Level.Wn n k u = 0 then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ m) ^ 2 * B2Level.nuW 10 n k μ := by
    rw [Finset.sum_comm]
    have hc : ∀ u ∈ B3Block.box 10 k, ∑ σ ∈ B2Cons.sig4 m,
        μ u * (if σ.1.1 = σ.1.2 ∧ σ.2.1 = σ.2.2 ∧ B2Level.Wn n k u = 0 then (1 : ℝ) else 0) =
        μ u * (if B2Level.Wn n k u = 0 then ((2 : ℝ) ^ m) ^ 2 else 0) := by
      intro u _
      rw [← Finset.mul_sum, B2Cons.R03.count_diag m (B2Level.Wn n k u = 0)]
    rw [Finset.sum_congr rfl hc]
    unfold B2Level.nuW
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> ring
  have hM2 : ∑ σ ∈ B2Cons.sig4 m, ∑ u ∈ B3Block.box 10 k, μ u = (16 : ℝ) ^ m := by
    rw [Finset.sum_congr rfl (fun σ _ => hmass), Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((B2Cons.sig4 m).card : ℝ) = (16 : ℝ) ^ m := by
      rw [B2Cons.sig4, Finset.card_product, Finset.card_product, Finset.card_range]
      rw [show (16 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      push_cast
      ring
    exact hcard
  -- the bound at one denominator, summed over the fractions
  have hq : ∀ q ∈ Qs, ∑ h ∈ range q, B2Cons.fej m (2 * ((h : ℝ) / q + β)) *
        B2Cons.fej m (2 ^ (2 * n + m + 3) * ((h : ℝ) / q + β)) *
        T (B2Level.ang n k (2 ^ (m + 2) * ((h : ℝ) / q + β))) ≤
      ((16 : ℝ) ^ m)⁻¹ * ∑ σ ∈ B2Cons.sig4 m, ∑ u ∈ B3Block.box 10 k,
        μ u * (if (q : ℤ) ∣ B2Cons.freq n m k σ u then (q : ℝ) else 0) := by
    intro q hq'
    have hq1 : 1 ≤ q := hQs q hq'
    have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    simp only [h04]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.mul_sum]
    have hf := h01 q (B2Cons.freq n m k σ u) β hq1
    rw [hf]
    split_ifs with hd
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hqR (Real.cos_le_one _)) (hμ.nonneg u)
    · exact le_refl _
  -- the pointwise bound in the denominators, for each end and core
  have hpt : ∀ σ ∈ B2Cons.sig4 m, ∀ u ∈ B3Block.box 10 k,
      ∑ q ∈ Qs, (if (q : ℤ) ∣ B2Cons.freq n m k σ u then (q : ℝ) else 0) ≤
        (if σ.1.1 = σ.1.2 ∧ σ.2.1 = σ.2.2 ∧ B2Level.Wn n k u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0) +
          ((Qs.sup id : ℕ) : ℝ) * Td := by
    intro σ hσ u hu
    have hSTd : (0 : ℝ) ≤ ((Qs.sup id : ℕ) : ℝ) * Td := mul_nonneg (Nat.cast_nonneg _) hTd0
    have hS0 : (0 : ℝ) ≤ ∑ q ∈ Qs, (q : ℝ) := Finset.sum_nonneg fun q _ => Nat.cast_nonneg q
    have hite : (0 : ℝ) ≤ (if σ.1.1 = σ.1.2 ∧ σ.2.1 = σ.2.2 ∧ B2Level.Wn n k u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0) := by
      split_ifs
      · exact hS0
      · exact le_refl _
    have hσ' := hσ
    simp only [B2Cons.sig4, Finset.mem_product, Finset.mem_range] at hσ'
    obtain ⟨⟨ha, hb⟩, ⟨ha', hb'⟩⟩ := hσ'
    by_cases hf : B2Cons.freq n m k σ u = 0
    · -- the frequency vanishes: both ends diagonal and the core vanishes
      have hfz := hf
      unfold B2Cons.freq at hfz
      have ha1 : |((σ.1.1 : ℕ) : ℤ) - ((σ.1.2 : ℕ) : ℤ)| < 2 ^ m := by
        have h1 : ((σ.1.1 : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast ha
        have h2 : ((σ.1.2 : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast hb
        rw [abs_lt]; constructor <;> linarith [(Nat.cast_nonneg (σ.1.1) : (0 : ℤ) ≤ _), (Nat.cast_nonneg (σ.1.2) : (0 : ℤ) ≤ _)]
      have ha2 : |((σ.2.1 : ℕ) : ℤ) - ((σ.2.2 : ℕ) : ℤ)| < 2 ^ m := by
        have h1 : ((σ.2.1 : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast ha'
        have h2 : ((σ.2.2 : ℕ) : ℤ) < 2 ^ m := by exact_mod_cast hb'
        rw [abs_lt]; constructor <;> linarith [(Nat.cast_nonneg (σ.2.1) : (0 : ℤ) ≤ _), (Nat.cast_nonneg (σ.2.2) : (0 : ℤ) ≤ _)]
      obtain ⟨e1, e2, e3⟩ := h01R n m k u _ _ hk hu ha1 ha2 hfz
      have hA : σ.1.1 = σ.1.2 ∧ σ.2.1 = σ.2.2 ∧ B2Level.Wn n k u = 0 :=
        ⟨by omega, by omega, e3⟩
      rw [ite_eq_left hA]
      have hall : ∀ q ∈ Qs, (if (q : ℤ) ∣ B2Cons.freq n m k σ u then (q : ℝ) else 0) = (q : ℝ) := by
        intro q _
        rw [hf]
        simp
      rw [Finset.sum_congr rfl hall]
      linarith
    · -- the frequency is nonzero: few denominators divide it
      have hbd := hfreq_bd σ hσ u hu
      have hT := hTd _ hf hbd
      rw [← Finset.sum_filter]
      calc ∑ q ∈ Qs.filter (fun q : ℕ => (q : ℤ) ∣ B2Cons.freq n m k σ u), (q : ℝ)
          ≤ ∑ q ∈ Qs.filter (fun q : ℕ => (q : ℤ) ∣ B2Cons.freq n m k σ u), ((Qs.sup id : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro q hq'
            have hqS : q ≤ Qs.sup id := Finset.le_sup (f := id) (Finset.mem_filter.1 hq').1
            exact_mod_cast hqS
        _ = ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ B2Cons.freq n m k σ u)).card : ℝ) * ((Qs.sup id : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Td * ((Qs.sup id : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)
        _ = ((Qs.sup id : ℕ) : ℝ) * Td := mul_comm _ _
        _ ≤ _ := by linarith
  -- assemble
  have hfin : ∀ X : ℝ, X = X := fun _ => rfl
  calc ∑ q ∈ Qs, ∑ h ∈ range q, B2Cons.fej m (2 * ((h : ℝ) / q + β)) *
        B2Cons.fej m (2 ^ (2 * n + m + 3) * ((h : ℝ) / q + β)) *
        T (B2Level.ang n k (2 ^ (m + 2) * ((h : ℝ) / q + β)))
      ≤ ∑ q ∈ Qs, ((16 : ℝ) ^ m)⁻¹ * ∑ σ ∈ B2Cons.sig4 m, ∑ u ∈ B3Block.box 10 k,
        μ u * (if (q : ℤ) ∣ B2Cons.freq n m k σ u then (q : ℝ) else 0) := Finset.sum_le_sum hq
    _ = ((16 : ℝ) ^ m)⁻¹ * ∑ σ ∈ B2Cons.sig4 m, ∑ u ∈ B3Block.box 10 k,
        μ u * ∑ q ∈ Qs, (if (q : ℤ) ∣ B2Cons.freq n m k σ u then (q : ℝ) else 0) := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ((16 : ℝ) ^ m)⁻¹ * ∑ σ ∈ B2Cons.sig4 m, ∑ u ∈ B3Block.box 10 k,
        μ u * ((if σ.1.1 = σ.1.2 ∧ σ.2.1 = σ.2.2 ∧ B2Level.Wn n k u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0) +
          ((Qs.sup id : ℕ) : ℝ) * Td) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_left (hpt σ hσ u hu) (hμ.nonneg u)
    _ = ((16 : ℝ) ^ m)⁻¹ * ((∑ q ∈ Qs, (q : ℝ)) * (((2 : ℝ) ^ m) ^ 2 * B2Level.nuW 10 n k μ) +
          ((Qs.sup id : ℕ) : ℝ) * Td * ((16 : ℝ) ^ m)) := by
      congr 1
      have e : ∀ σ ∈ B2Cons.sig4 m, ∑ u ∈ B3Block.box 10 k,
          μ u * ((if σ.1.1 = σ.1.2 ∧ σ.2.1 = σ.2.2 ∧ B2Level.Wn n k u = 0 then ∑ q ∈ Qs, (q : ℝ) else 0) +
            ((Qs.sup id : ℕ) : ℝ) * Td) = ∑ u ∈ B3Block.box 10 k,
          ((∑ q ∈ Qs, (q : ℝ)) * (μ u * (if σ.1.1 = σ.1.2 ∧ σ.2.1 = σ.2.2 ∧ B2Level.Wn n k u = 0 then (1 : ℝ) else 0)) +
            ((Qs.sup id : ℕ) : ℝ) * Td * μ u) := by
        intro σ _
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl e]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hM1, hM2]
    _ = (∑ q ∈ Qs, (q : ℝ)) * (((2 : ℝ) ^ m)⁻¹ ^ 2 * B2Level.nuW 10 n k μ) + ((Qs.sup id : ℕ) : ℝ) * Td := by
      rw [show (16 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      have h2 : ((2 : ℝ) ^ m) ≠ 0 := by positivity
      field_simp
