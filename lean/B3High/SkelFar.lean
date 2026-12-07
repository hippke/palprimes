import B3High.SkelLad

/-! # Skeleton, far part: R sections 2.3 and 3 (adapted from `B3Block.SkelFar`: the weight vector may depend on the type) -/

set_option linter.style.longLine false

open Finset B3Block

namespace B3High

variable {H : ℕ}

/-- BT Lemma 1 + Lemma 3, (4.1), in exponential form. -/
lemma one_block {f : ℝ → ℝ} (hf : ∀ θ, 0 ≤ f θ) {θ₁ : ℝ} (hθ : 0 < θ₁) (pen : (Fin (H + 1) → ℕ) → ℝ)
    (hP : LadHyp H f pen θ₁) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∃ m ∈ types H n, Fprod f x ≤ (((n : ℝ) + 1) ^ H) ^ 2 * (θ₁ ^ n * Neff pen n m) ^ τ * typeT n m x := by
  set l := τ / 2
  set p := 1 / (1 - l)
  have hl1 : 0 < 1 - l := by simp only [l]; linarith
  have hp1 : 1 ≤ p := by rw [le_div_iff₀ hl1]; simp only [l]; linarith
  have hp2 : p ≤ 2 := by rw [div_le_iff₀ hl1]; simp only [l]; linarith
  have hlp : l = 1 - 1 / p := by simp [p]
  obtain ⟨z, hA, hB⟩ := hP p hp1 hp2
  set g : (Fin (H + 1) → ℕ) → ℝ := fun m => (θ₁ ^ n * Neff pen n m) ^ l * ‖typeS n m x‖
  obtain ⟨m, hm, hmax⟩ := (types H n).exists_max_image g (types_nonempty I n)
  refine ⟨m, hm, ?_⟩
  have hg0 : 0 ≤ g m := by
    have := Neff_pos I pen hm
    positivity
  have key : ∏ j, ‖trigP z (x j)‖ ≤ ((n : ℝ) + 1) ^ H * g m := by
    calc _ ≤ _ := I.T03 H n z x
      _ ≤ ∑ m' ∈ types H n, g m := Finset.sum_le_sum fun m' hm' => by
          by_cases hz : ∀ k, z k = 0 → m' k = 0
          · obtain ⟨φ, hφ, hN⟩ := hB m' (by rw [sum_of_mem_types hm']; omega) hz
            exact le_trans (mul_le_mul_of_nonneg_right (holder_weighted I hm' z φ pen hφ hθ hp1 hlp hN) (norm_nonneg _))
              (hmax m' hm')
          · push Not at hz
            obtain ⟨k, hk, hmk⟩ := hz
            rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, abs_zero, zero_pow hmk]), zero_mul, zero_mul]
            exact hg0
      _ = ((types H n).card : ℝ) * g m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (I.T02 H n) hg0
  have hG : 0 ≤ θ₁ ^ n * Neff pen n m := (mul_pos (pow_pos hθ n) (Neff_pos I pen hm)).le
  calc Fprod f x ≤ ∏ j, ‖trigP z (x j)‖ ^ 2 := Finset.prod_le_prod₀ (fun j _ => hf _) fun j _ => hA _
    _ = (∏ j, ‖trigP z (x j)‖) ^ 2 := by rw [Finset.prod_pow]
    _ ≤ (((n : ℝ) + 1) ^ H * g m) ^ 2 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) key 2
    _ = _ := by
      have : ((θ₁ ^ n * Neff pen n m) ^ l) ^ 2 = (θ₁ ^ n * Neff pen n m) ^ τ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hG]; congr 1; simp [l]
      simp only [g, mul_pow, this, typeT]; ring

/-- Parameters of the far part. -/
structure FarData (H : ℕ) (f : ℝ → ℝ) (pen : (Fin (H + 1) → ℕ) → ℝ) (θ₁ η h Ph : ℝ) : Prop where
  f0 : ∀ θ, 0 ≤ f θ
  th : 0 < θ₁
  eta : 0 < η
  h0 : 0 < h
  hth : Ph - h ≤ Real.log θ₁
  lad : LadHyp H f pen θ₁
  pen0 : ∀ m, 0 ≤ pen m
  Ph0 : 0 ≤ Ph
  penub : ∀ n, ∀ m ∈ types H n, pen m ≤ Ph * n

variable {f : ℝ → ℝ} {pen : (Fin (H + 1) → ℕ) → ℝ} {θ₁ η h Ph : ℝ}

lemma log_Neff_spread (P : FarData H f pen θ₁ η h Ph) {n : ℕ} {m m' : Fin (H + 1) → ℕ}
    (hm : m ∈ types H n) (hm' : m' ∈ types H n) :
    Real.log (Neff pen n m) - Real.log (Neff pen n m') ≤ (Real.log ((H : ℝ) + 1) + Ph) * n := by
  have e : ∀ m ∈ types H n, Real.log (Neff pen n m) = Real.log (clsN n m) - pen m := fun m hm => by
    unfold Neff
    rw [Real.log_mul (clsN_pos I hm).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [e m hm, e m' hm']
  have h1 : Real.log (clsN n m) ≤ n * Real.log ((H : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (clsN_pos I hm) (I.T11 H n m)
  have h2 := Real.log_nonneg (one_le_clsN I hm')
  have h3 := P.pen0 m
  have h4 := P.penub n m' hm'
  linarith

/-- BT Proposition 5 up to the division by `W`. -/
lemma far_select (P : FarData H f pen θ₁ η h Ph) {R : ℕ} (κ : Fin R → ℕ) (hκ1 : ∀ i, 1 ≤ κ i) (k : ℝ) (hk : 0 ≤ k)
    (hκ : ∀ i, (κ i : ℝ) ≤ k) (d : ℝ) (_hd0 : 0 ≤ d)
    (x : Fin (∑ i, κ i) → ℝ) (hF : 0 < Fprod f x) (hd : d * ((∑ i, κ i : ℕ) : ℝ) ≤ -Real.log (Fprod f x)) :
    ∃ M ∈ tuples H κ, Fprod f x * Real.exp (d * η / (h + η) * ((∑ i, κ i : ℕ) : ℝ)
        - 2 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ H) - (Real.log ((H : ℝ) + 1) + Ph) * k) ≤
      farW pen (θ₁ * Real.exp η) κ M * prodT κ (fun i => typeT (κ i) (M i)) x := by
  classical
  set θ := θ₁ * Real.exp η with hθdef
  have hθ : 0 < θ := mul_pos P.th (Real.exp_pos _)
  have hlogθ : Real.log θ = Real.log θ₁ + η := by
    rw [hθdef, Real.log_mul P.th.ne' (Real.exp_pos _).ne', Real.log_exp]
  set D := (Real.log ((H : ℝ) + 1) + Ph) * k
  have hlogH : 0 ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) H])
  have hD : 0 ≤ D := mul_nonneg (add_nonneg hlogH P.Ph0) hk
  have hFr := Fprod_restr κ f x
  have hFi0 : ∀ i, 0 ≤ Fprod f (restr κ x i) := fun i => Finset.prod_nonneg fun j _ => P.f0 _
  have hFi : ∀ i, 0 < Fprod f (restr κ x i) := fun i => by
    refine lt_of_le_of_ne (hFi0 i) fun h0 => ?_
    rw [hFr, Finset.prod_eq_zero (Finset.mem_univ i) h0.symm] at hF
    exact lt_irrefl _ hF
  have hlogF : Real.log (Fprod f x) = ∑ i, Real.log (Fprod f (restr κ x i)) := by
    rw [hFr, Real.log_prod fun i _ => (hFi i).ne']
  set t : Fin R → Finset (Fin (H + 1) → ℕ) := fun i =>
    (types H (κ i)).filter fun m => 0 < typeT (κ i) m (restr κ x i) with ht
  set a : Fin R → (Fin (H + 1) → ℕ) → ℝ := fun i m => Real.log (Neff pen (κ i) m) + κ i * Real.log θ with ha
  set b : Fin R → (Fin (H + 1) → ℕ) → ℝ := fun i m =>
    Real.log (typeT (κ i) m (restr κ x i)) - Real.log (Fprod f (restr κ x i)) with hb
  have htm : ∀ i m, m ∈ t i → m ∈ types H (κ i) ∧ 0 < typeT (κ i) m (restr κ x i) := fun i m hm => by
    simpa [ht] using hm
  have cen : ∀ i, (Pi.single (0 : Fin (H + 1)) (κ i) : Fin (H + 1) → ℕ) ∈ t i := fun i => by
    simp only [ht, Finset.mem_filter]
    refine ⟨(I.T07 H (κ i) (0 : Fin (H + 1))).1, ?_⟩
    rw [(I.T07 H (κ i) (0 : Fin (H + 1))).2.2]; exact one_pos
  set LV := ∑ i, Real.log (((κ i : ℝ) + 1) ^ H) with hLV
  have hLVi : ∀ i, 0 ≤ Real.log (((κ i : ℝ) + 1) ^ H) := fun i =>
    Real.log_nonneg (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (κ i)]))
  have hLV0 : 0 ≤ LV := Finset.sum_nonneg fun i _ => hLVi i
  set K : ℝ := ((∑ i, κ i : ℕ) : ℝ) with hKdef
  have hK : K = ∑ i, (κ i : ℝ) := by rw [hKdef]; push_cast; rfl
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  -- the two lower bounds
  have low1 : ∀ i τ, 0 ≤ τ → τ ≤ 1 → ∃ m ∈ t i,
      τ * κ i * η - 2 * Real.log (((κ i : ℝ) + 1) ^ H) ≤ b i m + τ * a i m := by
    intro i τ h0 h1
    obtain ⟨m, hm, hle⟩ := one_block P.f0 P.th pen P.lad (hκ1 i) (restr κ x i) h0 h1
    have hN := Neff_pos I pen hm
    have hV : (0 : ℝ) < ((κ i : ℝ) + 1) ^ H := by positivity
    have hG : 0 < θ₁ ^ κ i * Neff pen (κ i) m := mul_pos (pow_pos P.th _) hN
    have hGt : 0 < (θ₁ ^ κ i * Neff pen (κ i) m) ^ τ := Real.rpow_pos_of_pos hG _
    have hT : 0 < typeT (κ i) m (restr κ x i) := by
      refine lt_of_le_of_ne (by unfold typeT; positivity) fun h0 => ?_
      rw [← h0, mul_zero] at hle
      exact absurd (hFi i) (not_lt.2 hle)
    refine ⟨m, by simp [ht, hm, hT], ?_⟩
    have hlog := Real.log_le_log (hFi i) hle
    rw [Real.log_mul (by positivity) hT.ne', Real.log_mul (by positivity) hGt.ne', Real.log_pow _ 2,
      Real.log_rpow hG, Real.log_mul (pow_pos P.th _).ne' hN.ne', Real.log_pow θ₁ (κ i)] at hlog
    simp only [ha, hb, hlogθ]
    push_cast at hlog
    nlinarith
  have low2 : ∀ i τ, 0 ≤ τ → -Real.log (Fprod f (restr κ x i)) - τ * κ i * h ≤
      b i (Pi.single (0 : Fin (H + 1)) (κ i)) + τ * a i (Pi.single (0 : Fin (H + 1)) (κ i)) := by
    intro i τ h0
    have hmem := (I.T07 H (κ i) (0 : Fin (H + 1))).1
    have hN : -(Ph * κ i) ≤ Real.log (Neff pen (κ i) (Pi.single (0 : Fin (H + 1)) (κ i))) := by
      unfold Neff
      rw [(I.T07 H (κ i) (0 : Fin (H + 1))).2.1, one_mul, Real.log_exp]
      linarith [P.penub _ _ hmem]
    simp only [ha, hb, (I.T07 H (κ i) (0 : Fin (H + 1))).2.2, Real.log_one, hlogθ]
    have h3 : 0 ≤ τ * (κ i * (Real.log θ₁ + η + h - Ph)) :=
      mul_nonneg h0 (mul_nonneg (Nat.cast_nonneg _) (by linarith [P.hth, P.eta]))
    have h4 := mul_le_mul_of_nonneg_left hN h0
    nlinarith
  have hhe : 0 < h + η := add_pos P.h0 P.eta
  obtain ⟨M, hMt, hM⟩ := select I t a b (d * η / (h + η) * K - 2 * LV) D hD (fun i => ⟨_, cen i⟩)
    (by
      intro i m hm m' hm'
      have := log_Neff_spread P (htm i m hm).1 (htm i m' hm').1
      have h2 : (Real.log ((H : ℝ) + 1) + Ph) * (κ i : ℝ) ≤ D :=
        mul_le_mul_of_nonneg_left (hκ i) (add_nonneg hlogH P.Ph0)
      simp only [ha]; linarith)
    (by
      intro τ M h0 h1 hA
      rcases le_total d (τ * (h + η)) with hc | hc
      · have s1 : ∑ i, (τ * κ i * η - 2 * Real.log (((κ i : ℝ) + 1) ^ H)) ≤ ∑ i, (b i (M i) + τ * a i (M i)) :=
          Finset.sum_le_sum fun i _ => by
            obtain ⟨m, hm, hle⟩ := low1 i τ h0 h1
            exact hle.trans (hA.2 i m hm)
        have s2 : ∑ i, (τ * κ i * η - 2 * Real.log (((κ i : ℝ) + 1) ^ H)) = τ * K * η - 2 * LV := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← hK]
        have s3 : d * η / (h + η) ≤ τ * η := by
          rw [div_le_iff₀ hhe]; nlinarith [P.eta]
        nlinarith
      · have s1 : ∑ i, (-Real.log (Fprod f (restr κ x i)) - τ * κ i * h) ≤ ∑ i, (b i (M i) + τ * a i (M i)) :=
          Finset.sum_le_sum fun i _ => (low2 i τ h0).trans (hA.2 i _ (cen i))
        have s2 : ∑ i, (-Real.log (Fprod f (restr κ x i)) - τ * κ i * h) = -Real.log (Fprod f x) - τ * K * h := by
          rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← hlogF, ← Finset.sum_mul, ← Finset.mul_sum, ← hK]
        have s3 : d * η / (h + η) ≤ d - τ * h := by
          have : d * η / (h + η) = d - d / (h + η) * h := by field_simp; ring
          rw [this]
          have : τ ≤ d / (h + η) := by rw [le_div_iff₀ hhe]; exact hc
          nlinarith [P.h0]
        have s4 : d * η / (h + η) * K ≤ (d - τ * h) * K := mul_le_mul_of_nonneg_right s3 hK0
        linarith [s1, s2, s4, hd, hLV0, sub_mul d (τ * h) K, mul_right_comm τ K h])
  have hMty : ∀ i, M i ∈ types H (κ i) := fun i => (htm i _ (hMt i)).1
  refine ⟨M, by simpa [tuples, Fintype.mem_piFinset] using hMty, ?_⟩
  have hw : farW pen θ κ M = Real.exp (min 0 (∑ i, a i (M i))) := by
    unfold farW
    have : ∏ i, (Neff pen (κ i) (M i) * θ ^ κ i) = Real.exp (∑ i, a i (M i)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [ha]
      rw [Real.exp_add, Real.exp_log (Neff_pos I pen (hMty i)), ← Real.log_pow, Real.exp_log (pow_pos hθ _)]
    rw [this]
    rcases le_total 0 (∑ i, a i (M i)) with hc | hc
    · rw [min_eq_left hc, Real.exp_zero, min_eq_left (Real.one_le_exp hc)]
    · rw [min_eq_right hc, min_eq_right (Real.exp_le_one_iff.2 hc)]
  have hT : prodT κ (fun i => typeT (κ i) (M i)) x = Fprod f x * Real.exp (∑ i, b i (M i)) := by
    unfold prodT
    rw [Real.exp_sum, hFr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hb]
    rw [Real.exp_sub, Real.exp_log (htm i _ (hMt i)).2, Real.exp_log (hFi i), mul_div_cancel₀ _ (hFi i).ne']
  rw [hw, hT]
  calc _ ≤ Fprod f x * Real.exp (∑ i, b i (M i) + min 0 (∑ i, a i (M i))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hM) hF.le
    _ = _ := by rw [Real.exp_add]; ring

/-- BT Proposition 5. -/
lemma far_lower (P : FarData H f pen θ₁ η h Ph) {R : ℕ} (κ : Fin R → ℕ) (hκ1 : ∀ i, 1 ≤ κ i) (k : ℝ) (hk : 0 ≤ k)
    (hκ : ∀ i, (κ i : ℝ) ≤ k) (hW : 1 ≤ farTot (H := H) pen (θ₁ * Real.exp η) κ) (d : ℝ) (_hd0 : 0 ≤ d)
    (x : Fin (∑ i, κ i) → ℝ) (hF : 0 < Fprod f x) (hd : d * ((∑ i, κ i : ℕ) : ℝ) ≤ -Real.log (Fprod f x)) :
    Fprod f x * Real.exp (d * η / (h + η) * ((∑ i, κ i : ℕ) : ℝ)
        - 3 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ H) - (Real.log ((H : ℝ) + 1) + Ph) * k) ≤
      farT (H := H) pen (θ₁ * Real.exp η) κ x := by
  obtain ⟨M, hM, hle⟩ := far_select P κ hκ1 k hk hκ d _hd0 x hF hd
  have h2 := hle.trans (farT_ge I (mul_pos P.th (Real.exp_pos η)) hW hM x)
  rw [← div_le_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 2; ring

end B3High
