import B4Level.Statements
import Omega3.Items.L15
import Palprimes.TL1.Asymp

set_option maxHeartbeats 1000000 in
theorem B4Level.itemL01 : B4Level.ItemL01 := by
  intro hg_item θ κ hθpos _hθhalf hκ hK hSS
  rcases hg_item with ⟨hg, hg0, hg1, _, _⟩
  classical
  set b : ℕ := 4
  set g : ℕ → ℝ := B4Level.g4
  have hb2 : 2 ≤ b := by norm_num [b]
  have hb0 : (0 : ℝ) < b := by norm_num [b]
  have hb1 : (1 : ℝ) < b := by norm_num [b]
  -- constants
  set η : ℝ := min (κ / (4 * θ)) 1 with hηdef
  have hηpos : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηk : η ≤ κ / (4 * θ) := min_le_left _ _
  obtain ⟨C3, hC3⟩ := Palprimes.three_pow_omega_le_rpow η hηpos
  have hC30 : 0 ≤ C3 := by
    have := hC3 1 le_rfl
    simp at this
    linarith
  obtain ⟨D₀, hD₀⟩ := hSS (κ / (4 * θ)) (by positivity)
  set c₅ : ℝ := κ / (2 * θ) with hc₅
  have hc₅pos : 0 < c₅ := by positivity
  set ρ₂ : ℝ := (2 : ℝ) ^ (-c₅) with hρ₂
  have hρ₂0 : 0 < ρ₂ := by positivity
  have hρ₂1 : ρ₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set Bc : ℝ := (b : ℝ) ^ 4 * ((b : ℝ) + 1) ^ 2 with hBc
  have hBcpos : 0 < Bc := by positivity
  set cK : ℝ := g 0 * g 1 / Bc with hcK
  have hcKpos : 0 < cK := by positivity
  set lnb : ℝ := Real.log b with hlnb
  have hlnbpos : 0 < lnb := Real.log_pos hb1
  set m : ℕ := ⌈(2 * lnb + 1) / cK⌉₊ + 1 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hmc : 2 * lnb + 1 ≤ cK * m := by
    have h1 : (2 * lnb + 1) / cK ≤ (⌈(2 * lnb + 1) / cK⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 * lnb + 1) / cK⌉₊ : ℝ) ≤ m := by rw [hmdef]; push_cast; linarith
    rw [div_le_iff₀ hcKpos] at h1
    nlinarith
  set ρ₄ : ℝ := max (Real.exp (-1)) ρ₂ with hρ₄
  have hρ₄pos : 0 < ρ₄ := lt_of_lt_of_le (Real.exp_pos (-1)) (le_max_left _ _)
  have hρ₄1 : ρ₄ < 1 := max_lt
    (by have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this) hρ₂1
  set Kt : ℝ := C3 * Real.exp (3 * cK * m) + C3 * (2 : ℝ) ^ η / (1 - ρ₂) with hKt
  have hKt0 : 0 ≤ Kt := by
    have : 0 < 1 - ρ₂ := by linarith
    positivity
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (2 * D₀) hb1
  set a : ℝ := -Real.log ρ₄ with ha
  have hapos : 0 < a := neg_pos.mpr (Real.log_neg hρ₄pos hρ₄1)
  set c : ℝ := a / (4 * (m : ℝ)) with hc
  have hcpos : 0 < c := by positivity
  set B : ℝ := max 0 (Real.log (Kt * Real.exp a + 1)) with hB
  have hB0 : 0 ≤ B := le_max_left _ _
  set N_log : ℕ := ⌈(B / c) ^ 2 / lnb⌉₊ with hN_log
  set Lr : ℕ := max 1 L₀ with hLr
  refine ⟨c, hcpos, max (max 3 (m * Lr * (m * Lr))) N_log, ?_⟩
  intro N hN k _hk
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hNmL : m * Lr * (m * Lr) ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hNNlog : N_log ≤ N := le_trans (le_max_right _ _) hN
  set r := Nat.sqrt N with hr
  set L₁ := r / m with hL₁
  have hmLr : m * Lr ≤ r := Nat.le_sqrt.2 hNmL
  have hLrL : Lr ≤ L₁ := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hmLr)
  have hL1 : 1 ≤ L₁ := le_trans (le_max_left _ _) hLrL
  have hLL₀ : L₀ ≤ L₁ := le_trans (le_max_right _ _) hLrL
  set Q₁ : ℕ := b ^ L₁ with hQ₁
  have hQ₁R : ((Q₁ : ℕ) : ℝ) = Real.exp (L₁ * lnb) := by
    rw [hQ₁, Nat.cast_pow, Real.exp_natCast_mul, Real.exp_log hb0]
  have hD₀Q : 2 * D₀ < (Q₁ : ℝ) := by
    calc
      2 * D₀ < (b : ℝ) ^ L₀ := hL₀
      _ ≤ (b : ℝ) ^ L₁ := pow_le_pow_right₀ hb1.le hLL₀
      _ = (Q₁ : ℝ) := by rw [hQ₁, Nat.cast_pow]
  set x := Omega3.xx b N with hx
  have hx1 : 1 ≤ x := by rw [hx]; unfold Omega3.xx; exact one_le_pow₀ hb1.le
  set Y := ⌊x ^ θ⌋₊ with hY
  have hY1 : 1 ≤ Y := Nat.one_le_floor_iff _ |>.2 (Real.one_le_rpow hx1 hθpos.le)
  have hYx : (Y : ℝ) ≤ x ^ θ := Nat.floor_le (by positivity)
  set β : ℝ := (k : ℝ) / (Palprimes.bigB b : ℝ) with hβ
  have hL1f : ∀ d, 0 ≤ Omega3.L1farey b g N d β :=
    fun d => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set E : ℝ := Real.exp (-(g 0 * g 1) * (((N - 2) / L₁ : ℕ) : ℝ) / Bc) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set S := (Finset.Icc 2 Y).filter (fun q => Nat.Coprime q (Palprimes.bigB b)) with hS
  set w : ℕ → ℝ := fun q =>
    (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q * Omega3.L1farey b g N q β with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => mul_nonneg (by positivity) (hL1f q)
  have hFW : Omega3.FareyW b g N Y β = ∑ q ∈ S, w q := rfl
  -- small moduli
  have hsmall : ∑ q ∈ S.filter (fun q => q < Q₁), w q ≤ (Q₁ : ℝ) * (C3 * Q₁ * E) := by
    have hpt : ∀ q ∈ S.filter (fun q => q < Q₁), w q ≤ C3 * Q₁ * E := by
      intro q hq
      simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hq
      have hq1 : 1 ≤ q := by omega
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hsm := Omega3.L15_small b g hb2 hg hK N q L₁ k hN3 hq.1.1.1 hq.2 hL1 hq.1.2
      have h3 := hC3 q hq1
      have hqη : (q : ℝ) ^ η ≤ q :=
        Palprimes.rpow_le_self_of_one_le _ _ (by exact_mod_cast hq1) hηpos.le hη1
      have hqQ : (q : ℝ) ≤ Q₁ := by exact_mod_cast hq.2.le
      calc
        w q ≤ (C3 * (q : ℝ) ^ η / q) * (q * E) := by
          apply mul_le_mul (div_le_div_of_nonneg_right h3 hqpos.le) hsm (hL1f q) (by positivity)
        _ = C3 * (q : ℝ) ^ η * E := by field_simp
        _ ≤ C3 * Q₁ * E := by
          apply mul_le_mul_of_nonneg_right _ hE0
          exact mul_le_mul_of_nonneg_left (hqη.trans hqQ) hC30
    calc
      _ ≤ ∑ _q ∈ S.filter (fun q => q < Q₁), C3 * Q₁ * E := Finset.sum_le_sum hpt
      _ ≤ ∑ _q ∈ Finset.range Q₁, C3 * Q₁ * E := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq; simp only [Finset.mem_filter] at hq; exact Finset.mem_range.2 hq.2
          · intro _ _ _; positivity
      _ = (Q₁ : ℝ) * (C3 * Q₁ * E) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- middle and window moduli
  set i₀ := Nat.log 2 Q₁ with hi₀
  set I := Nat.log 2 Y + 1 with hI
  have hmaps : ∀ q ∈ S.filter (fun q => ¬ q < Q₁), Nat.log 2 q ∈ Finset.Ico i₀ I := by
    intro q hq
    simp only [hS, Finset.mem_filter, Finset.mem_Icc, not_lt] at hq
    simp only [Finset.mem_Ico]
    exact ⟨Nat.log_mono_right hq.2, Nat.lt_succ_of_le (Nat.log_mono_right hq.1.1.2)⟩
  have hi₀L : L₁ ≤ i₀ := by
    have : Nat.log 2 (2 ^ L₁) ≤ Nat.log 2 Q₁ :=
      Nat.log_mono_right (Nat.pow_le_pow_left (by omega) L₁)
    rwa [Nat.log_pow (by norm_num)] at this
  have hfib : ∀ i ∈ Finset.Ico i₀ I,
      ∑ q ∈ (S.filter (fun q => ¬ q < Q₁)).filter (fun q => Nat.log 2 q = i), w q ≤
        C3 * (2 : ℝ) ^ η * ρ₂ ^ i := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have hsub : (S.filter (fun q => ¬ q < Q₁)).filter (fun q => Nat.log 2 q = i) ⊆
        (Finset.Ico (2 ^ i) (2 * 2 ^ i)).filter (fun d => Nat.Coprime d b) := by
      intro q hq
      simp only [hS, Finset.mem_filter, Finset.mem_Icc, not_lt] at hq
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hq0 : q ≠ 0 := by omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hq.2]; exact Nat.pow_log_le_self 2 hq0
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
        rw [hq.2, pow_succ] at this
        omega
      · exact Nat.Coprime.coprime_dvd_right
          (by unfold Palprimes.bigB; exact Nat.dvd_sub (dvd_pow_self b (by norm_num)) dvd_rfl)
          hq.1.1.2
    have hDlo : D₀ ≤ ((2 ^ i : ℕ) : ℝ) := by
      have h1 : Q₁ < 2 ^ (i₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) Q₁
      have h2 : 2 ^ i₀ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi.1
      have h3 : (Q₁ : ℝ) < 2 * ((2 ^ i : ℕ) : ℝ) := by
        have : Q₁ < 2 * 2 ^ i := by rw [pow_succ] at h1; omega
        exact_mod_cast this
      linarith
    have hDhi : ((2 ^ i : ℕ) : ℝ) ≤ x ^ θ := by
      have h1 : 2 ^ i ≤ Y :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 (by omega))
      calc
        ((2 ^ i : ℕ) : ℝ) ≤ Y := by exact_mod_cast h1
        _ ≤ x ^ θ := hYx
    have hSSi := hD₀ N (2 ^ i) ⟨i, rfl⟩ hDlo hDhi β
    have hblk := Omega3.L15_block b g N i β C3 η (-κ / θ + κ / (4 * θ)) hC30 hηpos.le hC3 hL1f hSSi
      c₅ (by
        rw [hc₅]
        have : κ / (4 * θ) + (-κ / θ + κ / (4 * θ)) = -(κ / (2 * θ)) := by field_simp; ring
        linarith)
    calc
      _ ≤ ∑ q ∈ (Finset.Ico (2 ^ i) (2 * 2 ^ i)).filter (fun d => Nat.Coprime d b), w q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hw0 q)
      _ ≤ _ := hblk
  have hmid : ∑ q ∈ S.filter (fun q => ¬ q < Q₁), w q ≤ C3 * (2 : ℝ) ^ η / (1 - ρ₂) * ρ₂ ^ L₁ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc
      _ ≤ ∑ i ∈ Finset.Ico i₀ I, C3 * (2 : ℝ) ^ η * ρ₂ ^ i := Finset.sum_le_sum hfib
      _ = C3 * (2 : ℝ) ^ η * ∑ i ∈ Finset.Ico i₀ I, ρ₂ ^ i := by rw [Finset.mul_sum]
      _ ≤ C3 * (2 : ℝ) ^ η * (ρ₂ ^ i₀ / (1 - ρ₂)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hρ₂0.le hρ₂1) (by positivity)
      _ ≤ C3 * (2 : ℝ) ^ η * (ρ₂ ^ L₁ / (1 - ρ₂)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρ₂0.le hρ₂1.le hi₀L) (by linarith)
      _ = C3 * (2 : ℝ) ^ η / (1 - ρ₂) * ρ₂ ^ L₁ := by ring
  -- the small-moduli exponent
  have hsdiv : m * (r - 3) ≤ (N - 2) / L₁ := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : m * L₁ ≤ r := Nat.mul_div_le r m
    have h2 : r * r ≤ N := Nat.sqrt_le N
    have h3 := Omega3.L15_nat_aux r N hN3 h2
    calc
      m * (r - 3) * L₁ = (r - 3) * (m * L₁) := by ring
      _ ≤ (r - 3) * r := Nat.mul_le_mul_left _ h1
      _ ≤ N - 2 := h3
  have hLr' : L₁ ≤ r := Nat.div_le_self r m
  have hexpo : 2 * ((L₁ : ℝ) * lnb) + (-(g 0 * g 1) * (((N - 2) / L₁ : ℕ) : ℝ) / Bc) ≤
      3 * cK * m + -(L₁ : ℝ) := by
    have hs : ((m : ℝ) * ((r : ℝ) - 3)) ≤ (((N - 2) / L₁ : ℕ) : ℝ) := by
      have h1 : ((m * (r - 3) : ℕ) : ℝ) ≤ (((N - 2) / L₁ : ℕ) : ℝ) := by exact_mod_cast hsdiv
      have h2 : ((r : ℝ) - 3) ≤ ((r - 3 : ℕ) : ℝ) := by
        rcases Nat.lt_or_ge r 3 with h | h
        · have : (r : ℝ) < 3 := by exact_mod_cast h
          have : (0 : ℝ) ≤ ((r - 3 : ℕ) : ℝ) := by positivity
          linarith
        · rw [Nat.cast_sub h]; norm_num
      push_cast at h1
      nlinarith [(by positivity : (0 : ℝ) ≤ m)]
    have hcKs : -(g 0 * g 1) * (((N - 2) / L₁ : ℕ) : ℝ) / Bc = -cK * (((N - 2) / L₁ : ℕ) : ℝ) := by
      rw [hcK]; ring
    rw [hcKs]
    have hLrR : (L₁ : ℝ) ≤ r := by exact_mod_cast hLr'
    have h5 : cK * ((m : ℝ) * ((r : ℝ) - 3)) ≤ cK * (((N - 2) / L₁ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hs hcKpos.le
    have h6 : (2 * lnb + 1) * (r : ℝ) ≤ cK * m * r := mul_le_mul_of_nonneg_right hmc (by positivity)
    have h7 : (L₁ : ℝ) * lnb ≤ r * lnb := mul_le_mul_of_nonneg_right hLrR hlnbpos.le
    nlinarith
  have hsmall' : (Q₁ : ℝ) * (C3 * Q₁ * E) ≤ C3 * Real.exp (3 * cK * m) * Real.exp (-1) ^ L₁ := by
    have : (Q₁ : ℝ) * (C3 * Q₁ * E) = C3 * Real.exp (2 * ((L₁ : ℝ) * lnb) +
        (-(g 0 * g 1) * (((N - 2) / L₁ : ℕ) : ℝ) / Bc)) := by
      rw [hQ₁R, hE, Real.exp_add, show 2 * ((L₁ : ℝ) * lnb) = (L₁ : ℝ) * lnb + (L₁ : ℝ) * lnb by ring,
        Real.exp_add]
      ring
    rw [this, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC30
    apply Real.exp_le_exp.2
    linarith
  have hρ₄a : Real.exp (-1) ^ L₁ ≤ ρ₄ ^ L₁ :=
    pow_le_pow_left₀ (Real.exp_pos _).le (le_max_left _ _) L₁
  have hρ₄b : ρ₂ ^ L₁ ≤ ρ₄ ^ L₁ := pow_le_pow_left₀ hρ₂0.le (le_max_right _ _) L₁
  have htot : Omega3.FareyW b g N Y β ≤ Kt * ρ₄ ^ L₁ := by
    rw [hFW, ← Finset.sum_filter_add_sum_filter_not S (fun q => q < Q₁)]
    have h1 : 0 ≤ C3 * Real.exp (3 * cK * m) := by positivity
    have h2 : 0 ≤ C3 * (2 : ℝ) ^ η / (1 - ρ₂) := by
      have : 0 < 1 - ρ₂ := by linarith
      positivity
    calc
      _ ≤ C3 * Real.exp (3 * cK * m) * Real.exp (-1) ^ L₁ +
          C3 * (2 : ℝ) ^ η / (1 - ρ₂) * ρ₂ ^ L₁ := add_le_add (hsmall.trans hsmall') hmid
      _ ≤ C3 * Real.exp (3 * cK * m) * ρ₄ ^ L₁ + C3 * (2 : ℝ) ^ η / (1 - ρ₂) * ρ₄ ^ L₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hρ₄a h1) (mul_le_mul_of_nonneg_left hρ₄b h2)
      _ = Kt * ρ₄ ^ L₁ := by rw [hKt]; ring
  -- finish: exponential in √log x
  have hlogx : Real.log x = (2 * (N : ℝ) + 1) * lnb := by
    rw [hx]; unfold Omega3.xx; rw [Real.log_pow]; push_cast; ring
  have hNL : 2 * (N : ℝ) + 1 ≤ 2 * (m : ℝ) ^ 2 * ((L₁ : ℝ) + 1) ^ 2 := by
    have h1 : N < (r + 1) * (r + 1) := Nat.lt_succ_sqrt N
    have h2 : r < m * (L₁ + 1) := by
      have := Nat.lt_mul_div_succ r (by omega : 0 < m); rw [hL₁]; linarith
    have h3 : r + 1 ≤ m * (L₁ + 1) := h2
    have h4 : (r + 1) * (r + 1) ≤ (m * (L₁ + 1)) * (m * (L₁ + 1)) := Nat.mul_le_mul h3 h3
    have h5 : N + 1 ≤ (m * (L₁ + 1)) * (m * (L₁ + 1)) := by omega
    have h6 : ((N : ℝ) + 1) ≤ ((m : ℝ) * ((L₁ : ℝ) + 1)) * ((m : ℝ) * ((L₁ : ℝ) + 1)) := by
      exact_mod_cast h5
    nlinarith
  have hlnb2 : lnb < 2 := by
    rw [hlnb, show (b : ℝ) = 4 by norm_num [b], Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hsqrt_le : Real.sqrt (Real.log x) ≤ 2 * (m : ℝ) * ((L₁ : ℝ) + 1) := by
    have hsq : Real.log x ≤ (2 * (m : ℝ) * ((L₁ : ℝ) + 1)) ^ 2 := by
      rw [hlogx]
      have h1 : (2 * (N : ℝ) + 1) * lnb ≤ (2 * (m : ℝ) ^ 2 * ((L₁ : ℝ) + 1) ^ 2) * 2 :=
        mul_le_mul hNL hlnb2.le hlnbpos.le (by positivity)
      linarith
    calc
      Real.sqrt (Real.log x) ≤ Real.sqrt ((2 * (m : ℝ) * ((L₁ : ℝ) + 1)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = 2 * (m : ℝ) * ((L₁ : ℝ) + 1) := Real.sqrt_sq (by positivity)
  have hL1_ge : Real.sqrt (Real.log x) / (2 * (m : ℝ)) - 1 ≤ (L₁ : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have hρ₄_exp : ρ₄ ^ L₁ = Real.exp (-a * (L₁ : ℝ)) := by
    have h1 : ρ₄ = Real.exp (-a) := by rw [ha, neg_neg, Real.exp_log hρ₄pos]
    rw [h1, ← Real.exp_natCast_mul]
    congr 1
    ring
  have h_exp_le : Kt * ρ₄ ^ L₁ ≤ (Kt * Real.exp a) * Real.exp (-2 * c * Real.sqrt (Real.log x)) := by
    rw [hρ₄_exp]
    have hexp_arg : -a * (L₁ : ℝ) ≤ a + -(2 * c) * Real.sqrt (Real.log x) := by
      have hc2 : 2 * c = a / (2 * (m : ℝ)) := by rw [hc]; ring
      rw [hc2]
      have hmul := mul_le_mul_of_nonneg_left hL1_ge hapos.le
      have heq : a * (Real.sqrt (Real.log x) / (2 * (m : ℝ)) - 1) =
          a / (2 * (m : ℝ)) * Real.sqrt (Real.log x) - a := by ring
      linarith
    calc
      Kt * Real.exp (-a * (L₁ : ℝ)) ≤ Kt * Real.exp (a + -(2 * c) * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_arg) hKt0
      _ = (Kt * Real.exp a) * Real.exp (-2 * c * Real.sqrt (Real.log x)) := by
          rw [Real.exp_add]; ring
  have hB_le : B ≤ c * Real.sqrt (Real.log x) := by
    have hN_log : (B / c) ^ 2 ≤ Real.log x := by
      have h1 : (B / c) ^ 2 / lnb ≤ (N_log : ℝ) := Nat.le_ceil _
      have h2 : (N_log : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNNlog
      have h3 : (B / c) ^ 2 ≤ (N : ℝ) * lnb := (div_le_iff₀ hlnbpos).1 (h1.trans h2)
      have h4 : (N : ℝ) * lnb ≤ (2 * (N : ℝ) + 1) * lnb :=
        mul_le_mul_of_nonneg_right (by linarith) hlnbpos.le
      linarith [hlogx]
    have hsqrt_ge : B / c ≤ Real.sqrt (Real.log x) := by
      calc
        B / c = Real.sqrt ((B / c) ^ 2) := (Real.sqrt_sq (div_nonneg hB0 hcpos.le)).symm
        _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hN_log
    linarith [(div_le_iff₀ hcpos).1 hsqrt_ge]
  have hKt_le : Kt * Real.exp a ≤ Real.exp (c * Real.sqrt (Real.log x)) := by
    have hpos1 : 0 < Kt * Real.exp a + 1 := by positivity
    calc
      Kt * Real.exp a ≤ Kt * Real.exp a + 1 := by linarith
      _ = Real.exp (Real.log (Kt * Real.exp a + 1)) := (Real.exp_log hpos1).symm
      _ ≤ Real.exp B := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ Real.exp (c * Real.sqrt (Real.log x)) := Real.exp_le_exp.2 hB_le
  calc
    Omega3.FareyW 4 B4Level.g4 N ⌊Omega3.xx 4 N ^ θ⌋₊ ((k : ℝ) / (Palprimes.bigB 4 : ℝ))
      ≤ Kt * ρ₄ ^ L₁ := htot
    _ ≤ (Kt * Real.exp a) * Real.exp (-2 * c * Real.sqrt (Real.log x)) := h_exp_le
    _ ≤ Real.exp (c * Real.sqrt (Real.log x)) * Real.exp (-2 * c * Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_right hKt_le (Real.exp_pos _).le
    _ = Real.exp (-c * Real.sqrt (Real.log (Omega3.xx 4 N))) := by
        rw [← Real.exp_add, ← hx]
        congr 1
        ring
