import B2Level.SkelCarry

/-! # Skeleton, the sum over the Farey points: PF sections 3.1 to 3.4 -/

set_option linter.style.longLine false

open Finset B3Block
open B3High (I)

namespace B2Level

/-! ### Claim (3.2) with the numbers -/

lemma log_th1 : Real.log th1 = -(43536 / 100000) := by unfold th1; exact Real.log_exp _

lemma pen_nonneg (m : Fin 11 → ℕ) : 0 ≤ pen m := mul_nonneg (Nat.cast_nonneg _) (charge_nonneg _)

lemma pen_ub (J : AllItems) (n : ℕ) (m : Fin 11 → ℕ) (hm : m ∈ types 10 n) : pen m ≤ 13 / 10 * n := by
  unfold pen
  rw [sum_of_mem_types hm, mul_comm]
  exact mul_le_mul_of_nonneg_right (charge_le J _) (Nat.cast_nonneg n)

lemma pen_cen (J : AllItems) (n : ℕ) : pen (Pi.single (0 : Fin 11) n) ≤ 1 / 100 * n := by
  have hs : ∑ k, (Pi.single (0 : Fin 11) n : Fin 11 → ℕ) k = n := by simp
  have h := charge_single J (β := betaOf (Pi.single (0 : Fin 11) n)) fun k hk => by
    unfold betaOf; rw [Pi.single_eq_of_ne hk]; simp
  unfold pen
  rw [hs, mul_comm]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)

/-- The parameters: `η = 2·10⁻⁵`, `Ph = 1.3`, `g0 = 0.01`, `d = 0.045`, `c1 = 2·10⁻⁶`. -/
lemma farData (J : AllItems) : FarData 10 f2 pen th1 (1 / 50000) (13 / 10) (1 / 100) (9 / 200) (1 / 500000) where
  f0 _ := abs_nonneg _
  th := th1_pos
  eta := by norm_num
  lad := ladHyp J
  pen0 := pen_nonneg
  Ph0 := by norm_num
  penub := pen_ub J
  pencen := pen_cen J
  hpos := by rw [log_th1]; norm_num
  gain1 := by norm_num
  gain2 := by rw [log_th1]; norm_num

/-- `θ = e^{-(h₁ - η)}`. -/
noncomputable def thE : ℝ := th1 * Real.exp (1 / 50000)

lemma thE_pos : 0 < thE := mul_pos th1_pos (Real.exp_pos _)

lemma thE_pow (n : ℕ) : thE ^ n = Real.exp (-(43534 / 100000) * (n : ℝ)) := by
  unfold thE th1
  rw [← Real.exp_add, ← Real.exp_natCast_mul]
  congr 1; ring

/-- `∑_M w_M T_M(x)` (not normalised). -/
noncomputable def totT {R : ℕ} (κ : Fin R → ℕ) (x : Fin (∑ i, κ i) → ℝ) : ℝ :=
  ∑ M ∈ tuples 10 κ, farW pen thE κ M * prodT κ (fun i => typeT (κ i) (M i)) x

lemma term_nonneg {R : ℕ} {κ : Fin R → ℕ} {M : Fin R → Fin (10 + 1) → ℕ} (hM : M ∈ tuples 10 κ) (x : Fin (∑ i, κ i) → ℝ) :
    0 ≤ farW pen thE κ M * prodT κ (fun i => typeT (κ i) (M i)) x :=
  mul_nonneg (farW_nonneg I thE_pos hM) (prodT_nonneg M x)

lemma totT_nonneg {R : ℕ} (κ : Fin R → ℕ) (x : Fin (∑ i, κ i) → ℝ) : 0 ≤ totT κ x :=
  Finset.sum_nonneg fun _ hM => term_nonneg hM x

/-- The loss in claim (3.2): `e^{-c1 n + 2 R ln V + C(k)}`. -/
noncomputable def lossE (R k : ℕ) : ℝ :=
  Real.exp (-(1 / 500000 * ((R * k : ℕ) : ℝ)) + 2 * ((R : ℝ) * Real.log (((k : ℝ) + 1) ^ 10)) + (Real.log 11 + 13 / 10) * k)

/-- PF 3.1 and 3.2: one point. -/
lemma point_le (J : AllItems) {N k R j : ℕ} (hk : 1 ≤ k) (hn : (∑ _i : Fin R, k) + 1 ≤ N) (hj : j ≤ ∑ _i : Fin R, k) {t : ℝ} (ht : 0 < t)
    (htN : 9 / 200 * (N : ℝ) ≤ -Real.log t) (α : ℝ) :
    Palprimes.Fprod 2 N α ≤ lossE R k * totT (fun _ : Fin R => k) (ang N (∑ _i : Fin R, k) α) +
      t⁻¹ ^ 3 * Palprimes.piK 2 N (Ico (N - j) N) α ^ 2 := by
  set κ : Fin R → ℕ := fun _ => k with hκ
  set x := ang N (∑ i, κ i) α with hx
  obtain ⟨hF, hG⟩ := J.X02 J.X01 N (∑ i, κ i) α hn
  have hG := hG j hj
  set F := Fprod f2 x with hFdef
  have hF0 : 0 ≤ F := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hT0 := totT_nonneg κ x
  have hE0 : 0 < lossE R k := Real.exp_pos _
  set P := Palprimes.piK 2 N (Ico (N - j) N) α
  refine hF.trans ?_
  rcases lt_or_ge F t with hlt | hge
  · have h3 : 0 ≤ t⁻¹ ^ 3 * P ^ 2 := by positivity
    rcases hF0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact add_nonneg (mul_nonneg hE0.le hT0) h3
    have hnat : ∑ i, κ i = R * k := by simp [κ]
    have hd : 9 / 200 * ((∑ i, κ i : ℕ) : ℝ) ≤ -Real.log F := by
      have h1 : ((∑ i, κ i : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.le_of_succ_le hn)
      have h2 := Real.log_le_log hpos hlt.le
      linarith
    obtain ⟨M, hM, hle⟩ := far_select (farData J) κ (fun _ => hk) (k : ℝ) (Nat.cast_nonneg k) (fun _ => le_rfl) x hpos hd
    have h4 : farW pen thE κ M * prodT κ (fun i => typeT (κ i) (M i)) x ≤ totT κ x :=
      Finset.single_le_sum (f := fun M => farW pen thE κ M * prodT κ (fun i => typeT (κ i) (M i)) x)
        (fun M hM => term_nonneg hM x) hM
    have h5 := hle.trans h4
    have e : Real.exp (1 / 500000 * ((∑ i, κ i : ℕ) : ℝ) - 2 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ 10)
        - (Real.log (((10 : ℕ) : ℝ) + 1) + 13 / 10) * (k : ℝ)) = (lossE R k)⁻¹ := by
      unfold lossE
      rw [← Real.exp_neg, hnat]
      congr 1
      simp only [hκ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring
    rw [e, ← div_eq_mul_inv, div_le_iff₀ hE0] at h5
    have h6 : F ≤ lossE R k * totT κ x := by linarith [mul_comm (totT κ x) (lossE R k)]
    linarith
  · have h1 : F ≤ t⁻¹ ^ 3 * P ^ 2 := by
      have h2 : t ^ 3 ≤ F ^ 3 := pow_le_pow_left₀ ht.le hge 3
      have h3 : F ^ 4 ≤ P ^ 2 := by
        calc F ^ 4 = (F ^ 2) ^ 2 := by ring
          _ ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) hG 2
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc F * t ^ 3 ≤ F * F ^ 3 := mul_le_mul_of_nonneg_left h2 hF0
        _ = F ^ 4 := by ring
        _ ≤ P ^ 2 := h3
    have h4 := mul_nonneg hE0.le hT0
    linarith

/-- PF 3.3: the sum of `∑ w_M T_M` over all points. -/
lemma sum_totT (J : AllItems) {N k R : ℕ} (hk : 1 ≤ k) (hn : (∑ _i : Fin R, k) ≤ N) (Qs : Finset ℕ) (β Td S Mq : ℝ)
    (hQ : ∀ q ∈ Qs, 1 ≤ q) (hTd : 0 ≤ Td)
    (hdiv : ∀ w : ℤ, w ≠ 0 → |w| ≤ ((10 : ℕ) : ℤ) * 2 ^ (2 * N + 1) → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td)
    (hS : ∑ q ∈ Qs, (q : ℝ) ≤ S) (hMq : ((Qs.sup id : ℕ) : ℝ) ≤ Mq) :
    ∑ q ∈ Qs, ∑ h ∈ range q, totT (fun _ : Fin R => k) (ang N (∑ _i : Fin R, k) ((h : ℝ) / q + β)) ≤
      (((k : ℝ) + 1) ^ 10) ^ R * (3 * 10 ^ 6 * ((k : ℝ) + 1) ^ 10) ^ R * (S * thE ^ (R * k) + Mq * Td) := by
  set κ : Fin R → ℕ := fun _ => k with hκ
  set n := ∑ i, κ i with hndef
  have hnat : n = R * k := by simp [hndef, κ]
  set V : ℝ := ((k : ℝ) + 1) ^ 10
  have hV1 : 1 ≤ V := one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  set b : ℝ := 3 * 10 ^ 6 * V
  have hb1 : 1 ≤ b := by simp only [b]; linarith
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hS
  have hM0 : 0 ≤ Mq := le_trans (Nat.cast_nonneg _) hMq
  have hO : ((0, 0) : ℤ × ℤ) ∈ relStates := by decide +kernel
  have hX : 0 ≤ S * thE ^ (R * k) + Mq * Td := add_nonneg (mul_nonneg hS0 (pow_pos thE_pos _).le) (mul_nonneg hM0 hTd)
  have each : ∀ M ∈ tuples 10 κ,
      farW pen thE κ M * ∑ q ∈ Qs, ∑ h ∈ range q, prodT κ (fun i => typeT (κ i) (M i)) (ang N n ((h : ℝ) / q + β)) ≤
        b ^ R * (S * thE ^ (R * k) + Mq * Td) := by
    intro M hM
    have hM' := mem_tuples.1 hM
    have hpair : IsPair 10 n (prodMu κ fun i => typeMu (κ i) (M i)) (prodT κ fun i => typeT (κ i) (M i)) :=
      I.P02 10 R κ _ _ fun i => I.P01 10 _ _ (hM' i)
    have hF := J.F03 J.F01 J.F02 10 N n _ _ hn hpair Qs β Td hQ hTd hdiv
    have hNe : ∀ i, 0 < Neff pen (κ i) (M i) := fun i => Neff_pos I pen (hM' i)
    have hw0 := farW_nonneg I (pen := pen) thE_pos hM
    have hw1 : farW pen thE κ M ≤ 1 := min_le_left _ _
    set nu := nuW 10 N n (prodMu κ fun i => typeMu (κ i) (M i))
    have hnu0 : 0 ≤ nu := Finset.sum_nonneg fun v _ => hpair.nonneg v
    have hnu : nu ≤ ∏ i, (b / Neff pen (κ i) (M i)) := by
      refine (nu_le J hn _ hpair.nonneg).trans ?_
      refine rowSum_prod J κ _ _ (fun i v => ?_) (fun i s hs => rowSum_type J hk (hM' i) s hs) (0, 0) hO
      unfold typeMu; positivity
    have hwn : farW pen thE κ M * nu ≤ b ^ R * thE ^ (R * k) := by
      calc farW pen thE κ M * nu ≤ (∏ i, (Neff pen (κ i) (M i) * thE ^ κ i)) * ∏ i, (b / Neff pen (κ i) (M i)) :=
            mul_le_mul (min_le_right _ _) hnu hnu0
              (Finset.prod_nonneg fun i _ => mul_nonneg (hNe i).le (pow_pos thE_pos _).le)
        _ = ∏ _i : Fin R, (b * thE ^ k) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            have := (hNe i).ne'
            simp only [hκ] at this ⊢
            field_simp
        _ = b ^ R * thE ^ (R * k) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm k R]
    have hbR : 1 ≤ b ^ R := one_le_pow₀ hb1
    have hsup : ((Qs.sup id : ℕ) : ℝ) * Td ≤ Mq * Td := mul_le_mul_of_nonneg_right hMq hTd
    calc _ ≤ farW pen thE κ M * ((∑ q ∈ Qs, (q : ℝ)) * nu + ((Qs.sup id : ℕ) : ℝ) * Td) := mul_le_mul_of_nonneg_left hF hw0
      _ ≤ farW pen thE κ M * (S * nu + Mq * Td) := by gcongr
      _ = S * (farW pen thE κ M * nu) + farW pen thE κ M * (Mq * Td) := by ring
      _ ≤ S * (b ^ R * thE ^ (R * k)) + b ^ R * (Mq * Td) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hwn hS0) ?_
          exact mul_le_mul_of_nonneg_right (hw1.trans hbR) (mul_nonneg hM0 hTd)
      _ = _ := by ring
  have hswap : ∑ q ∈ Qs, ∑ h ∈ range q, totT κ (ang N n ((h : ℝ) / q + β)) =
      ∑ M ∈ tuples 10 κ, farW pen thE κ M *
        ∑ q ∈ Qs, ∑ h ∈ range q, prodT κ (fun i => typeT (κ i) (M i)) (ang N n ((h : ℝ) / q + β)) := by
    unfold totT
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm' (s := tuples 10 κ) (t := fun _ => Qs) (t' := Qs) (s' := fun _ => tuples 10 κ) (by tauto)]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
  rw [hswap]
  have hcard : ((tuples 10 κ).card : ℝ) ≤ V ^ R := by
    refine (card_tuples_le I κ).trans (le_of_eq ?_)
    simp [κ, V]
  calc _ ≤ ∑ _M ∈ tuples 10 κ, b ^ R * (S * thE ^ (R * k) + Mq * Td) := Finset.sum_le_sum each
    _ = ((tuples 10 κ).card : ℝ) * (b ^ R * (S * thE ^ (R * k) + Mq * Td)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V ^ R * (b ^ R * (S * thE ^ (R * k) + Mq * Td)) := by
        refine mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hX)
    _ = _ := by ring

/-- PF 3.4: all polynomial factors together. -/
lemma loss_le {R k : ℕ} (hk : 40 * Real.log ((k : ℝ) + 1) + Real.log (3 * 10 ^ 6) ≤ 1 / 10 ^ 6 * (k : ℝ)) :
    lossE R k * ((((k : ℝ) + 1) ^ 10) ^ R * (3 * 10 ^ 6 * ((k : ℝ) + 1) ^ 10) ^ R) ≤
      Real.exp (-(1 / 10 ^ 6) * ((R * k : ℕ) : ℝ) + (Real.log 11 + 13 / 10) * k) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e1 : (((k : ℝ) + 1) ^ 10) ^ R = Real.exp (R * (10 * Real.log ((k : ℝ) + 1))) := by
    rw [Real.exp_natCast_mul, show (10 : ℝ) * Real.log ((k : ℝ) + 1) = ((10 : ℕ) : ℝ) * Real.log ((k : ℝ) + 1) by norm_num,
      Real.exp_natCast_mul, Real.exp_log hk1]
  have e2 : ((3 : ℝ) * 10 ^ 6) ^ R = Real.exp (R * Real.log (3 * 10 ^ 6)) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [mul_pow (3 * 10 ^ 6 : ℝ), e1, e2, ← Real.exp_add, ← Real.exp_add]
  unfold lossE
  rw [← Real.exp_add, Real.exp_le_exp, Real.log_pow]
  have h := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
  push_cast
  nlinarith

/-- **PF Theorem 1**: the hypothesis `hTL` of `Palprimes.level_theta`. -/
theorem tl1 (J : AllItems) : TL1B2 := by
  classical
  obtain ⟨k, hk1, hk⟩ := J.K01
  obtain ⟨Ce, hCe⟩ := Palprimes.card_divisors_le_rpow (1 / 10 ^ 8) (by norm_num)
  have hCe0 : 0 ≤ Ce := by
    have := hCe 1 le_rfl
    simp at this; linarith
  set A : ℝ := (Real.log 11 + 13 / 10) * k with hA
  set B : ℝ := (2 : ℝ) ^ (1 + Palprimes.thetaB 2) with hB
  obtain ⟨N₀, hN₀⟩ := J.K03 A (Real.exp ((k : ℝ) + 1)) Ce B k hCe0 (by positivity)
  refine ⟨max N₀ (3 * k + 3), fun N hN R0 hRY hRx Qs hQs β => ?_⟩
  have hNN : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNk : 3 * k + 3 ≤ N := le_trans (le_max_right _ _) hN
  rw [Nat.cast_ofNat] at hRY hRx ⊢
  set Y : ℝ := (2 : ℝ) ^ N with hY
  have hY0 : 0 < Y := by positivity
  have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have hR1 : (1 : ℝ) ≤ R0 := le_trans (Real.one_le_rpow hY1 (by norm_num)) hRY
  have hR1' : 1 ≤ R0 := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < R0 := by linarith
  -- the block structure
  set R := (N - 1) / k with hR
  have hdm := Nat.div_add_mod (N - 1) k
  have hmod := Nat.mod_lt (N - 1) (show 0 < k by omega)
  rw [← hR] at hdm
  have hnat : (∑ _i : Fin R, k) = R * k := by simp
  have hcomm : k * R = R * k := mul_comm _ _
  have hn1 : (∑ _i : Fin R, k) + 1 ≤ N := by rw [hnat]; omega
  have hnk : N ≤ R * k + k := by omega
  -- the large sieve positions
  set j := Nat.log 2 R0 with hj
  have hjl : 2 ^ j ≤ R0 := Nat.pow_log_le_self 2 (by omega)
  have hju : R0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) R0
  have hjl' : (2 : ℝ) ^ j ≤ R0 := by exact_mod_cast hjl
  have hju' : (R0 : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hju
  have hjk : j + k ≤ N := J.K04 N j k (hjl'.trans hRx) hNk
  have hjn : j ≤ ∑ _i : Fin R, k := by rw [hnat]; omega
  -- the cut
  set t : ℝ := (R0 : ℝ) ^ (-Palprimes.thetaB 2 / 3) * Y ^ (2 * kap0) with ht
  have ht0 : 0 < t := mul_pos (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hY0 _)
  have hpt := fun α => point_le J hk1 hn1 hjn ht0 (J.K05 N R0 hRY) α
  -- the two sums
  set Td : ℝ := Ce * (10 * (2 : ℝ) ^ (2 * N + 1)) ^ (1 / 10 ^ 8 : ℝ) with hTd
  have hTd0 : 0 ≤ Td := by positivity
  have hQ1 : ∀ q ∈ Qs, 1 ≤ q := fun q hq => le_trans hR1' (hQs q hq).1
  have hdiv : ∀ w : ℤ, w ≠ 0 → |w| ≤ ((10 : ℕ) : ℤ) * 2 ^ (2 * N + 1) →
      ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td := by
    intro w hw hwle
    have h1 : ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ (w.natAbs.divisors.card : ℝ) := by
      exact_mod_cast Palprimes.card_filter_dvd_le_divisors Qs (fun q hq => hQ1 q hq) w hw
    have hw1 : 1 ≤ w.natAbs := Int.natAbs_pos.2 hw
    have h3 : (w.natAbs : ℝ) ≤ 10 * (2 : ℝ) ^ (2 * N + 1) := by
      have h4 : ((w.natAbs : ℕ) : ℤ) ≤ ((10 * 2 ^ (2 * N + 1) : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; push_cast; exact hwle
      exact_mod_cast Int.ofNat_le.1 h4
    refine h1.trans ((hCe _ hw1).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by norm_num)) hCe0
  have hsub : Qs ⊆ Icc R0 (2 * R0) := fun q hq => Finset.mem_Icc.2 ⟨(hQs q hq).1, (hQs q hq).2.1⟩
  have hS : ∑ q ∈ Qs, (q : ℝ) ≤ 4 * (R0 : ℝ) ^ 2 := by
    have hc : (Qs.card : ℝ) ≤ 2 * R0 := by
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      exact_mod_cast (by omega : Qs.card ≤ 2 * R0)
    calc ∑ q ∈ Qs, (q : ℝ) ≤ ∑ _q ∈ Qs, 2 * (R0 : ℝ) := Finset.sum_le_sum fun q hq => by exact_mod_cast (hQs q hq).2.1
      _ = Qs.card * (2 * (R0 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * R0 * (2 * (R0 : ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have hMq : ((Qs.sup id : ℕ) : ℝ) ≤ 2 * R0 := by
    exact_mod_cast Finset.sup_le fun q hq => (hQs q hq).2.1
  have hsum := sum_totT J hk1 (by omega : (∑ _i : Fin R, k) ≤ N) Qs β Td _ _ hQ1 hTd0 hdiv hS hMq
  have hls := Palprimes.ls_bound 2 N le_rfl (Ico (N - j) N) ∅ (fun a ha => by simp [mem_Ico] at ha ⊢; omega)
    (by simp) (by simp) (N - j) j (fun a ha => by simp [mem_Ico] at ha; omega)
    (by simp; omega) R0 hR1' Qs hQs β
  have hNj : N - (N - j) = j := by omega
  simp only [Palprimes.piK_empty, mul_one, Finset.card_empty, pow_zero, inv_one, Nat.card_Ico, hNj] at hls
  have hin := Palprimes.inner_term_le 2 le_rfl N j (by omega) (R0 : ℝ) hR1 (by rw [Nat.cast_ofNat]; exact hjl')
    (by rw [Nat.cast_ofNat]; exact hju') Y kap0 hY0
  have hE0 : 0 < lossE R k := Real.exp_pos _
  -- small points
  have hsmall : lossE R k * ∑ q ∈ Qs, ∑ h ∈ range q, totT (fun _ : Fin R => k) (ang N (∑ _i : Fin R, k) ((h : ℝ) / q + β)) ≤
      R0 * (Real.exp (-(1 / 10 ^ 6) * ((R * k : ℕ) : ℝ) + A) * (4 * Real.exp ((k : ℝ) + 1) + 2 * Td)) := by
    have hdiag := J.K02 N (R * k) k R0 hR0 hRx hnk
    rw [← thE_pow] at hdiag
    have h1 : 4 * (R0 : ℝ) ^ 2 * thE ^ (R * k) + 2 * R0 * Td ≤ R0 * (4 * Real.exp ((k : ℝ) + 1) + 2 * Td) := by
      have := mul_le_mul_of_nonneg_left hdiag (by positivity : (0 : ℝ) ≤ 4 * R0)
      nlinarith
    have h0 : 0 ≤ 4 * (R0 : ℝ) ^ 2 * thE ^ (R * k) + 2 * R0 * Td :=
      add_nonneg (mul_nonneg (by positivity) (pow_pos thE_pos _).le) (by positivity)
    calc _ ≤ lossE R k * _ := mul_le_mul_of_nonneg_left hsum hE0.le
      _ = lossE R k * ((((k : ℝ) + 1) ^ 10) ^ R * (3 * 10 ^ 6 * ((k : ℝ) + 1) ^ 10) ^ R) *
            (4 * (R0 : ℝ) ^ 2 * thE ^ (R * k) + 2 * R0 * Td) := by ring
      _ ≤ Real.exp (-(1 / 10 ^ 6) * ((R * k : ℕ) : ℝ) + A) * (4 * (R0 : ℝ) ^ 2 * thE ^ (R * k) + 2 * R0 * Td) :=
          mul_le_mul_of_nonneg_right (loss_le hk) h0
      _ ≤ Real.exp (-(1 / 10 ^ 6) * ((R * k : ℕ) : ℝ) + A) * (R0 * (4 * Real.exp ((k : ℝ) + 1) + 2 * Td)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := by ring
  -- large points
  have hlarge : t⁻¹ ^ 3 * ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, Palprimes.piK 2 N (Ico (N - j) N) ((h : ℝ) / q + β) ^ 2 ≤
      R0 * ((32 * (N : ℝ) + 18) * B * Y ^ (-(6 * kap0))) := by
    have h3 : 0 ≤ t⁻¹ ^ 3 := by positivity
    refine (mul_le_mul_of_nonneg_left hls h3).trans (hin.trans (le_of_eq ?_))
    rw [hB, Nat.cast_ofNat]
    ring
  have hfin := hN₀ N hNN (R * k) hnk
  calc ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, Palprimes.Fprod 2 N ((h : ℝ) / q + β)
      ≤ ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, (lossE R k * totT (fun _ : Fin R => k) (ang N (∑ _i : Fin R, k) ((h : ℝ) / q + β)) +
          t⁻¹ ^ 3 * Palprimes.piK 2 N (Ico (N - j) N) ((h : ℝ) / q + β) ^ 2) :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun h _ => hpt _
    _ = lossE R k * ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, totT (fun _ : Fin R => k) (ang N (∑ _i : Fin R, k) ((h : ℝ) / q + β)) +
          t⁻¹ ^ 3 * ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, Palprimes.piK 2 N (Ico (N - j) N) ((h : ℝ) / q + β) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ lossE R k * ∑ q ∈ Qs, ∑ h ∈ range q, totT (fun _ : Fin R => k) (ang N (∑ _i : Fin R, k) ((h : ℝ) / q + β)) +
          t⁻¹ ^ 3 * ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, Palprimes.piK 2 N (Ico (N - j) N) ((h : ℝ) / q + β) ^ 2 := by
        refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) hE0.le) le_rfl
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => totT_nonneg _ _
    _ ≤ R0 * (Real.exp (-(1 / 10 ^ 6) * ((R * k : ℕ) : ℝ) + A) * (4 * Real.exp ((k : ℝ) + 1) + 2 * Td)) +
          R0 * ((32 * (N : ℝ) + 18) * B * Y ^ (-(6 * kap0))) := add_le_add hsmall hlarge
    _ = R0 * (Real.exp (-(1 / 10 ^ 6) * ((R * k : ℕ) : ℝ) + A) * (4 * Real.exp ((k : ℝ) + 1) + 2 * Td) +
          (32 * (N : ℝ) + 18) * B * Y ^ (-(6 * kap0))) := by ring
    _ ≤ R0 * Y ^ (-kap0) := mul_le_mul_of_nonneg_left hfin hR0.le

end B2Level
