import B2Cons.Statements
import B2Level.Final
import Omega3.Items.Q03

/-! # Skeleton: sums of `GG n m` over fractions (adapted from `B2Level.SkelTL`) -/

set_option linter.style.longLine false

open Finset B3Block
open B3High (I)

namespace B2Cons

open B2Level (ang nuW Wn totT thE lossE kap0)

/-- The items of `B2Level`, all proved. -/
abbrev J : B2Level.AllItems := B2Level.allItems

lemma fej_nonneg (m : ℕ) (y : ℝ) : 0 ≤ fej m y := Finset.prod_nonneg fun _ _ => sq_nonneg _

lemma fej_le_one (m : ℕ) (y : ℝ) : fej m y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => Real.cos_sq_le_one _

/-- The two ends. -/
noncomputable def endF (n m : ℕ) (α : ℝ) : ℝ := fej m (2 * α) * fej m (2 ^ (2 * n + m + 3) * α)

lemma endF_nonneg (n m : ℕ) (α : ℝ) : 0 ≤ endF n m α := mul_nonneg (fej_nonneg _ _) (fej_nonneg _ _)

lemma endF_le_one (n m : ℕ) (α : ℝ) : endF n m α ≤ 1 :=
  (mul_le_of_le_one_left (fej_nonneg _ _) (fej_le_one _ _)).trans (fej_le_one _ _)

lemma GG_eq (n m : ℕ) (α : ℝ) : GG n m α = endF n m α * Palprimes.Fprod 2 n (2 ^ (m + 2) * α) := rfl

lemma GG_nonneg (n m : ℕ) (α : ℝ) : 0 ≤ GG n m α := mul_nonneg (endF_nonneg _ _ _) (Palprimes.Fprod_nonneg _ _ _)

/-- One point. -/
lemma point_GG {n m k R j : ℕ} (hk : 1 ≤ k) (hn : (∑ _i : Fin R, k) + 1 ≤ n) (hj : j ≤ ∑ _i : Fin R, k) {t : ℝ} (ht : 0 < t)
    (htN : 9 / 200 * (n : ℝ) ≤ -Real.log t) (α : ℝ) :
    GG n m α ≤ lossE R k * (endF n m α * totT (fun _ : Fin R => k) (ang n (∑ _i : Fin R, k) (2 ^ (m + 2) * α))) +
      t⁻¹ ^ 3 * Palprimes.piK 2 n (Ico (n - j) n) (2 ^ (m + 2) * α) ^ 2 := by
  have h := B2Level.point_le J hk hn hj ht htN (2 ^ (m + 2) * α)
  have h0 := endF_nonneg n m α
  have h1 := endF_le_one n m α
  have h2 : 0 ≤ t⁻¹ ^ 3 * Palprimes.piK 2 n (Ico (n - j) n) (2 ^ (m + 2) * α) ^ 2 := by positivity
  rw [GG_eq]
  have h3 := mul_le_mul_of_nonneg_left h h0
  have h4 := mul_le_of_le_one_left h2 h1
  linarith

/-- The sum of `∑ w_M T_M` times the ends over all fractions. -/
lemma sum_totG (A : AllItems) {n m k R : ℕ} (hk : 1 ≤ k) (hn : (∑ _i : Fin R, k) + 6 ≤ n) (Qs : Finset ℕ) (β Td S Mq : ℝ)
    (hQ : ∀ q ∈ Qs, 1 ≤ q) (hTd : 0 ≤ Td)
    (hdiv : ∀ w : ℤ, w ≠ 0 → |w| ≤ 10 * 2 ^ (2 * (n + m + 2) + 1) → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td)
    (hS : ∑ q ∈ Qs, (q : ℝ) ≤ S) (hMq : ((Qs.sup id : ℕ) : ℝ) ≤ Mq) :
    ∑ q ∈ Qs, ∑ h ∈ range q, endF n m ((h : ℝ) / q + β) *
        totT (fun _ : Fin R => k) (ang n (∑ _i : Fin R, k) (2 ^ (m + 2) * ((h : ℝ) / q + β))) ≤
      (((k : ℝ) + 1) ^ 10) ^ R * (3 * 10 ^ 6 * ((k : ℝ) + 1) ^ 10) ^ R *
        (S * (((2 : ℝ) ^ m)⁻¹ ^ 2 * thE ^ (R * k)) + Mq * Td) := by
  set κ : Fin R → ℕ := fun _ => k with hκ
  set nn := ∑ i, κ i with hndef
  set c : ℝ := ((2 : ℝ) ^ m)⁻¹ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set V : ℝ := ((k : ℝ) + 1) ^ 10
  have hV1 : 1 ≤ V := one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  set b : ℝ := 3 * 10 ^ 6 * V
  have hb1 : 1 ≤ b := by simp only [b]; linarith
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hS
  have hM0 : 0 ≤ Mq := le_trans (Nat.cast_nonneg _) hMq
  have hO : ((0, 0) : ℤ × ℤ) ∈ B2Level.relStates := by decide +kernel
  have hX : 0 ≤ S * (c * thE ^ (R * k)) + Mq * Td :=
    add_nonneg (mul_nonneg hS0 (mul_nonneg hc0 (pow_pos B2Level.thE_pos _).le)) (mul_nonneg hM0 hTd)
  have each : ∀ M ∈ tuples 10 κ,
      farW B2Level.pen thE κ M * ∑ q ∈ Qs, ∑ h ∈ range q, endF n m ((h : ℝ) / q + β) *
        prodT κ (fun i => typeT (κ i) (M i)) (ang n nn (2 ^ (m + 2) * ((h : ℝ) / q + β))) ≤
        b ^ R * (S * (c * thE ^ (R * k)) + Mq * Td) := by
    intro M hM
    have hM' := mem_tuples.1 hM
    have hpair : IsPair 10 nn (prodMu κ fun i => typeMu (κ i) (M i)) (prodT κ fun i => typeT (κ i) (M i)) :=
      I.P02 10 R κ _ _ fun i => I.P01 10 _ _ (hM' i)
    have hF := A.R03 J.F01 J.F02 A.R01 A.R02 A.R04 n m nn _ _ hn hpair Qs β Td hQ hTd hdiv
    have hNe : ∀ i, 0 < Neff B2Level.pen (κ i) (M i) := fun i => Neff_pos I B2Level.pen (hM' i)
    have hw0 := farW_nonneg I (pen := B2Level.pen) B2Level.thE_pos hM
    have hw1 : farW B2Level.pen thE κ M ≤ 1 := min_le_left _ _
    set nu := nuW 10 n nn (prodMu κ fun i => typeMu (κ i) (M i))
    have hnu0 : 0 ≤ nu := Finset.sum_nonneg fun v _ => hpair.nonneg v
    have hnu : nu ≤ ∏ i, (b / Neff B2Level.pen (κ i) (M i)) := by
      refine (B2Level.nu_le J (by omega) _ hpair.nonneg).trans ?_
      refine B2Level.rowSum_prod J κ _ _ (fun i v => ?_) (fun i s hs => B2Level.rowSum_type J hk (hM' i) s hs) (0, 0) hO
      unfold typeMu; positivity
    have hwn : farW B2Level.pen thE κ M * nu ≤ b ^ R * thE ^ (R * k) := by
      calc farW B2Level.pen thE κ M * nu
          ≤ (∏ i, (Neff B2Level.pen (κ i) (M i) * thE ^ κ i)) * ∏ i, (b / Neff B2Level.pen (κ i) (M i)) :=
            mul_le_mul (min_le_right _ _) hnu hnu0
              (Finset.prod_nonneg fun i _ => mul_nonneg (hNe i).le (pow_pos B2Level.thE_pos _).le)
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
    have hcn : 0 ≤ c * nu := mul_nonneg hc0 hnu0
    calc _ ≤ farW B2Level.pen thE κ M * ((∑ q ∈ Qs, (q : ℝ)) * (c * nu) + ((Qs.sup id : ℕ) : ℝ) * Td) :=
          mul_le_mul_of_nonneg_left hF hw0
      _ ≤ farW B2Level.pen thE κ M * (S * (c * nu) + Mq * Td) := by gcongr
      _ = S * (c * (farW B2Level.pen thE κ M * nu)) + farW B2Level.pen thE κ M * (Mq * Td) := by ring
      _ ≤ S * (c * (b ^ R * thE ^ (R * k))) + b ^ R * (Mq * Td) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn hc0) hS0) ?_
          exact mul_le_mul_of_nonneg_right (hw1.trans hbR) (mul_nonneg hM0 hTd)
      _ = _ := by ring
  have hswap : ∑ q ∈ Qs, ∑ h ∈ range q, endF n m ((h : ℝ) / q + β) * totT κ (ang n nn (2 ^ (m + 2) * ((h : ℝ) / q + β))) =
      ∑ M ∈ tuples 10 κ, farW B2Level.pen thE κ M *
        ∑ q ∈ Qs, ∑ h ∈ range q, endF n m ((h : ℝ) / q + β) *
          prodT κ (fun i => typeT (κ i) (M i)) (ang n nn (2 ^ (m + 2) * ((h : ℝ) / q + β))) := by
    unfold totT
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm' (s := tuples 10 κ) (t := fun _ => Qs) (t' := Qs) (s' := fun _ => tuples 10 κ) (by tauto)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun M _ => by ring
  rw [hswap]
  have hcard : ((tuples 10 κ).card : ℝ) ≤ V ^ R := by
    refine (card_tuples_le I κ).trans (le_of_eq ?_)
    simp [κ, V]
  calc _ ≤ ∑ _M ∈ tuples 10 κ, b ^ R * (S * (c * thE ^ (R * k)) + Mq * Td) := Finset.sum_le_sum each
    _ = ((tuples 10 κ).card : ℝ) * (b ^ R * (S * (c * thE ^ (R * k)) + Mq * Td)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V ^ R * (b ^ R * (S * (c * thE ^ (R * k)) + Mq * Td)) := by
        refine mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hX)
    _ = _ := by ring

/-- What is proved for the lengths `n`, `m` and the modulus size `R0`. -/
def TLAt (n m R0 : ℕ) : Prop :=
  (∀ Qs : Finset ℕ, (∀ q ∈ Qs, R0 ≤ q ∧ q ≤ 2 * R0 ∧ Nat.Coprime q 2) → ∀ β : ℝ,
    ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, GG n m ((h : ℝ) / q + β) ≤ R0 * ((2 : ℝ) ^ n) ^ (-kap0)) ∧
  ∑ p ∈ primesIn R0, ((p : ℝ) ^ 2)⁻¹ * ∑ h ∈ range (p ^ 2), GG n m ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ n) ^ (-kap0)

set_option maxHeartbeats 2000000 in
theorem tlAt (A : AllItems) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≤ n, ∀ R0 : ℕ, ((2 : ℝ) ^ n) ^ (47 / 100 : ℝ) ≤ R0 →
    (R0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ (2 * n + 1)) ^ (157 / 500 : ℝ) → (R0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ (4 / 5 : ℝ) →
    TLAt n m R0 := by
  classical
  obtain ⟨k, hk1, hk⟩ := J.K01
  obtain ⟨Ce, hCe⟩ := Palprimes.card_divisors_le_rpow (1 / (2 * 10 ^ 8)) (by norm_num)
  have hCe0 : 0 ≤ Ce := by
    have := hCe 1 le_rfl
    simp at this; linarith
  set Ac : ℝ := (Real.log 11 + 13 / 10) * k with hA
  set B : ℝ := (2 : ℝ) ^ (1 + Palprimes.thetaB 2) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨N₀, hN₀⟩ := J.K03 Ac (Real.exp (((k + 6 : ℕ) : ℝ) + 1)) (2 * Ce) B (k + 6) (by positivity) hB0
  refine ⟨max N₀ (5 * (k + 20)), fun n hN m hm R0 hRY hRx hR8 => ?_⟩
  have hNN : N₀ ≤ n := le_trans (le_max_left _ _) hN
  have hNk : 5 * (k + 20) ≤ n := le_trans (le_max_right _ _) hN
  set Y : ℝ := (2 : ℝ) ^ n with hY
  have hY0 : 0 < Y := by positivity
  have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num)
  -- R0 is large
  have hR8' : (8 : ℝ) ≤ R0 := by
    refine le_trans ?_ hRY
    calc (8 : ℝ) = ((2 : ℝ) ^ (100 : ℕ)) ^ (3 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ Y ^ (3 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      _ ≤ Y ^ (47 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hR1 : (1 : ℝ) ≤ R0 := by linarith
  have hR8n : 8 ≤ R0 := by exact_mod_cast hR8'
  have hR1' : 1 ≤ R0 := by omega
  have hR0 : (0 : ℝ) < R0 := by linarith
  -- the block structure
  set R := (n - 6) / k with hR
  have hdm := Nat.div_add_mod (n - 6) k
  have hmod := Nat.mod_lt (n - 6) (show 0 < k by omega)
  rw [← hR] at hdm
  have hnat : (∑ _i : Fin R, k) = R * k := by simp
  have hcomm : k * R = R * k := mul_comm _ _
  have hn6 : (∑ _i : Fin R, k) + 6 ≤ n := by rw [hnat]; omega
  have hnk : n ≤ R * k + (k + 6) := by omega
  -- the large sieve positions
  set j := Nat.log 2 R0 with hj
  have hjl : 2 ^ j ≤ R0 := Nat.pow_log_le_self 2 (by omega)
  have hju : R0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) R0
  have hjl' : (2 : ℝ) ^ j ≤ R0 := by exact_mod_cast hjl
  have hju' : (R0 : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hju
  have hj2 : 2 ≤ j := by
    by_contra hcon
    have : 2 ^ (j + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hj5 : 5 * j ≤ 4 * n := by
    have h1 : (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (4 / 5)) := by
      rw [Real.rpow_natCast, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact hjl'.trans hR8
    have h2 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
    have h3 : (5 * j : ℝ) ≤ 4 * n := by linarith
    exact_mod_cast h3
  have hjn : j ≤ ∑ _i : Fin R, k := by rw [hnat]; omega
  -- the cut
  set t : ℝ := (R0 : ℝ) ^ (-Palprimes.thetaB 2 / 3) * Y ^ (2 * kap0) with ht
  have ht0 : 0 < t := mul_pos (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hY0 _)
  have htN := J.K05 n R0 hRY
  have hpt : ∀ i ≤ j, ∀ α, _ := fun i hi α => point_GG (m := m) hk1 (by omega) (le_trans hi hjn) ht0 htN α
  set c : ℝ := ((2 : ℝ) ^ m)⁻¹ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  -- the diagonal
  have hdiag : R0 * (c * thE ^ (R * k)) ≤ Real.exp (((k + 6 : ℕ) : ℝ) + 1) := by
    have hle : R0 * c ≤ ((2 : ℝ) ^ (2 * n + 1)) ^ (157 / 500 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hRx hc0.le
      have h2 : ((2 : ℝ) ^ m) ^ 2 * c = 1 := by rw [hc, inv_pow, mul_inv_cancel₀ (by positivity)]
      calc (R0 : ℝ) * c ≤ _ := h1
        _ = ((2 : ℝ) ^ m) ^ 2 * c * ((2 : ℝ) ^ (2 * n + 1)) ^ (157 / 500 : ℝ) := by ring
        _ = _ := by rw [h2, one_mul]
    have h := J.K02 n (R * k) (k + 6) (R0 * c) (by positivity) hle hnk
    rw [← B2Level.thE_pow] at h
    linarith [mul_assoc (R0 : ℝ) c (thE ^ (R * k))]
  -- the divisor bound
  set Td : ℝ := Ce * (10 * (2 : ℝ) ^ (2 * n + 1)) ^ (1 / 10 ^ 8 : ℝ) with hTd
  have hTd0 : 0 ≤ Td := by positivity
  have hdiv : ∀ Qs : Finset ℕ, (∀ q ∈ Qs, 1 ≤ q) → ∀ w : ℤ, w ≠ 0 → |w| ≤ 10 * 2 ^ (2 * (n + m + 2) + 1) →
      ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td := by
    intro Qs hQ1 w hw hwle
    have h1 : ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ (w.natAbs.divisors.card : ℝ) := by
      exact_mod_cast Palprimes.card_filter_dvd_le_divisors Qs (fun q hq => hQ1 q hq) w hw
    have hw1 : 1 ≤ w.natAbs := Int.natAbs_pos.2 hw
    have h3 : (w.natAbs : ℝ) ≤ (10 * (2 : ℝ) ^ (2 * n + 1)) ^ 2 := by
      have h4 : ((w.natAbs : ℕ) : ℤ) ≤ ((10 * 2 ^ (2 * (n + m + 2) + 1) : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; push_cast; exact hwle
      have h5 : w.natAbs ≤ 10 * 2 ^ (2 * (n + m + 2) + 1) := Int.ofNat_le.1 h4
      have h6 : 2 ^ (2 * (n + m + 2) + 1) ≤ 2 ^ (4 * n + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h7 : w.natAbs ≤ (10 * 2 ^ (2 * n + 1)) ^ 2 := by
        have e : (10 * 2 ^ (2 * n + 1)) ^ 2 = 100 * 2 ^ (4 * n + 2) := by
          rw [mul_pow, ← pow_mul]; ring_nf
        have e2 : 2 ^ (4 * n + 5) = 8 * 2 ^ (4 * n + 2) := by rw [pow_add _ _ 5, pow_add _ _ 2]; ring
        rw [e]; omega
      exact_mod_cast h7
    refine h1.trans ((hCe _ hw1).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hCe0
    calc (w.natAbs : ℝ) ^ (1 / (2 * 10 ^ 8) : ℝ) ≤ ((10 * (2 : ℝ) ^ (2 * n + 1)) ^ 2) ^ (1 / (2 * 10 ^ 8) : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hE0 : 0 < lossE R k := Real.exp_pos _
  set W : ℝ := Real.exp (-(1 / 10 ^ 6) * ((R * k : ℕ) : ℝ) + Ac) with hW
  have hWp : 0 < W := Real.exp_pos _
  set L : ℝ := (32 * (n : ℝ) + 18) * B * Y ^ (-(6 * kap0)) with hL
  have hfin : W * (4 * Real.exp (((k + 6 : ℕ) : ℝ) + 1) + 4 * Td) + L ≤ Y ^ (-kap0) := by
    have h := hN₀ n hNN (R * k) hnk
    have e : 2 * (2 * Ce * (10 * (2 : ℝ) ^ (2 * n + 1)) ^ (1 / 10 ^ 8 : ℝ)) = 4 * Td := by rw [hTd]; ring
    rw [e] at h
    exact h
  -- small points, general
  have hsmall : ∀ (Qs : Finset ℕ) (β S Mq : ℝ), (∀ q ∈ Qs, 1 ≤ q) → ∑ q ∈ Qs, (q : ℝ) ≤ S → ((Qs.sup id : ℕ) : ℝ) ≤ Mq →
      lossE R k * ∑ q ∈ Qs, ∑ h ∈ range q, endF n m ((h : ℝ) / q + β) *
        totT (fun _ : Fin R => k) (ang n (∑ _i : Fin R, k) (2 ^ (m + 2) * ((h : ℝ) / q + β))) ≤
      W * (S * (c * thE ^ (R * k)) + Mq * Td) := by
    intro Qs β S Mq hQ1 hS hMq
    have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hS
    have hM0 : 0 ≤ Mq := le_trans (Nat.cast_nonneg _) hMq
    have h0 : 0 ≤ S * (c * thE ^ (R * k)) + Mq * Td :=
      add_nonneg (mul_nonneg hS0 (mul_nonneg hc0.le (pow_pos B2Level.thE_pos _).le)) (mul_nonneg hM0 hTd0)
    have hsum := sum_totG A hk1 hn6 Qs β Td S Mq hQ1 hTd0 (hdiv Qs hQ1) hS hMq
    calc _ ≤ lossE R k * _ := mul_le_mul_of_nonneg_left hsum hE0.le
      _ = lossE R k * ((((k : ℝ) + 1) ^ 10) ^ R * (3 * 10 ^ 6 * ((k : ℝ) + 1) ^ 10) ^ R) *
            (S * (c * thE ^ (R * k)) + Mq * Td) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (B2Level.loss_le hk) h0
  have hin := Palprimes.inner_term_le 2 le_rfl n j (by omega) (R0 : ℝ) hR1 (by rw [Nat.cast_ofNat]; exact hjl')
    (by rw [Nat.cast_ofNat]; exact hju') Y kap0 hY0
  have hin' : t⁻¹ ^ 3 * ((4 * ((4 * 2 * j * 2 ^ (2 * j) + 1 : ℕ) : ℝ) + 12 * (R0 : ℝ) ^ 2 + 2) * (3 / 8 : ℝ) ^ j) ≤ R0 * L := by
    refine le_trans (le_of_eq ?_) (hin.trans (le_of_eq ?_))
    · norm_num [ht]
    · rw [hL, hB, Nat.cast_ofNat]; ring
  have hper := fun α => (A.P03 n (Ico (n - j) n) α).2
  refine ⟨?_, ?_⟩
  · -- moduli
    intro Qs hQs β
    have hQ1 : ∀ q ∈ Qs, 1 ≤ q := fun q hq => le_trans hR1' (hQs q hq).1
    have hsub : Qs ⊆ Icc R0 (2 * R0) := fun q hq => Finset.mem_Icc.2 ⟨(hQs q hq).1, (hQs q hq).2.1⟩
    have hS : ∑ q ∈ Qs, (q : ℝ) ≤ 4 * (R0 : ℝ) ^ 2 := by
      have hcd : (Qs.card : ℝ) ≤ 2 * R0 := by
        have h := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h
        exact_mod_cast (by omega : Qs.card ≤ 2 * R0)
      calc ∑ q ∈ Qs, (q : ℝ) ≤ ∑ _q ∈ Qs, 2 * (R0 : ℝ) := Finset.sum_le_sum fun q hq => by exact_mod_cast (hQs q hq).2.1
        _ = Qs.card * (2 * (R0 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * R0 * (2 * (R0 : ℝ)) := mul_le_mul_of_nonneg_right hcd (by positivity)
        _ = _ := by ring
    have hMq : ((Qs.sup id : ℕ) : ℝ) ≤ 2 * R0 := by
      exact_mod_cast Finset.sup_le fun q hq => (hQs q hq).2.1
    have hs := hsmall Qs β _ _ hQ1 hS hMq
    have hls := Palprimes.ls_bound 2 n le_rfl (Ico (n - j) n) ∅ (fun a ha => by simp [mem_Ico] at ha ⊢; omega)
      (by simp) (by simp) (n - j) j (fun a ha => by simp [mem_Ico] at ha; omega)
      (by simp; omega) R0 hR1' Qs hQs (2 ^ (m + 2) * β)
    have hNj : n - (n - j) = j := by omega
    simp only [Palprimes.piK_empty, mul_one, Finset.card_empty, pow_zero, inv_one, Nat.card_Ico, hNj] at hls
    have hlarge : t⁻¹ ^ 3 * ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q,
        Palprimes.piK 2 n (Ico (n - j) n) (2 ^ (m + 2) * ((h : ℝ) / q + β)) ^ 2 ≤ R0 * L := by
      have e : ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, Palprimes.piK 2 n (Ico (n - j) n) (2 ^ (m + 2) * ((h : ℝ) / q + β)) ^ 2 =
          ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, Palprimes.piK 2 n (Ico (n - j) n) ((h : ℝ) / q + 2 ^ (m + 2) * β) ^ 2 :=
        Finset.sum_congr rfl fun q hq =>
          (A.P01 q (m + 2) β (fun x => Palprimes.piK 2 n (Ico (n - j) n) x ^ 2) (hQ1 q hq) (hQs q hq).2.2
            (fun x => by simp only [hper])).1
      rw [e]
      refine (mul_le_mul_of_nonneg_left hls (by positivity)).trans (le_trans (le_of_eq ?_) hin')
      norm_num
    have hdg : 4 * (R0 : ℝ) ^ 2 * (c * thE ^ (R * k)) + 2 * R0 * Td ≤ R0 * (4 * Real.exp (((k + 6 : ℕ) : ℝ) + 1) + 4 * Td) := by
      have h1 := mul_le_mul_of_nonneg_left hdiag (by positivity : (0 : ℝ) ≤ 4 * R0)
      have h2 : 0 ≤ (R0 : ℝ) * Td := by positivity
      nlinarith
    calc ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, GG n m ((h : ℝ) / q + β)
        ≤ ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, (lossE R k * (endF n m ((h : ℝ) / q + β) *
            totT (fun _ : Fin R => k) (ang n (∑ _i : Fin R, k) (2 ^ (m + 2) * ((h : ℝ) / q + β)))) +
            t⁻¹ ^ 3 * Palprimes.piK 2 n (Ico (n - j) n) (2 ^ (m + 2) * ((h : ℝ) / q + β)) ^ 2) :=
          Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun h _ => hpt j le_rfl _
      _ = lossE R k * ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q, endF n m ((h : ℝ) / q + β) *
            totT (fun _ : Fin R => k) (ang n (∑ _i : Fin R, k) (2 ^ (m + 2) * ((h : ℝ) / q + β))) +
          t⁻¹ ^ 3 * ∑ q ∈ Qs, ∑ h ∈ Palprimes.redRes q,
            Palprimes.piK 2 n (Ico (n - j) n) (2 ^ (m + 2) * ((h : ℝ) / q + β)) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ lossE R k * ∑ q ∈ Qs, ∑ h ∈ range q, endF n m ((h : ℝ) / q + β) *
            totT (fun _ : Fin R => k) (ang n (∑ _i : Fin R, k) (2 ^ (m + 2) * ((h : ℝ) / q + β))) + R0 * L := by
          refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) hE0.le) hlarge
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (endF_nonneg _ _ _) (B2Level.totT_nonneg _ _)
      _ ≤ W * (4 * (R0 : ℝ) ^ 2 * (c * thE ^ (R * k)) + 2 * R0 * Td) + R0 * L := by linarith
      _ ≤ W * (R0 * (4 * Real.exp (((k + 6 : ℕ) : ℝ) + 1) + 4 * Td)) + R0 * L := by
          have := mul_le_mul_of_nonneg_left hdg hWp.le
          linarith
      _ = R0 * (W * (4 * Real.exp (((k + 6 : ℕ) : ℝ) + 1) + 4 * Td) + L) := by ring
      _ ≤ R0 * Y ^ (-kap0) := mul_le_mul_of_nonneg_left hfin hR0.le
  · -- squares of primes
    set Ps := primesIn R0 with hPs
    have hP : ∀ p ∈ Ps, p.Prime ∧ R0 ≤ p ∧ p < 2 * R0 := fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact ⟨h2, (Finset.mem_Ico.1 h1).1, (Finset.mem_Ico.1 h1).2⟩
    have hinj : ∀ p ∈ Ps, ∀ p' ∈ Ps, p ^ 2 = p' ^ 2 → p = p' := fun p _ p' _ h => Nat.pow_left_injective (n := 2) (by norm_num) h
    set Qs := Ps.image (fun p => p ^ 2) with hQs
    have hQ1 : ∀ q ∈ Qs, 1 ≤ q := fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact Nat.one_le_pow _ _ (hP p hp).1.pos
    have hcd : (Ps.card : ℝ) ≤ R0 := by
      have h : Ps.card ≤ (Ico R0 (2 * R0)).card := Finset.card_filter_le _ _
      rw [Nat.card_Ico] at h
      exact_mod_cast (by omega : Ps.card ≤ R0)
    have hp4 : ∀ p ∈ Ps, (p : ℝ) ^ 2 ≤ 4 * (R0 : ℝ) ^ 2 := fun p hp => by
      have : (p : ℝ) ≤ 2 * R0 := by exact_mod_cast (hP p hp).2.2.le
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    have hS : ∑ q ∈ Qs, (q : ℝ) ≤ 4 * (R0 : ℝ) ^ 3 := by
      rw [hQs, Finset.sum_image hinj]
      calc ∑ p ∈ Ps, ((p ^ 2 : ℕ) : ℝ) ≤ ∑ _p ∈ Ps, 4 * (R0 : ℝ) ^ 2 := Finset.sum_le_sum fun p hp => by
            push_cast; exact hp4 p hp
        _ = Ps.card * (4 * (R0 : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ R0 * (4 * (R0 : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcd (by positivity)
        _ = _ := by ring
    have hMq : ((Qs.sup id : ℕ) : ℝ) ≤ 4 * (R0 : ℝ) ^ 2 := by
      have : Qs.sup id ≤ 4 * R0 ^ 2 := Finset.sup_le fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
        have := (hP p hp).2.2
        simp only [id]
        nlinarith
      exact_mod_cast this
    have hs := hsmall Qs 0 _ _ hQ1 hS hMq
    -- large points: Parseval
    set i := j - 1 with hi
    have hlp : ∀ p ∈ Ps, ∑ h ∈ range (p ^ 2),
        Palprimes.piK 2 n (Ico (n - i) n) (2 ^ (m + 2) * ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ) + 0)) ^ 2 = (p : ℝ) ^ 2 * (3 / 8 : ℝ) ^ i := by
      intro p hp
      obtain ⟨hpp, hp1, -⟩ := hP p hp
      have hp2 : p ≠ 2 := by omega
      have hcop : Nat.Coprime (p ^ 2) 2 := by
        apply Nat.Coprime.pow_left
        exact (Nat.coprime_primes hpp Nat.prime_two).2 hp2
      have hperi := fun α => (A.P03 n (Ico (n - i) n) α).2
      have e := (A.P01 (p ^ 2) (m + 2) 0 (fun x => Palprimes.piK 2 n (Ico (n - i) n) x ^ 2) (Nat.one_le_pow _ _ hpp.pos) hcop
            (fun x => by simp only [hperi])).2
      refine e.trans ?_
      refine A.P02 Omega3.itemQ03 n i p _ (by omega) (by omega) hpp hp2 ?_
      have e1 : 2 * i + 2 = j * 2 := by omega
      rw [e1, pow_mul]
      exact Nat.pow_le_pow_left (le_trans hjl hp1) 2
    have hlarge : t⁻¹ ^ 3 * ∑ q ∈ Qs, ∑ h ∈ range q,
        Palprimes.piK 2 n (Ico (n - i) n) (2 ^ (m + 2) * ((h : ℝ) / q + 0)) ^ 2 ≤ (R0 : ℝ) ^ 2 * L := by
      rw [hQs, Finset.sum_image hinj, Finset.sum_congr rfl hlp, ← Finset.sum_mul]
      have h1 : ∑ p ∈ Ps, (p : ℝ) ^ 2 ≤ 4 * (R0 : ℝ) ^ 3 := by
        rw [hQs, Finset.sum_image hinj] at hS
        simpa using hS
      have h2 : (3 / 8 : ℝ) ^ i = 8 / 3 * (3 / 8 : ℝ) ^ j := by
        rw [show j = i + 1 by omega, pow_succ]; ring
      have h3 : 0 ≤ t⁻¹ ^ 3 * (3 / 8 : ℝ) ^ j := by positivity
      have h4 : t⁻¹ ^ 3 * (12 * (R0 : ℝ) ^ 2 * (3 / 8 : ℝ) ^ j) ≤ R0 * L := by
        refine le_trans ?_ hin'
        gcongr
        have : (0 : ℝ) ≤ 4 * ((4 * 2 * j * 2 ^ (2 * j) + 1 : ℕ) : ℝ) := by positivity
        linarith
      calc t⁻¹ ^ 3 * ((∑ p ∈ Ps, (p : ℝ) ^ 2) * (3 / 8 : ℝ) ^ i)
          = 8 / 3 * (t⁻¹ ^ 3 * (3 / 8 : ℝ) ^ j) * ∑ p ∈ Ps, (p : ℝ) ^ 2 := by rw [h2]; ring
        _ ≤ 8 / 3 * (t⁻¹ ^ 3 * (3 / 8 : ℝ) ^ j) * (4 * (R0 : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 8 / 9 * R0 * (t⁻¹ ^ 3 * (12 * (R0 : ℝ) ^ 2 * (3 / 8 : ℝ) ^ j)) := by ring
        _ ≤ 8 / 9 * R0 * (R0 * L) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ _ := by
            have : 0 ≤ (R0 : ℝ) ^ 2 * L := by rw [hL]; positivity
            nlinarith
    have hdg : 4 * (R0 : ℝ) ^ 3 * (c * thE ^ (R * k)) + 4 * (R0 : ℝ) ^ 2 * Td ≤
        (R0 : ℝ) ^ 2 * (4 * Real.exp (((k + 6 : ℕ) : ℝ) + 1) + 4 * Td) := by
      have h1 := mul_le_mul_of_nonneg_left hdiag (by positivity : (0 : ℝ) ≤ 4 * (R0 : ℝ) ^ 2)
      nlinarith
    have htot : ∑ q ∈ Qs, ∑ h ∈ range q, GG n m ((h : ℝ) / q + 0) ≤ (R0 : ℝ) ^ 2 * Y ^ (-kap0) := by
      calc ∑ q ∈ Qs, ∑ h ∈ range q, GG n m ((h : ℝ) / q + 0)
          ≤ ∑ q ∈ Qs, ∑ h ∈ range q, (lossE R k * (endF n m ((h : ℝ) / q + 0) *
              totT (fun _ : Fin R => k) (ang n (∑ _i : Fin R, k) (2 ^ (m + 2) * ((h : ℝ) / q + 0)))) +
              t⁻¹ ^ 3 * Palprimes.piK 2 n (Ico (n - i) n) (2 ^ (m + 2) * ((h : ℝ) / q + 0)) ^ 2) :=
            Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun h _ => hpt i (by omega) _
        _ = lossE R k * ∑ q ∈ Qs, ∑ h ∈ range q, endF n m ((h : ℝ) / q + 0) *
              totT (fun _ : Fin R => k) (ang n (∑ _i : Fin R, k) (2 ^ (m + 2) * ((h : ℝ) / q + 0))) +
            t⁻¹ ^ 3 * ∑ q ∈ Qs, ∑ h ∈ range q,
              Palprimes.piK 2 n (Ico (n - i) n) (2 ^ (m + 2) * ((h : ℝ) / q + 0)) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ W * (4 * (R0 : ℝ) ^ 3 * (c * thE ^ (R * k)) + 4 * (R0 : ℝ) ^ 2 * Td) + (R0 : ℝ) ^ 2 * L := add_le_add hs hlarge
        _ ≤ W * ((R0 : ℝ) ^ 2 * (4 * Real.exp (((k + 6 : ℕ) : ℝ) + 1) + 4 * Td)) + (R0 : ℝ) ^ 2 * L := by
            have := mul_le_mul_of_nonneg_left hdg hWp.le
            linarith
        _ = (R0 : ℝ) ^ 2 * (W * (4 * Real.exp (((k + 6 : ℕ) : ℝ) + 1) + 4 * Td) + L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfin (by positivity)
    rw [hQs, Finset.sum_image hinj] at htot
    simp only [add_zero] at htot
    calc ∑ p ∈ Ps, ((p : ℝ) ^ 2)⁻¹ * ∑ h ∈ range (p ^ 2), GG n m ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ))
        ≤ ∑ p ∈ Ps, ((R0 : ℝ) ^ 2)⁻¹ * ∑ h ∈ range (p ^ 2), GG n m ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => GG_nonneg _ _ _)
          have : (R0 : ℝ) ≤ p := by exact_mod_cast (hP p hp).2.1
          gcongr
      _ = ((R0 : ℝ) ^ 2)⁻¹ * ∑ p ∈ Ps, ∑ h ∈ range (p ^ 2), GG n m ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ ((R0 : ℝ) ^ 2)⁻¹ * ((R0 : ℝ) ^ 2 * Y ^ (-kap0)) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end B2Cons
