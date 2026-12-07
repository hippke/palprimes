import B2Cons.SkelDich

/-! # Skeleton: almost palindromes -/

set_option linter.style.longLine false

open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B2Cons

open B2Level (xN palSet kap0)
open Omega3 (UU mm rhoB)
open Shape (Ad sqSum Pset goodSum2 IsGood2 GoodDiv goodDiv_of_isGood2 levelSumB RdB item_AbsCountR2)

/-- The free bits at each end. -/
abbrev fr (N : ℕ) : ℕ := (2 * N + 1) / 50

lemma params {N : ℕ} (hN : 2000 ≤ N) : freeM N + 2 = fr N ∧ coreN N + freeM N + 2 = N ∧ freeM N ≤ coreN N ∧ 1 ≤ freeM N ∧
    1 ≤ coreN N ∧ 9 * N ≤ 10 * coreN N := by
  unfold freeM coreN fr
  omega

lemma xN_one_lt (N : ℕ) : 1 < xN N := one_lt_pow₀ (by norm_num) (by omega)

lemma Ico_sum_nonneg_coprime (q : ℕ) (h : Nat.Coprime q 6) : Nat.Coprime q 2 ∧ Nat.Coprime q 3 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num] at h
  exact Nat.coprime_mul_iff_right.1 h

/-- The Farey total for one shift. -/
theorem fareyAP (A : AllItems) : ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℤ,
    ∑ q ∈ (Icc 2 ⌊xN N ^ (17 / 50 : ℝ)⌋₊).filter (fun q => Nat.Coprime q 6),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h ∈ Palprimes.redRes q, GG (coreN N) (freeM N) ((h : ℝ) / q + (k : ℝ) / 6) ≤
      1 / ((coreN N : ℝ) + 1) ^ 7 + C * (2 * (N : ℝ) + 2) * xN N ^ (kap0 / 8) * ((2 : ℝ) ^ coreN N) ^ (-kap0) := by
  classical
  have hk0 := kap0_pos
  obtain ⟨C, hC, hF⟩ := A.F01 (kap0 / 8) (by positivity)
  obtain ⟨n₁, h1⟩ := tlAt A
  obtain ⟨n₂, h2⟩ := A.F02 7
  refine ⟨C, hC, max 2000 (2 * max n₁ n₂), fun N hN k => ?_⟩
  have hN2 : 2000 ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := params hN2
  have hNn : 2 * max n₁ n₂ ≤ N := le_trans (le_max_right _ _) hN
  have hn1 : n₁ ≤ coreN N := by have := le_max_left n₁ n₂; omega
  have hn2 : n₂ ≤ coreN N := by have := le_max_right n₁ n₂; omega
  obtain ⟨b1, b2, b3⟩ := A.N02 N hN2
  set n := coreN N with hn
  set m := freeM N with hm
  set x := xN N with hx
  have hx1 : 1 < x := xN_one_lt N
  set D := ⌊x ^ (17 / 50 : ℝ)⌋₊ with hD
  have hDx : (D : ℝ) ≤ x ^ (17 / 50 : ℝ) := Nat.floor_le (by positivity)
  set D1 := ⌊((2 : ℝ) ^ (2 * n + 1)) ^ (6 / 25 : ℝ)⌋₊ with hD1
  have hD1x : (D1 : ℝ) ≤ ((2 : ℝ) ^ (2 * n + 1)) ^ (6 / 25 : ℝ) := Nat.floor_le (by positivity)
  set g : ℕ → ℝ := fun q => ∑ h ∈ Palprimes.redRes q, GG n m ((h : ℝ) / q + (k : ℝ) / 6) with hg
  have hg0 : ∀ q, 0 ≤ g q := fun q => Finset.sum_nonneg fun _ _ => GG_nonneg _ _ _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun q => D1 < q), add_comm]
  refine add_le_add ?_ ?_
  · -- small moduli
    refine le_trans ?_ (h2 n hn2 D1 hD1x (2 ^ (m + 2) * k))
    calc _ ≤ ∑ q ∈ ((Icc 2 D).filter (fun q => Nat.Coprime q 6)).filter (fun q => ¬ D1 < q),
          (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
            ∑ h ∈ Palprimes.redRes q, Palprimes.Fprod 2 n ((h : ℝ) / q + ((2 ^ (m + 2) * k : ℤ) : ℝ) / 6) := by
          refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
          obtain ⟨hq1, -⟩ := Finset.mem_filter.1 hq
          obtain ⟨hq2, hq3⟩ := Finset.mem_filter.1 hq1
          have hq4 := (Finset.mem_Icc.1 hq2).1
          have e := (A.P01 q (m + 2) ((k : ℝ) / 6) (fun x => Palprimes.Fprod 2 n x) (by omega)
            (Ico_sum_nonneg_coprime q hq3).1 (fun x => (A.P03 n ∅ x).1)).1
          have e2 : (2 : ℝ) ^ (m + 2) * ((k : ℝ) / 6) = ((2 ^ (m + 2) * k : ℤ) : ℝ) / 6 := by push_cast; ring
          rw [e2] at e
          rw [← e]
          exact Finset.sum_le_sum fun h _ => mul_le_of_le_one_left (Palprimes.Fprod_nonneg _ _ _) (endF_le_one _ _ _)
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Palprimes.Fprod_nonneg _ _ _)
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hq ⊢
          exact ⟨⟨hq.1.1.1, hq.2⟩, hq.1.2⟩
  · -- large moduli
    refine (hF g D D1 (((2 : ℝ) ^ n) ^ (-kap0)) hg0 (by positivity) fun i hi1 hi2 => ?_).trans ?_
    · have hi2' : (2 : ℝ) ^ i ≤ D := by exact_mod_cast hi2
      have hi3 : (2 : ℝ) ^ i ≤ x ^ (17 / 50 : ℝ) := hi2'.trans hDx
      have hi4 : ((2 : ℝ) ^ n) ^ (47 / 100 : ℝ) ≤ (2 : ℝ) ^ i := by
        have h3 := Nat.lt_floor_add_one (((2 : ℝ) ^ (2 * n + 1)) ^ (6 / 25 : ℝ))
        rw [← hD1] at h3
        have h4 : (D1 : ℝ) + 1 ≤ (2 : ℝ) ^ (i + 1) := by exact_mod_cast hi1
        rw [pow_succ] at h4
        linarith
      have h := (h1 n hn1 m p3 (2 ^ i) (by push_cast; exact hi4) (by push_cast; exact hi3.trans b1)
        (by push_cast; exact hi3.trans b2)).1 ((Ico (2 ^ i) (2 ^ (i + 1))).filter (fun q => Nat.Coprime q 6))
        (fun q hq => by
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
          obtain ⟨hq3, hq4⟩ := Finset.mem_Ico.1 hq1
          exact ⟨hq3, by rw [pow_succ] at hq4; omega, (Ico_sum_nonneg_coprime q hq2).1⟩) ((k : ℝ) / 6)
      push_cast at h
      exact h
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hDx' : (D : ℝ) ≤ x := hDx.trans (by
        calc x ^ (17 / 50 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
          _ = x := Real.rpow_one x)
      have hl : (Nat.log 2 D : ℝ) + 1 ≤ 2 * N + 2 := by
        have h5 : D ≤ 2 ^ (2 * N + 1) := by
          have : (D : ℝ) ≤ ((2 ^ (2 * N + 1) : ℕ) : ℝ) := by push_cast; exact hDx'
          exact_mod_cast this
        have h6 : Nat.log 2 D ≤ 2 * N + 1 := (Nat.log_mono_right h5).trans (le_of_eq (Nat.log_pow (by norm_num) _))
        have : (Nat.log 2 D : ℝ) ≤ 2 * N + 1 := by exact_mod_cast h6
        linarith
      have hp : (D : ℝ) ^ (kap0 / 8) ≤ x ^ (kap0 / 8) := Real.rpow_le_rpow (Nat.cast_nonneg _) hDx' (by positivity)
      gcongr

/-- The values at length `N`. -/
abbrev vN (N : ℕ) : Idx (coreN N) (freeM N) → ℕ := apVal (coreN N) (freeM N)

/-- Their number. -/
noncomputable abbrev XX (N : ℕ) : ℝ := (cnt (vN N) 1 : ℝ)

/-- The total number of indices. -/
noncomputable abbrev ZZ (N : ℕ) : ℝ := (2 : ℝ) ^ (coreN N + 1) * ((2 : ℝ) ^ freeM N) ^ 4

lemma ZZ_le (A : AllItems) {N : ℕ} (hN : 2000 ≤ N) : ZZ N ≤ 2 * XX N := by
  have h := A.S03 (coreN N) (freeM N) (params hN).2.2.2.1
  unfold ZZ XX vN
  exact_mod_cast h

/-- **The level `x^0.34` of the almost palindromes.** -/
theorem levelAP (A : AllItems) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ q ∈ (Icc 1 ⌊xN N ^ (17 / 50 : ℝ)⌋₊).filter (fun q => Nat.Coprime q 6),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * |(cnt (vN N) q : ℝ) - XX N / q| ≤
      XX N / Real.log (xN N) ^ 2 := by
  classical
  obtain ⟨C, hC, N₁, h1⟩ := fareyAP A
  obtain ⟨N₂, h2⟩ := A.F03 C hC
  refine ⟨max 2000 (max N₁ N₂), fun N hN => ?_⟩
  have hN2 : 2000 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨-, -, -, -, p5, -⟩ := params hN2
  have hZ := ZZ_le A hN2
  set D := ⌊xN N ^ (17 / 50 : ℝ)⌋₊ with hD
  set Kt : ℝ := 1 / ((coreN N : ℝ) + 1) ^ 7 + C * (2 * (N : ℝ) + 2) * xN N ^ (kap0 / 8) * ((2 : ℝ) ^ coreN N) ^ (-kap0) with hKt
  have hx1 : 1 < xN N := xN_one_lt N
  have hL0 : 0 < Real.log (xN N) := Real.log_pos hx1
  have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
  have hZ0 : 0 ≤ ZZ N := by positivity
  set H : ℝ := ∑ k ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors k / k with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  have hHle : H ≤ (1 + Real.log (xN N)) ^ 3 := by
    refine (Palprimes.sum_three_pow_omega_div_le D).trans ?_
    have h0 : 0 ≤ ∑ a ∈ Icc 1 D, (1 : ℝ) / a := Finset.sum_nonneg fun a _ => by positivity
    have h3 := Palprimes.sum_inv_le_log D
    have h4 : Real.log D ≤ Real.log (xN N) := by
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · rw [h0]; simp; exact hL0.le
      · refine Real.log_le_log (by exact_mod_cast h0) ((Nat.floor_le (by positivity)).trans ?_)
        calc xN N ^ (17 / 50 : ℝ) ≤ xN N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
          _ = xN N := Real.rpow_one _
    gcongr
    linarith
  -- one shift
  have hone : ∀ r ∈ ({1, 3} : Finset ℕ), ∀ h1' ∈ range r,
      ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q 6), (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
        ∑ h2 ∈ Ico 1 q, ‖expS (vN N) ((h1' : ℝ) / r + (h2 : ℝ) / q)‖ ≤ ZZ N * (H * Kt) := by
    intro r hr h1' _
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (h1' : ℝ) / r = (k : ℝ) / 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨6 * h1', by push_cast; ring⟩
      · exact ⟨2 * h1', by push_cast; ring⟩
    have hreg := Palprimes.regroup D 6 (fun t => GG (coreN N) (freeM N) (t + (k : ℝ) / 6)) (fun t => GG_nonneg _ _ _)
    have hfar := h1 N hN1 k
    calc _ ≤ ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q 6), (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h2 ∈ Ico 1 q, ZZ N * GG (coreN N) (freeM N) ((h2 : ℝ) / q + (k : ℝ) / 6) := by
          refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h2 _ => ?_) (by positivity)
          rw [hk, add_comm ((k : ℝ) / 6)]
          exact A.E01 (coreN N) (freeM N) _ p5
      _ = ZZ N * ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q 6), (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h2 ∈ Ico 1 q, GG (coreN N) (freeM N) ((h2 : ℝ) / q + (k : ℝ) / 6) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ ZZ N * (H * Kt) := mul_le_mul_of_nonneg_left (hreg.trans (mul_le_mul_of_nonneg_left hfar hH0)) hZ0
  calc _ ≤ ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q 6), ∑ r ∈ ({1, 3} : Finset ℕ), ∑ h1' ∈ range r,
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h2 ∈ Ico 1 q, ‖expS (vN N) ((h1' : ℝ) / r + (h2 : ℝ) / q)‖ := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
        have h := A.E02 _ (vN N) q (Finset.mem_Icc.1 hq1).1 (Ico_sum_nonneg_coprime q hq2).2
        refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun h1' _ => Finset.sum_congr rfl fun h2 _ => ?_
        ring
    _ = ∑ r ∈ ({1, 3} : Finset ℕ), ∑ h1' ∈ range r, ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q 6),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h2 ∈ Ico 1 q, ‖expS (vN N) ((h1' : ℝ) / r + (h2 : ℝ) / q)‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ ≤ ∑ r ∈ ({1, 3} : Finset ℕ), ∑ _h1 ∈ range r, ZZ N * (H * Kt) :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun h1' hh => hone r hr h1' hh
    _ = 4 * (ZZ N * (H * Kt)) := by
        rw [Finset.sum_pair (by norm_num)]
        simp; ring
    _ ≤ 4 * (2 * XX N * ((1 + Real.log (xN N)) ^ 3 * Kt)) := by gcongr
    _ = XX N * (8 * (1 + Real.log (xN N)) ^ 3 * Kt) := by ring
    _ ≤ XX N * (1 / Real.log (xN N) ^ 2) := mul_le_mul_of_nonneg_left (h2 N hN3) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_one_div]

/-- **The squares of primes for the almost palindromes.** -/
theorem squaresAP (A : AllItems) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ p ∈ (Icc 1 ⌊xN N ^ (83 / 250 : ℝ)⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ (1 / 250 : ℝ) < (p : ℝ)), (cnt (vN N) (p ^ 2) : ℝ) ≤
      XX N / Real.log (xN N) ^ 2 := by
  classical
  have hk0 := kap0_pos
  obtain ⟨n₁, h1⟩ := sqTotal A (1 / 250) (by norm_num) (by norm_num)
  obtain ⟨N₂, h2⟩ := A.N04 (kap0 * (1 / 250)) (by positivity)
  refine ⟨max 2000 (max (2 * n₁) N₂), fun N hN => ?_⟩
  have hN2 : 2000 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 2 * n₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨-, p2, p3, -, p5, p6⟩ := params hN2
  obtain ⟨b1, b2, -⟩ := A.N02 N hN2
  have hZ := ZZ_le A hN2
  have hx1 : 1 < xN N := xN_one_lt N
  have hle : xN N ^ (83 / 250 : ℝ) ≤ xN N ^ (17 / 50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hs := h1 (coreN N) (by omega) (freeM N) p3 (xN N ^ (1 / 250 : ℝ)) (xN N ^ (83 / 250 : ℝ)) ?_ (hle.trans b1) (hle.trans b2)
  swap
  · refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    unfold xN
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ ∑ p ∈ (Icc 1 ⌊xN N ^ (83 / 250 : ℝ)⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ (1 / 250 : ℝ) < (p : ℝ)),
        ZZ N * sqF (coreN N) (freeM N) p := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨-, hpp, -⟩ := Finset.mem_filter.1 hp
        have hq : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hpp.pos
        have c1 : (cnt (vN N) (p ^ 2) : ℝ) ≤ ((univ.filter fun t => p ^ 2 ∣ vN N t).card : ℝ) := by
          have : cnt (vN N) (p ^ 2) ≤ (univ.filter fun t => p ^ 2 ∣ vN N t).card := by
            unfold cnt
            exact Finset.card_le_card (Finset.monotone_filter_right _ fun t _ ht => ht.1)
          exact_mod_cast this
        refine c1.trans ((A.E03 _ (vN N) (p ^ 2) hq).trans ?_)
        have h5 : ∑ h ∈ range (p ^ 2), ‖expS (vN N) ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ))‖ ≤
            ∑ h ∈ range (p ^ 2), ZZ N * GG (coreN N) (freeM N) ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun h _ => A.E01 (coreN N) (freeM N) _ p5
        have h6 : (0 : ℝ) ≤ (((p ^ 2 : ℕ) : ℝ))⁻¹ := by positivity
        refine (mul_le_mul_of_nonneg_left h5 h6).trans (le_of_eq ?_)
        unfold sqF
        rw [← Finset.mul_sum, Nat.cast_pow]
        ring
    _ = ZZ N * ∑ p ∈ (Icc 1 ⌊xN N ^ (83 / 250 : ℝ)⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ (1 / 250 : ℝ) < (p : ℝ)),
        sqF (coreN N) (freeM N) p := by rw [Finset.mul_sum]
    _ ≤ ZZ N * (((coreN N : ℝ) + 1) * ((2 : ℝ) ^ coreN N) ^ (-(kap0 * (1 / 250)))) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 2 * XX N * (((coreN N : ℝ) + 1) * ((2 : ℝ) ^ coreN N) ^ (-(kap0 * (1 / 250)))) := by gcongr
    _ = XX N * (2 * ((coreN N : ℝ) + 1) * ((2 : ℝ) ^ coreN N) ^ (-(kap0 * (1 / 250)))) := by ring
    _ ≤ XX N * (1 / Real.log (xN N) ^ 2) := mul_le_mul_of_nonneg_left (h2 N hN3) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_one_div]

/-! ## The sieve -/

/-- The support. -/
noncomputable def SS (N : ℕ) : Finset ℕ := (univ.filter fun t => ¬ 3 ∣ vN N t).image (vN N)

/-- The weight: the number of indices with this value. -/
noncomputable def aa (N x : ℕ) : ℝ := ((univ.filter fun t => vN N t = x).card : ℝ)

lemma Ad_eq (N d : ℕ) : Ad (SS N) (aa N) d = (cnt (vN N) d : ℝ) := by
  classical
  unfold Ad cnt
  have e : (univ.filter fun t => d ∣ vN N t ∧ ¬ 3 ∣ vN N t).card =
      ∑ x ∈ SS N, ((univ.filter fun t => d ∣ vN N t ∧ ¬ 3 ∣ vN N t).filter fun t => vN N t = x).card :=
    Finset.card_eq_sum_card_fiberwise fun t ht =>
      Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 ht).2.2⟩))
  rw [e, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.1 hx
  have h3 := (Finset.mem_filter.1 ht0).2
  unfold aa
  by_cases hd : d ∣ vN N t0
  · rw [ite_eq_left hd]
    congr 2
    ext t
    simp only [Finset.mem_filter, mem_univ, true_and]
    constructor
    · intro h; rw [h]; exact ⟨⟨hd, h3⟩, rfl⟩
    · exact fun h => h.2
  · rw [ite_eq_right hd]
    symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht heq
    rw [← heq] at hd
    exact hd (Finset.mem_filter.1 ht).2.1

lemma mem_SS (A : AllItems) {N x : ℕ} (hN : 2000 ≤ N) (hx : x ∈ SS N) : 2 ^ (2 * N) ≤ x ∧ x < 2 ^ (2 * N + 1) ∧
    Nat.Coprime x 6 ∧ PalExcept (fr N) x := by
  obtain ⟨p1, p2, -, -, -, -⟩ := params hN
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
  have h3 := (Finset.mem_filter.1 ht).2
  obtain ⟨g1, g2, g3, w, hw, -, -, hw2⟩ := A.S01 (coreN N) (freeM N) t
  rw [p2] at g1 g2
  rw [p1] at hw2
  refine ⟨g1, g2, ?_, w, hw, hw2⟩
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_right]
  exact ⟨((Nat.prime_two.coprime_iff_not_dvd).2 g3).symm, ((Nat.prime_three.coprime_iff_not_dvd).2 h3).symm⟩

/-- **AlmostPalCountB2.** -/
theorem almostPalCountB2 (A : AllItems) : AlmostPalCountB2 := by
  classical
  obtain ⟨N₁, h1⟩ := levelAP A
  obtain ⟨N₂, h2⟩ := squaresAP A
  obtain ⟨c, hc, K, hK, y₀, hsieve⟩ := item_AbsCountR2 2 le_rfl
  obtain ⟨N₃, h3⟩ := exists_large 2 le_rfl (max (max 1 (3 * |y₀|)) (2 * (K + 1) / c))
  refine ⟨c / 100, by positivity, max (max N₁ N₂) (max N₃ 2000), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 2000 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := params hN4
  have hL := h3 N hN3
  rw [xb_two] at hL
  have hZ := ZZ_le A hN4
  have hx1 : 1 < xN N := xN_one_lt N
  have hx0 : 0 < xN N := by linarith
  set ℓ := Real.log (xN N) with hℓ
  have hℓ1 : 1 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hℓy : 3 * |y₀| ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hℓK : 2 * (K + 1) / c ≤ ℓ := le_trans (le_max_right _ _) hL
  have hℓ0 : 0 < ℓ := by linarith
  set y : ℝ := xN N ^ (17 / 50 : ℝ) with hy
  have hpw : ∀ e : ℝ, y ^ e = xN N ^ (17 / 50 * e) := fun e => by rw [hy, ← Real.rpow_mul hx0.le]
  have hlogy : Real.log y = 17 / 50 * ℓ := by rw [hy, Real.log_rpow hx0]
  have hy1 : 1 < y := Real.one_lt_rpow hx1 (by norm_num)
  have hyy : y₀ ≤ y := by
    have h5 := Real.add_one_le_exp (Real.log y)
    rw [Real.exp_log (by linarith), hlogy] at h5
    linarith [le_abs_self y₀, abs_nonneg y₀]
  have hbig : Palprimes.bigB 2 = 6 := rfl
  have key := hsieve y hyy (SS N) (aa N) (XX N) (fun n hn => by
    obtain ⟨g1, -, g3, -⟩ := mem_SS A hN4 hn
    have : 2 ^ 1 ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨by omega, g3⟩) (fun n => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlev : levelSumB 2 (SS N) (aa N) (XX N) ⌊y⌋₊ ≤ XX N / ℓ ^ 2 := by
    refine le_trans ?_ (h1 N hN1)
    unfold levelSumB
    refine le_trans (Finset.sum_le_sum (g := fun d => (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) *
        |(cnt (vN N) d : ℝ) - XX N / d|) ?_) ?_
    · intro d hd
      obtain ⟨-, -, hcop⟩ := Finset.mem_filter.1 hd
      have hr : rhoB 2 d = 1 := by unfold rhoB; rw [ite_eq_left hcop]
      unfold RdB
      rw [Ad_eq, hr, mul_one]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨h₁, -, h₃⟩ := Finset.mem_filter.1 hd
        exact Finset.mem_filter.2 ⟨h₁, h₃⟩
      · intro d _ _; positivity
  have hsq : sqSum (SS N) (aa N) y ≤ XX N / ℓ ^ 2 := by
    refine le_trans (le_of_eq ?_) (h2 N hN2)
    unfold sqSum Pset
    rw [hpw, hpw, show (17 / 50 : ℝ) * UU = 83 / 250 by norm_num [UU], show (17 / 50 : ℝ) * mm = 1 / 250 by norm_num [mm]]
    exact Finset.sum_congr rfl fun p _ => Ad_eq _ _
  -- the good elements
  set T := (Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter fun n => Nat.IsAtMostAlmostPrime 3 n ∧
        (∀ p ∈ n.primeFactors, xN N ^ (1 / 250 : ℝ) < (p : ℝ)) ∧ PalExcept ((2 * N + 1) / 50) n with hT
  have hgood : goodSum2 (SS N) (aa N) y ≤ (T.card : ℝ) * ((2 : ℝ) ^ freeM N) ^ 2 := by
    unfold goodSum2
    rw [← Finset.sum_filter, ← nsmul_eq_mul]
    have hsub : (SS N).filter (fun n => IsGood2 y n) ⊆ T := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
      obtain ⟨g1, g2, -, g4⟩ := mem_SS A hN4 hn1
      have g5 : 2 ^ 1 ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hd := goodDiv_of_isGood2 y hy1 n (by omega) hn2
      refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨g1, g2⟩, ⟨by omega, ?_⟩, ?_, g4⟩
      · by_contra hcon
        push Not at hcon
        have h5 := hd n dvd_rfl (by omega)
        rw [hpw] at h5
        have hnx : (n : ℝ) < xN N := by unfold xN; exact_mod_cast g2
        have h6 : xN N ^ (17 / 50 * (((Ω n : ℝ) - 1) * UU + mm)) < xN N ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        have h7 := (Real.rpow_lt_rpow_left_iff hx1).1 h6
        have h8 : (4 : ℝ) ≤ Ω n := by exact_mod_cast hcon
        norm_num [UU, mm] at h7
        linarith
      · intro p hp
        have h5 := hn2.2.1 p hp
        rwa [hpw, show (17 / 50 : ℝ) * mm = 1 / 250 by norm_num [mm]] at h5
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _) ?_
    refine Finset.sum_le_card_nsmul _ _ _ fun n _ => ?_
    have := A.S02 (coreN N) (freeM N) n
    unfold aa
    exact_mod_cast this
  have hX0 : 0 ≤ XX N := Nat.cast_nonneg _
  have hmain : c * XX N / (2 * ℓ) ≤ (T.card : ℝ) * ((2 : ℝ) ^ freeM N) ^ 2 := by
    refine le_trans ?_ (key.trans hgood)
    rw [hlogy]
    have e1 := mul_le_mul_of_nonneg_left hlev hK
    have e2 : (K + 1) * (XX N / ℓ ^ 2) ≤ c * XX N / (2 * ℓ) := by
      rw [div_le_iff₀ hc] at hℓK
      have : (K + 1) * (XX N / ℓ ^ 2) = (2 * (K + 1)) / ℓ * (XX N / (2 * ℓ)) := by field_simp
      have h5 : c * XX N / (2 * ℓ) = c * (XX N / (2 * ℓ)) := by ring
      have h6 : 0 ≤ XX N / (2 * ℓ) := div_nonneg hX0 (by linarith)
      have h7 : 2 * (K + 1) / ℓ ≤ c := by rw [div_le_iff₀ hℓ0]; linarith
      rw [this, h5]
      exact mul_le_mul_of_nonneg_right h7 h6
    have e3 : c * XX N / ℓ ≤ c * XX N / (17 / 50 * ℓ) := by
      apply div_le_div_of_nonneg_left (mul_nonneg hc.le hX0) (mul_pos (by norm_num) hℓ0)
      linarith
    have e4 : c * XX N / ℓ = c * XX N / (2 * ℓ) + c * XX N / (2 * ℓ) := by field_simp; ring
    linarith
  -- sizes
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓN : ℓ ≤ 3 * N := by
    have hl : ℓ = (2 * N + 1) * Real.log 2 := by rw [hℓ]; unfold xN; rw [Real.log_pow]; push_cast; ring
    have := Real.log_two_lt_d9
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    rw [hl]; nlinarith
  have hM2 : (0 : ℝ) < ((2 : ℝ) ^ freeM N) ^ 2 := by positivity
  have hpow : (2 : ℝ) ^ (N + (2 * N + 1) / 50) * ((2 : ℝ) ^ freeM N) ^ 2 = 8 * ZZ N := by
    have e : N + (2 * N + 1) / 50 + freeM N * 2 = 3 + (coreN N + 1 + freeM N * 4) := by
      change freeM N + 2 = (2 * N + 1) / 50 at p1
      omega
    unfold ZZ
    rw [← pow_mul, ← pow_mul, ← pow_add, e, ← pow_add, pow_add]; norm_num
  refine le_of_mul_le_mul_right ?_ hM2
  refine le_trans ?_ hmain
  calc c / 100 * (2 : ℝ) ^ (N + (2 * N + 1) / 50) / N * ((2 : ℝ) ^ freeM N) ^ 2
      = c / 100 * ((2 : ℝ) ^ (N + (2 * N + 1) / 50) * ((2 : ℝ) ^ freeM N) ^ 2) / N := by ring
    _ = c / 100 * (8 * ZZ N) / N := by rw [hpow]
    _ ≤ c / 100 * (8 * (2 * XX N)) / N := by gcongr
    _ ≤ c * XX N / (2 * (3 * N)) := by
        rw [div_le_div_iff₀ hN0 (by positivity)]
        have : 0 ≤ c * XX N * N := by positivity
        nlinarith
    _ ≤ c * XX N / (2 * ℓ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith

/-- **AlmostPalB2.** -/
theorem almostPalB2 (A : AllItems) : AlmostPalB2 := by
  classical
  obtain ⟨c, hc, N₀, h⟩ := almostPalCountB2 A
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  set N := max N₀ (M + 1) with hN
  have hN1 : 1 ≤ N := le_trans (by omega) (le_max_right N₀ (M + 1))
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 := h N (le_max_left _ _)
  have hpos : (0 : ℝ) < c * (2 : ℝ) ^ (N + (2 * N + 1) / 50) / N := by positivity
  obtain ⟨n, hn⟩ := Finset.card_pos.1 (by exact_mod_cast lt_of_lt_of_le hpos h1)
  obtain ⟨hnI, hn3, -, w, hw, hw2⟩ := Finset.mem_filter.1 hn
  obtain ⟨g1, g2⟩ := Finset.mem_Ico.1 hnI
  have hlen : (Nat.digits 2 n).length = 2 * N + 1 := Palprimes.length_digits_eq 2 N n le_rfl g1 g2
  have h3 : N < 2 ^ N := Nat.lt_two_pow_self
  have h4 : 2 ^ N ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : n ≤ M := hM ⟨hn3, w, hw, by rw [hlen]; exact hw2⟩
  have : M + 1 ≤ N := le_max_right _ _
  omega

/-- **NearPalB2.** -/
theorem nearPalB2 (A : AllItems) : NearPalB2 := by
  classical
  obtain ⟨c, hc, N₀, h⟩ := almostPalCountB2 A
  obtain ⟨C, hC, hU⟩ := A.U01
  refine ⟨c / (50 * C), by positivity, max N₀ 2000, fun N hN => ?_⟩
  have h1 := h N (le_trans (le_max_left _ _) hN)
  have hN4 : 2000 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx1 : 1 < xN N := xN_one_lt N
  set f := (2 * N + 1) / 50 with hf
  have hf1 : 1 ≤ f := by omega
  have hf2 : f ≤ 2 * N := by omega
  have hf50 : N ≤ 50 * f := by omega
  have hf50' : 50 * f ≤ 2 * N + 1 := by omega
  set T := (Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter fun n => Nat.IsAtMostAlmostPrime 3 n ∧
        (∀ p ∈ n.primeFactors, xN N ^ (1 / 250 : ℝ) < (p : ℝ)) ∧ PalExcept f n with hT
  set M := (Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter fun m => BinPal m ∧
      ∃ n : ℕ, Nat.IsAtMostAlmostPrime 3 n ∧ |(n : ℝ) - m| < 2 * (m : ℝ) ^ (1 / 50 : ℝ) with hM
  -- the palindrome of an almost palindrome
  have hex : ∀ n ∈ T, ∃ w ∈ M, n / 2 ^ f = w / 2 ^ f := by
    intro n hn
    obtain ⟨hnI, hn3, -, w, hw, hw2⟩ := Finset.mem_filter.1 hn
    obtain ⟨g1, g2⟩ := Finset.mem_Ico.1 hnI
    have hpos : 0 < 2 ^ f := by positivity
    have e1 : 2 ^ (2 * N) = 2 ^ (2 * N - f) * 2 ^ f := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ (2 * N + 1) = 2 ^ (2 * N + 1 - f) * 2 ^ f := by rw [← pow_add]; congr 1; omega
    have w1 : 2 ^ (2 * N) ≤ w := by
      rw [e1, ← Nat.le_div_iff_mul_le hpos, ← hw2, Nat.le_div_iff_mul_le hpos, ← e1]; exact g1
    have w2 : w < 2 ^ (2 * N + 1) := by
      rw [e2, ← Nat.div_lt_iff_lt_mul hpos, ← hw2, Nat.div_lt_iff_lt_mul hpos, ← e2]; exact g2
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨w1, w2⟩, hw, n, hn3, ?_⟩, hw2⟩
    have d1 := Nat.div_add_mod n (2 ^ f)
    have d2 := Nat.div_add_mod w (2 ^ f)
    have d3 := Nat.mod_lt n hpos
    have d4 := Nat.mod_lt w hpos
    rw [hw2] at d1
    have hlt : |(n : ℝ) - w| < (2 : ℝ) ^ f := by
      have h5 : (n : ℤ) - w < 2 ^ f ∧ -(2 ^ f : ℤ) < (n : ℤ) - w := by
        have h6 : n < w + 2 ^ f := by omega
        have h7 : w < n + 2 ^ f := by omega
        constructor
        · have : (n : ℤ) < w + 2 ^ f := by exact_mod_cast h6
          linarith
        · have : (w : ℤ) < n + 2 ^ f := by exact_mod_cast h7
          linarith
      rw [abs_lt]
      exact ⟨by exact_mod_cast h5.2, by exact_mod_cast h5.1⟩
    refine lt_of_lt_of_le hlt ?_
    have hw1' : (2 : ℝ) ^ (2 * N) ≤ w := by exact_mod_cast w1
    calc (2 : ℝ) ^ f = (2 : ℝ) ^ (f : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (1 + ((2 * N : ℕ) : ℝ) * (1 / 50)) := two_le (by
          have : (50 * f : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hf50'
          push_cast; linarith)
      _ = 2 * ((2 : ℝ) ^ (2 * N)) ^ (1 / 50 : ℝ) := by rw [Real.rpow_add (by norm_num), Real.rpow_one, two_rpow]
      _ ≤ 2 * (w : ℝ) ^ (1 / 50 : ℝ) := by
          have := Real.rpow_le_rpow (by positivity) hw1' (show (0 : ℝ) ≤ 1 / 50 by norm_num)
          linarith
  choose! φ hφM hφ using hex
  have hfib : ∀ w ∈ M, ((T.filter fun n => φ n = w).card : ℝ) ≤ C * (2 : ℝ) ^ f / f := by
    intro w _
    refine le_trans ?_ (hU f (w / 2 ^ f * 2 ^ f) hf1)
    have : T.filter (fun n => φ n = w) ⊆ (Ico (w / 2 ^ f * 2 ^ f) (w / 2 ^ f * 2 ^ f + 2 ^ f)).filter
        fun x => ∀ p : ℕ, p.Prime → p ∣ x → (2 : ℝ) ^ ((f : ℝ) / 5) < (p : ℝ) := by
      intro n hn
      obtain ⟨hn1, rfl⟩ := Finset.mem_filter.1 hn
      obtain ⟨hnI, -, hnp, -⟩ := Finset.mem_filter.1 hn1
      obtain ⟨g1, -⟩ := Finset.mem_Ico.1 hnI
      have hpos : 0 < 2 ^ f := by positivity
      have hp2 : 0 < 2 ^ (2 * N) := by positivity
      refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨?_, ?_⟩, fun p hp hpd => ?_⟩
      · rw [← hφ n hn1]; exact Nat.div_mul_le_self n _
      · rw [← hφ n hn1]
        have d1 := Nat.div_add_mod n (2 ^ f)
        have d3 := Nat.mod_lt n hpos
        rw [mul_comm (2 ^ f)] at d1
        omega
      · refine lt_of_le_of_lt ?_ (hnp p (Nat.mem_primeFactors.2 ⟨hp, hpd, by omega⟩))
        rw [xN_eq]
        refine two_le ?_
        have : (50 * f : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hf50'
        linarith
    exact_mod_cast Finset.card_le_card this
  have hcard : (T.card : ℝ) ≤ (M.card : ℝ) * (C * (2 : ℝ) ^ f / f) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := M) fun n hn => Finset.mem_coe.2 (hφM n hn), Nat.cast_sum, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hfib
  have hf0 : (0 : ℝ) < f := by exact_mod_cast hf1
  have h2f : (0 : ℝ) < (2 : ℝ) ^ f := by positivity
  have h3 := h1.trans hcard
  have h4 : c * (2 : ℝ) ^ N / N * f / C ≤ M.card := by
    rw [div_le_iff₀ hC]
    have e1 : c * (2 : ℝ) ^ (N + f) / N = c * (2 : ℝ) ^ N / N * f * ((2 : ℝ) ^ f / f) := by rw [pow_add]; field_simp
    have e2 : (M.card : ℝ) * (C * (2 : ℝ) ^ f / f) = M.card * C * ((2 : ℝ) ^ f / f) := by ring
    rw [e1, e2] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  refine le_trans ?_ h4
  have hfN : (N : ℝ) ≤ 50 * f := by exact_mod_cast hf50
  rw [le_div_iff₀ hC]
  have e3 : c / (50 * C) * (2 : ℝ) ^ N * C = c * (2 : ℝ) ^ N / N * (N / 50) := by field_simp
  rw [e3]
  refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end B2Cons
