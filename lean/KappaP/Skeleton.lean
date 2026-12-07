import KappaP.Statements

/-!
# The assembly: all items give T1 and T2 (frozen)
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace KappaP

open Palprimes (cK bigB)
open KappaOmega2 (xx Gg mw4 IsDigitWeight KmidStmt recGKR recPK recHK)

/-- The inputs from finished libraries. -/
structure Inputs : Prop where
  sieve : Omega3.R2.Item_AbsCountR2
  kmid : KmidStmt
  high : B3High.MainTheorem
  four : B4Block.MainB4p
  nocarry : B4Block.NoCarryB4

/-- All items. -/
structure AllItems : Prop where
  A01 : ItemA01
  A02 : ItemA02
  A03 : ItemA03
  A04 : ItemA04
  A05 : ItemA05
  A16 : ItemA16
  A06 : ItemA06
  A07 : ItemA07
  A08 : ItemA08
  A14 : ItemA14
  A15 : ItemA15
  A09 : ItemA09
  A10 : ItemA10
  A11 : ItemA11
  A12 : ItemA12
  A13 : ItemA13
  D01 : ItemD01
  D02 : ItemD02
  D06 : ItemD06
  D03 : ItemD03
  D07 : ItemD07
  D04 : ItemD04
  D05 : ItemD05
  M01 : ItemM01
  M02 : ItemM02
  K01 : ItemK01
  K02 : ItemK02
  K03 : ItemK03
  K04 : ItemK04
  K05 : ItemK05
  K06 : ItemK06
  K07 : ItemK07
  K08 : ItemK08
  K09 : ItemK09
  K10 : ItemK10
  K11 : ItemK11
  K12 : ItemK12
  K15 : ItemK15
  K13 : ItemK13
  K14 : ItemK14
  N01 : ItemN01
  N16 : ItemN16
  N17 : ItemN17
  N02 : ItemN02
  N03 : ItemN03
  N04 : ItemN04
  N05 : ItemN05
  N06 : ItemN06
  N07 : ItemN07
  N08 : ItemN08
  N09 : ItemN09
  N10 : ItemN10
  N11 : ItemN11
  N12 : ItemN12
  N13 : ItemN13
  N14 : ItemN14
  N15 : ItemN15
  C01 : ItemC01
  C02 : ItemC02
  C03 : ItemC03
  C04 : ItemC04
  C05 : ItemC05
  C06 : ItemC06
  C07 : ItemC07

/-! ## The bases -/

theorem baseData (I : Inputs) (H : AllItems) (b : ℕ) (hb : 3 ≤ b) : BaseData b := by
  rcases Nat.lt_or_ge b 5 with h5 | h5
  · rcases (by omega : b = 3 ∨ b = 4) with rfl | rfl
    · obtain ⟨K, p, hK, hp, hp1, hB⟩ := H.C02 I.high
      exact ⟨_, 14, K, p, 17 / 25, H.C01, ⟨by norm_num, hK, by linarith, hp1, by linarith⟩, hB⟩
    · obtain ⟨K, hK, hB⟩ := H.C04 I.four I.nocarry
      exact ⟨_, 6, K, _, _, H.C03, ⟨by norm_num, hK, by norm_num, by norm_num, by norm_num⟩, hB⟩
  · obtain ⟨h1, h2⟩ := H.C06 b h5
    exact ⟨_, _, 1, _, _, H.C07 b h5, h2, H.C05 b _ h5 h1⟩

/-! ## The abstract theorem -/

theorem famGood (I : Inputs) (H : AllItems) (b : ℕ) (hb : 2 ≤ b) (a : ℕ → ℕ → ℝ) (hL : FamLaw b a) (hM : FamMass b a)
    (hJ : FamMaj b a) (hW : FamWin b a) (hS : FamSmall b a) : FamGood b a :=
  H.A13 I.sieve b a hb hL hM
    (H.A10 H.A09 b a hb hL (H.A15 b a hb (H.A08 b a hb hS) (H.A14 b a hb (H.A06 H.A01 H.A03 H.A04 H.A16 b a hb hJ hW))))
    (H.A12 H.A11 b a hb hL (H.A07 H.A02 H.A03 H.A05 H.A16 b a hb hJ hW))

/-! ## T1 -/

theorem goodK (I : Inputs) (H : AllItems) (b : ℕ) (hb : 3 ≤ b) :
    ∃ g : ℕ → ℝ, GoodG b g ∧ FamGood b (aK b g) := by
  obtain ⟨g, Hd, K, p, ρ, hg, hpar, hB⟩ := baseData I H b hb
  obtain ⟨hgw, hg1, hg2, hm⟩ := hg
  have hT : TransfK := H.K03 H.D01 H.D04 H.K01
  have hMaj : MajK := H.K10 hT (H.K08 H.K07) H.K09 H.M01 H.M02 I.kmid
  have hWin : WinK := H.K05 hT H.D01 (H.D03 H.D06) H.D04
  exact ⟨g, ⟨hgw, hg1, hg2, hm⟩, famGood I H b (by omega) _ (H.K02 H.D02 H.D04 H.K01 b g hb hgw)
    (H.K12 H.D04 H.D07 H.K01 b g hb hgw hg1) (H.K11 hMaj b Hd K g p ρ hb hgw hpar hB) (H.K06 hWin b g hb hgw hm.le)
    (H.K04 hT H.D05 b g hb hgw)⟩

theorem xx_gt_one (b N : ℕ) (hb : 3 ≤ b) : 1 < xx b N := by
  unfold xx
  exact one_lt_pow₀ (by exact_mod_cast (by omega : 1 < b)) (by omega)

theorem mainCountK_of (I : Inputs) (H : AllItems) : MainCountK := by
  intro b hb
  obtain ⟨g, ⟨hgw, -, hg2, -⟩, c, hc, N₀, hN⟩ := goodK I H b hb
  refine ⟨c, hc, max N₀ 100, fun N hNN => ?_⟩
  have h1 := hN N (le_trans (le_max_left _ _) hNN)
  have h100 : 100 ≤ N := le_trans (le_max_right _ _) hNN
  set G := (kpiStar b N).filter (fun n => Ω n ≤ 2 ∧ ∀ p ∈ n.primeFactors, xx b N ^ (1 / 167 : ℝ) < (p : ℝ)) with hG
  set S := (Sfam b (b ^ (2 * N + 1))).filter
      (fun n => Ω n ≤ 2 ∧ ∀ p ∈ n.primeFactors, xx b N ^ (1 / 167 : ℝ) < (p : ℝ)) with hS
  have hW : (0 : ℝ) < (WK b N : ℝ) := by
    unfold WK; exact_mod_cast pow_pos (by omega : 0 < b) _
  have hle : ∑ n ∈ S, aK b g N n ≤ (#G : ℝ) * ((1 / 2 : ℝ) ^ mK N / (WK b N : ℝ)) := by
    have hsub : ∀ n ∈ S, aK b g N n ≠ 0 → n ∈ G := by
      intro n hn h0
      rw [hS, mem_filter] at hn
      rw [hG, mem_filter]
      have hcop : Nat.Coprime n (bigB b) := (mem_filter.1 hn.1).2
      exact ⟨H.K13 H.K15 b N n g hb h100 h0 hcop, hn.2⟩
    calc ∑ n ∈ S, aK b g N n = ∑ n ∈ S with aK b g N n ≠ 0, aK b g N n := (Finset.sum_filter_ne_zero S).symm
      _ ≤ ∑ n ∈ S with aK b g N n ≠ 0, (1 / 2 : ℝ) ^ mK N / (WK b N : ℝ) :=
          Finset.sum_le_sum fun n _ => H.K14 b N n g hb hgw.1 hg2
      _ = (#(S.filter fun n => aK b g N n ≠ 0) : ℝ) * ((1 / 2 : ℝ) ^ mK N / (WK b N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card fun n hn => hsub n (mem_filter.1 hn).1 (mem_filter.1 hn).2
  have h2 : c / Real.log (xx b N) ≤ (#G : ℝ) * ((1 / 2 : ℝ) ^ mK N / (WK b N : ℝ)) := h1.trans hle
  have hp : (0 : ℝ) < (2 : ℝ) ^ mK N * (WK b N : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hp.le
  have e1 : (2 : ℝ) ^ mK N * (WK b N : ℝ) * ((#G : ℝ) * ((1 / 2 : ℝ) ^ mK N / (WK b N : ℝ))) = #G := by
    have : (2 : ℝ) ^ mK N * (1 / 2 : ℝ) ^ mK N = 1 := by rw [← mul_pow]; norm_num
    field_simp
    linear_combination (#G : ℝ) * this
  rw [e1] at h3
  calc c * (2 : ℝ) ^ mK N * (WK b N : ℝ) / Real.log (xx b N)
      = (2 : ℝ) ^ mK N * (WK b N : ℝ) * (c / Real.log (xx b N)) := by ring
    _ ≤ _ := h3

theorem lt_pow_of (b M N : ℕ) (hb : 3 ≤ b) (h : M < N) : M < b ^ (2 * N) := by
  calc M < N := h
    _ < 2 ^ N := Nat.lt_two_pow_self
    _ ≤ b ^ N := Nat.pow_le_pow_left (by omega) _
    _ ≤ b ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)

theorem mainTheoremK_of_count (h : MainCountK) : MainTheoremK := by
  intro b hb
  obtain ⟨c, hc, N₀, hN⟩ := h b hb
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  set N := max N₀ (M + 1) with hNdef
  have hcount := hN N (le_max_left _ _)
  have hL : 0 < Real.log (xx b N) := Real.log_pos (xx_gt_one b N hb)
  have hW0 : (0 : ℝ) < (WK b N : ℝ) := by unfold WK; exact_mod_cast pow_pos (by omega : 0 < b) _
  have hpos := lt_of_lt_of_le (by positivity : 0 < c * (2 : ℝ) ^ mK N * (WK b N : ℝ) / Real.log (xx b N)) hcount
  obtain ⟨n, hn⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  rw [mem_filter] at hn
  obtain ⟨hnP, hn2, -⟩ := hn
  unfold kpiStar at hnP
  rw [mem_filter, mem_Ico] at hnP
  have hlt := lt_pow_of b M N hb (by omega)
  have hle : n ≤ M := hM ⟨hnP.2.1, by omega, hn2⟩
  omega

/-! ## T2 -/

theorem goodN (I : Inputs) (H : AllItems) (b : ℕ) (hb : 3 ≤ b) :
    ∃ g : ℕ → ℝ, GoodG b g ∧ FamGood b (aN b g) := by
  obtain ⟨g, Hd, K, p, ρ, hg, hpar, hB⟩ := baseData I H b hb
  obtain ⟨hgw, hg1, hg2, hm⟩ := hg
  have hT : TransfN := H.N04 H.D01 H.D04 H.N01
  have hMaj : MajN := H.N12 hT H.N10 H.N11 H.M01 H.M02 I.kmid
  have hSupp : SuppN := H.N02 H.N01 H.N16 H.N17
  have hWin : WinN := fun b N g hb hN hg =>
    ⟨fun j hj => H.N06 hT H.D01 (H.D03 H.D06) b N j g hb hN hg hj, H.N08 H.D02 (H.D03 H.D06) H.D04 H.N01 H.N07 b N g hb hN hg⟩
  exact ⟨g, ⟨hgw, hg1, hg2, hm⟩, famGood I H b (by omega) _ (H.N03 H.D02 H.D04 H.N01 hSupp b g hb hgw)
    (H.N14 H.D04 H.D07 H.N01 hSupp b g hb hgw) (H.N13 hMaj b Hd K g p ρ hb hgw hpar hB) (H.N09 hWin b g hb hgw hm)
    (H.N05 hT H.D05 b g hb hgw)⟩

theorem mainNearCount_of (I : Inputs) (H : AllItems) : MainNearCount := by
  classical
  intro b hb
  obtain ⟨g, ⟨hgw, -, hg2, -⟩, c, hc, N₀, hN⟩ := goodN I H b hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine ⟨c / (b : ℝ) ^ 2, by positivity, max N₀ 4, fun N hNN => ?_⟩
  have h1 := hN N (le_trans (le_max_left _ _) hNN)
  have h4 : 4 ≤ N := le_trans (le_max_right _ _) hNN
  set G := (Ico (b ^ (2 * N)) (b ^ (2 * N + 1))).filter fun n => Ω n ≤ 2 ∧
        (∀ p ∈ n.primeFactors, xx b N ^ (1 / 167 : ℝ) < (p : ℝ)) ∧ PalExcept b (fN N) n with hG
  set S := (Sfam b (b ^ (2 * N + 1))).filter
      (fun n => Ω n ≤ 2 ∧ ∀ p ∈ n.primeFactors, xx b N ^ (1 / 167 : ℝ) < (p : ℝ)) with hS
  have hV : (0 : ℝ) < (VN b N : ℝ) := by unfold VN; exact_mod_cast pow_pos (by omega : 0 < b) _
  have hle : ∑ n ∈ S, aN b g N n ≤ (#G : ℝ) * ((1 / 2 : ℝ) ^ nN N / (VN b N : ℝ) ^ 2) := by
    have hsub : ∀ n ∈ S, aN b g N n ≠ 0 → n ∈ G := by
      intro n hn h0
      rw [hS, mem_filter] at hn
      obtain ⟨k1, k2, k3⟩ := H.N02 H.N01 H.N16 H.N17 b N n g hb h4 h0
      rw [hG, mem_filter, mem_Ico]
      exact ⟨⟨k1, k2⟩, hn.2.1, hn.2.2, k3⟩
    calc ∑ n ∈ S, aN b g N n = ∑ n ∈ S with aN b g N n ≠ 0, aN b g N n := (Finset.sum_filter_ne_zero S).symm
      _ ≤ ∑ n ∈ S with aN b g N n ≠ 0, (1 / 2 : ℝ) ^ nN N / (VN b N : ℝ) ^ 2 :=
          Finset.sum_le_sum fun n _ => H.N15 b N n g hb h4 hgw.1 hg2
      _ = (#(S.filter fun n => aN b g N n ≠ 0) : ℝ) * ((1 / 2 : ℝ) ^ nN N / (VN b N : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card fun n hn => hsub n (mem_filter.1 hn).1 (mem_filter.1 hn).2
  have h2 : c / Real.log (xx b N) ≤ (#G : ℝ) * ((1 / 2 : ℝ) ^ nN N / (VN b N : ℝ) ^ 2) := h1.trans hle
  have hp : (0 : ℝ) < (2 : ℝ) ^ nN N * (VN b N : ℝ) ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hp.le
  have e1 : (2 : ℝ) ^ nN N * (VN b N : ℝ) ^ 2 * ((#G : ℝ) * ((1 / 2 : ℝ) ^ nN N / (VN b N : ℝ) ^ 2)) = #G := by
    have : (2 : ℝ) ^ nN N * (1 / 2 : ℝ) ^ nN N = 1 := by rw [← mul_pow]; norm_num
    field_simp
    linear_combination (#G : ℝ) * this
  rw [e1] at h3
  have hf : 1 ≤ fN N := by unfold fN; omega
  have hVb : (b : ℝ) ^ (2 * fN N) = (b : ℝ) ^ 2 * (VN b N : ℝ) ^ 2 := by
    unfold VN; push_cast
    rw [← pow_mul, ← pow_add]; congr 1; omega
  calc c / (b : ℝ) ^ 2 * (2 : ℝ) ^ nN N * (b : ℝ) ^ (2 * fN N) / Real.log (xx b N)
      = (2 : ℝ) ^ nN N * (VN b N : ℝ) ^ 2 * (c / Real.log (xx b N)) := by rw [hVb]; field_simp
    _ ≤ _ := h3

/-- Agreement of all but the lowest `f` digits, `f ≤ 13N/50`, means distance below `n^(13/100)`. -/
theorem near_of_palExcept (b N n m : ℕ) (hb : 3 ≤ b) (hn : b ^ (2 * N) ≤ n) (h : n / b ^ fN N = m / b ^ fN N) :
    |(n : ℝ) - m| < (n : ℝ) ^ (13 / 100 : ℝ) := by
  have hbf : 0 < b ^ fN N := pow_pos (by omega) _
  have h1 := Nat.div_add_mod n (b ^ fN N)
  have h2 := Nat.div_add_mod m (b ^ fN N)
  have h3 := Nat.mod_lt n hbf
  have h4 := Nat.mod_lt m hbf
  rw [h] at h1
  generalize n % b ^ fN N = r1 at h1 h3
  generalize m % b ^ fN N = r2 at h2 h4
  have hd : |(n : ℝ) - m| < (b : ℝ) ^ fN N := by
    have k1 : n < m + b ^ fN N := by omega
    have k2 : m < n + b ^ fN N := by omega
    have k1' : (n : ℝ) < m + (b : ℝ) ^ fN N := by exact_mod_cast k1
    have k2' : (m : ℝ) < n + (b : ℝ) ^ fN N := by exact_mod_cast k2
    rw [abs_lt]; constructor <;> linarith
  refine hd.trans_le ?_
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hn' : ((b : ℝ) ^ (2 * N)) ≤ n := by exact_mod_cast hn
  calc (b : ℝ) ^ fN N = (b : ℝ) ^ ((fN N : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (b : ℝ) ^ (((2 * N : ℕ) : ℝ) * (13 / 100)) := by
        refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
        have : 50 * fN N ≤ 13 * N := by unfold fN; omega
        have h' : (50 : ℝ) * fN N ≤ 13 * N := by exact_mod_cast this
        push_cast; linarith
    _ = ((b : ℝ) ^ (2 * N)) ^ (13 / 100 : ℝ) := by
        rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hn' (by norm_num)

theorem mainNear_of_count (h : MainNearCount) : MainNear := by
  classical
  intro b hb
  obtain ⟨c, hc, N₀, hN⟩ := h b hb
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  set N := max N₀ (M + 1) with hNdef
  have hcount := hN N (le_max_left _ _)
  have hL : 0 < Real.log (xx b N) := Real.log_pos (xx_gt_one b N hb)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hpos := lt_of_lt_of_le
    (by positivity : 0 < c * (2 : ℝ) ^ nN N * (b : ℝ) ^ (2 * fN N) / Real.log (xx b N)) hcount
  obtain ⟨n, hn⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  rw [mem_filter, mem_Ico] at hn
  obtain ⟨⟨hn1, -⟩, hΩ, -, m, hm, hnm⟩ := hn
  have hlt := lt_pow_of b M N hb (by omega)
  have hle : n ≤ M := hM ⟨⟨by omega, hΩ⟩, m, hm, near_of_palExcept b N n m hb hn1 hnm⟩
  omega

/-- **All items give T1 and T2.** -/
theorem skeleton (I : Inputs) (H : AllItems) : (MainTheoremK ∧ MainCountK) ∧ (MainNear ∧ MainNearCount) :=
  ⟨⟨mainTheoremK_of_count (mainCountK_of I H), mainCountK_of I H⟩,
    mainNear_of_count (mainNearCount_of I H), mainNearCount_of I H⟩

end KappaP
