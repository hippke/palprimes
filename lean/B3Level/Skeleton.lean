import B3Level.SkelBlock
import Omega3.SkelLevel

/-!
# Skeleton: all targets from the item statements

`Ext` collects the statements of Omega3 (palprimes) and of item 0232 that are used; all of them are proved
(`B3Level/Final.lean` supplies the proofs), so `Ext` is not an assumption of the final theorems.
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B3Level

open B3Block

/-- Proved statements from other packages. -/
structure Ext : Prop where
  l09 : Omega3.ItemL09
  l11 : Omega3.ItemL11
  l12 : Omega3.ItemL12
  q03 : Omega3.ItemQ03
  sieve : L0232.Item_AbsCountB

theorem bigB3 : Palprimes.bigB 3 = 24 := rfl

theorem coprime24 (n : ℕ) : Nat.Coprime n (Palprimes.bigB 3) ↔ Nat.Coprime n 6 := by
  rw [bigB3, show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, show (6 : ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by norm_num)]

theorem xx3 (N : ℕ) : Omega3.xx 3 N = xN N := by simp [Omega3.xx, xN]

theorem xN_pos (N : ℕ) : 0 < xN N := by unfold xN; positivity

theorem one_lt_xN (N : ℕ) : 1 < xN N := one_lt_pow₀ (by norm_num) (by omega)

/-! ## The level -/

/-- **LevelTheorem.** -/
theorem levelTheorem (A : AllItems) (E : Ext) : LevelTheorem := by
  intro H K ρ θ hK hB hθ0 hθ hθρ
  -- the majorant, at a rate between 2θ and ρ
  set ψ : ℝ := (2 * θ + ρ) / 2 with hψ
  obtain ⟨p, C, hp0, hp1, hC, hMaj⟩ := maj_of_block A H K ρ ψ hK (by rw [hψ]; linarith) (by rw [hψ]; linarith) hB
  -- TL1, window start θ/2
  set κ : ℝ := min ((ψ - 2 * θ) / 4) ((1 - p) * θ / 64) with hκ
  have hg : 0 < ψ - 2 * θ := by rw [hψ]; linarith
  have h1p : 0 < 1 - p := by linarith
  have hpθ : 0 < (1 - p) * θ := mul_pos h1p hθ0
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ (ψ - 2 * θ) / 4 := min_le_left _ _
  have hκ2 : κ ≤ (1 - p) * θ / 64 := min_le_right _ _
  have hpκ : (1 - p) * κ ≤ κ := by nlinarith
  have hTL : Omega3.TL1w 3 g3 θ κ (θ / 2) :=
    A.C02 A.G01 E.l09 A.C01 H p ψ C θ (θ / 2) κ hp0 hp1 hC hκ0 (by linarith) (by linarith) hθ (by nlinarith)
      (by nlinarith) hMaj
  have hSS := E.l11 3 g3 θ κ (θ / 2) (by norm_num) A.G01.1 (by linarith) (by linarith) hκ0 hTL
  have hLK := E.l12 3 g3 (by norm_num) A.G01.1
  obtain ⟨c, hc, N₁, hN₁⟩ := A.L01 A.G01 θ κ hθ0 hθ hκ0 hLK hSS
  obtain ⟨N₂, hN₂⟩ := A.L03 θ c hθ0 hθ hc
  refine ⟨c / 2, by positivity, max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hNa : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : 1 ≤ N := le_trans (le_max_right _ _) hN
  have h1 := A.L02 N ⌊xN N ^ θ⌋₊ (Real.exp (-c * Real.sqrt (Real.log (xN N)))) (fun k hk => by
    have := hN₁ N hNa k hk
    rwa [xx3] at this)
  refine le_trans (le_of_eq ?_) (h1.trans (hN₂ N hNb))
  unfold levelAll
  have hset : (Icc 1 ⌊xN N ^ θ⌋₊).filter (fun q => Nat.Coprime q 6) =
      (Icc 1 ⌊xN N ^ θ⌋₊).filter (fun q => Nat.Coprime q (Palprimes.bigB 3)) :=
    Finset.filter_congr fun q _ => (coprime24 q).symm
  rw [hset]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hco := (Finset.mem_filter.1 hq).2
  have hρ : Omega3.rhoB 3 q = 1 := by unfold Omega3.rhoB; simp [hco]
  unfold Omega3.RW
  rw [A.D03 N q, A.D02 A.D01 N hNc, hρ, mul_one]

/-! ## The level in the shape of the Lean sieve -/

theorem levelSumB_le (N D : ℕ) :
    L0232.levelSumB 3 (palSet N) (palWeight N) (7 / 25) D ≤
      ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q 6), (3 : ℝ) ^ ω q * |wA N q - 7 / 25 / q| := by
  unfold L0232.levelSumB
  calc _ = ∑ d ∈ (Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (Palprimes.bigB 3)),
        (3 : ℝ) ^ ω d * |wA N d - 7 / 25 / d| := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hco := (Finset.mem_filter.1 hd).2.2
        have hρ : Omega3.rhoB 3 d = 1 := by unfold Omega3.rhoB; simp [hco]
        unfold L0232.RdB
        rw [hρ, mul_one]; rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => by positivity)
        obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hd
        exact Finset.mem_filter.2 ⟨h1, (coprime24 d).1 h3⟩

theorem levelSieveTheorem (A : AllItems) (E : Ext) : LevelSieveTheorem := by
  intro H K ρ θ hK hB hθ0 hθ hθρ
  obtain ⟨c, hc, N₀, h⟩ := levelTheorem A E H K ρ θ hK hB hθ0 hθ hθρ
  exact ⟨c, hc, N₀, fun N hN => (levelSumB_le N _).trans (h N hN)⟩

/-! ## Squares of primes -/

theorem palWeight_nonneg (A : AllItems) (N n : ℕ) : 0 ≤ palWeight N n := (A.O01 N n).1

theorem wA_nonneg (A : AllItems) (N q : ℕ) : 0 ≤ wA N q := by
  unfold wA
  refine Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · exact palWeight_nonneg A N n
  · exact le_rfl

/-- **SquaresTheorem.** -/
theorem squaresTheorem (A : AllItems) (E : Ext) : SquaresTheorem := by
  intro H K ρ c₀ c₁ hK hB hc₀ hc₀₁ hc₁ hc₁ρ
  set ψ : ℝ := (2 * c₁ + ρ) / 2 with hψ
  obtain ⟨p, C, hp0, hp1, hC, hMaj⟩ := maj_of_block A H K ρ ψ hK (by rw [hψ]; linarith) (by rw [hψ]; linarith) hB
  obtain ⟨C', hC', hnum⟩ := A.Q04 A.G01 H p ψ C c₁ hp0 hp1 hC (by linarith) hc₁ (by rw [hψ]; linarith)
  refine A.Q05 (fun N r => wA N (r ^ 2)) c₀ c₁ C' ((1 - p) / 24) (fun N r => wA_nonneg A N _) hc₀ hc₀₁ hc₁ hC'
    (by have : 0 < 1 - p := by linarith
        positivity) (fun N Q hQ hQx => ?_)
  obtain ⟨j, t, hj1, hjN, hjQ, ht, hle⟩ := hnum N Q hQ hQx
  obtain ⟨P, hP⟩ := hMaj N
  have h := A.Q03 A.G01 A.Q01 A.Q02 E.q03 N H p _ P hp0 hp1 (by positivity) hP Q j t (by omega) hj1 hjN hjQ ht
  have hD : ∀ N q : ℕ, Omega3.AW 3 g3 N q = wA N q := A.D03
  simp only [hD] at h
  exact h.trans hle

/-! ## Ω ≤ 3 -/

theorem xN_large (X : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, X ≤ xN N := by
  obtain ⟨N₀, h⟩ := Omega3.xx_large 3 (by norm_num) X
  exact ⟨N₀, fun N hN => by rw [← xx3]; exact h N hN⟩

theorem mem_palSet {N n : ℕ} (h : n ∈ palSet N) :
    3 ^ (2 * N) ≤ n ∧ n < 3 ^ (2 * N + 1) ∧ (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.Coprime n 6 := by
  simp only [palSet, mem_filter, mem_Ico] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem mem_palSet_lt {N n : ℕ} (h : n ∈ palSet N) : (n : ℝ) < xN N := by
  unfold xN; exact_mod_cast (mem_palSet h).2.1

/-- **Ω ≤ 3, counting form.** -/
theorem omega3Count (A : AllItems) (E : Ext) : Omega3CountFromBlock := by
  classical
  intro H K ρ hK hρ hB
  obtain ⟨cl, hcl, Nl, hNl⟩ := levelSieveTheorem A E H K ρ (17 / 50) hK hB (by norm_num) (by norm_num) (by linarith)
  obtain ⟨η, hη, Ns, hNs⟩ := squaresTheorem A E H K ρ (1 / 250) (83 / 250) hK hB (by norm_num) (by norm_num)
    (by norm_num) (by linarith)
  obtain ⟨c, hc, B, hB0, y₀, hsieve⟩ := E.sieve 3 (by norm_num)
  obtain ⟨Na, hNa⟩ := A.O02 (c / 4) B cl η (by positivity) hB0 hcl hη
  obtain ⟨Nx, hNx⟩ := xN_large ((max y₀ 1) ^ (50 / 17 : ℝ))
  refine ⟨c / 10, by positivity, max (max (max Nl Ns) (max Na Nx)) 1, fun N hN => ?_⟩
  have hl : Nl ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
  have hs : Ns ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
  have ha : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hxn : Nx ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hx0 := xN_pos N
  have hx1 := one_lt_xN N
  have hL0 : 0 < Real.log (xN N) := Real.log_pos hx1
  set y : ℝ := xN N ^ (17 / 50 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hpw : ∀ e : ℝ, y ^ e = xN N ^ (17 / 50 * e) := fun e => by rw [hy, ← Real.rpow_mul hx0.le]
  have hyy : y₀ ≤ y := by
    have h1 := Real.rpow_le_rpow (by positivity) (hNx N hxn) (show (0 : ℝ) ≤ 17 / 50 by norm_num)
    rw [← Real.rpow_mul (by positivity), show (50 / 17 : ℝ) * (17 / 50) = 1 by norm_num, Real.rpow_one] at h1
    exact (le_max_left _ _).trans h1
  have hlogy : Real.log y = 17 / 50 * Real.log (xN N) := by rw [hy, Real.log_rpow hx0]
  -- the sieve
  have key := hsieve y hyy (palSet N) (palWeight N) (7 / 25) (fun n hn => ?_) (fun n => palWeight_nonneg A N n)
    (by norm_num)
  swap
  · obtain ⟨h1, -, -, h4⟩ := mem_palSet hn
    refine ⟨?_, ?_, (coprime24 n).2 h4⟩
    · have : 3 ^ 2 ≤ 3 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [hpw, show (17 / 50 : ℝ) * (1 / Omega3.thS) = 1 by norm_num [Omega3.thS], Real.rpow_one]
      exact mem_palSet_lt hn
  -- the level sum and the square sum
  have hlev := hNl N hl
  have hsq : L0194.sqSum (palSet N) (palWeight N) y ≤ xN N ^ (-η) := by
    refine le_trans (le_of_eq ?_) (hNs N hs)
    unfold L0194.sqSum L0194.Pset
    rw [hpw, hpw, show (17 / 50 : ℝ) * Omega3.UU = 83 / 250 by norm_num [Omega3.UU],
      show (17 / 50 : ℝ) * Omega3.mm = 1 / 250 by norm_num [Omega3.mm]]
    rfl
  have herr := hNa N ha
  have hBl := mul_le_mul_of_nonneg_left hlev hB0
  have hmain : c * (7 / 25) / Real.log y = c * (14 / 17) / Real.log (xN N) := by
    rw [hlogy]; field_simp; norm_num
  have hgood : c / 2 / Real.log (xN N) ≤ L0194.goodSum (palSet N) (palWeight N) y := by
    have e : c * (14 / 17) / Real.log (xN N) - c / 4 / Real.log (xN N) =
        c * (39 / 68) / Real.log (xN N) := by field_simp; norm_num
    have e2 : c / 2 / Real.log (xN N) ≤ c * (39 / 68) / Real.log (xN N) :=
      div_le_div_of_nonneg_right (by linarith) hL0.le
    linarith
  -- removal of the weights
  set G := (palSet N).filter fun n => Ω n ≤ 3 ∧ ∀ p ∈ n.primeFactors, xN N ^ (1 / 250 : ℝ) < (p : ℝ) with hG
  have hmm : y ^ Omega3.mm = xN N ^ (1 / 250 : ℝ) := by
    rw [hpw, show (17 / 50 : ℝ) * Omega3.mm = 1 / 250 by norm_num [Omega3.mm]]
  have hcount : L0194.goodSum (palSet N) (palWeight N) y ≤ (G.card : ℝ) * (2 / 5 : ℝ) ^ (N + 1) := by
    unfold L0194.goodSum
    rw [← Finset.sum_filter, ← nsmul_eq_mul]
    have hGe : (palSet N).filter (fun n => L0194.IsGood y n) = G := by
      rw [hG]
      refine Finset.filter_congr fun n _ => ?_
      unfold L0194.IsGood
      rw [hmm]
    rw [hGe]
    exact Finset.sum_le_card_nsmul _ _ _ fun n _ => (A.O01 N n).2.1
  -- log x ≤ 4 N
  have hlogx : Real.log (xN N) ≤ 4 * N := by
    unfold xN
    rw [Real.log_pow]
    have h3 : Real.log 3 ≤ 1.1 := by
      have := Real.log_three_lt_d9; linarith
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    push_cast
    nlinarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h1 : c / 2 / (4 * N) ≤ (G.card : ℝ) * (2 / 5 : ℝ) ^ (N + 1) :=
    le_trans (div_le_div_of_nonneg_left (by positivity) hL0 hlogx) (hgood.trans hcount)
  have h52 : (5 / 2 : ℝ) ^ N * (2 / 5 : ℝ) ^ (N + 1) = 2 / 5 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 5 / 2 * (5 / 2) ^ N by positivity)
  have e3 : 5 / 2 * (5 / 2 : ℝ) ^ N * ((G.card : ℝ) * (2 / 5 : ℝ) ^ (N + 1)) = G.card := by
    calc _ = 5 / 2 * ((5 / 2 : ℝ) ^ N * (2 / 5 : ℝ) ^ (N + 1)) * G.card := by ring
      _ = _ := by rw [h52]; ring
  rw [e3] at h2
  refine le_trans ?_ h2
  have e4 : 5 / 2 * (5 / 2 : ℝ) ^ N * (c / 2 / (4 * N)) = 5 / 16 * (c * (5 / 2 : ℝ) ^ N / N) := by
    field_simp; norm_num
  rw [e4]
  have : 0 ≤ c * (5 / 2 : ℝ) ^ N / N := by positivity
  have e5 : c / 10 * (5 / 2 : ℝ) ^ N / N = 1 / 10 * (c * (5 / 2 : ℝ) ^ N / N) := by ring
  rw [e5]; linarith

/-- **Ω ≤ 3 from a block with rate above 0.68.** -/
theorem omega3FromBlock_of_count (h : Omega3CountFromBlock) : Omega3FromBlock := by
  intro H K ρ hK hρ hB
  obtain ⟨c, hc, N₀, hcount⟩ := h H K ρ hK hρ hB
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  set N := max N₀ (M + 1) with hN
  have hN1 : 1 ≤ N := le_trans (by omega) (le_max_right N₀ (M + 1))
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 := hcount N (le_max_left _ _)
  have hpos : (0 : ℝ) < c * (5 / 2 : ℝ) ^ N / N := by positivity
  obtain ⟨n, hn⟩ := Finset.card_pos.1 (by exact_mod_cast lt_of_lt_of_le hpos h1)
  obtain ⟨hnP, hn3, -⟩ := Finset.mem_filter.1 hn
  obtain ⟨hlo, -, hpal, -⟩ := mem_palSet hnP
  have h3 : N < 3 ^ N := Nat.lt_pow_self (by norm_num)
  have h4 : 3 ^ N ≤ 3 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : n ≤ M := hM ⟨hpal, by omega, hn3⟩
  have : M + 1 ≤ N := le_max_right _ _
  omega

theorem omega3FromBlock (A : AllItems) (E : Ext) : Omega3FromBlock := omega3FromBlock_of_count (omega3Count A E)

/-! ## The degree-8 block -/

theorem level8 (A : AllItems) (E : Ext) (h8 : ∃ K : ℕ, 1 ≤ K ∧ BlockHyp 8 K (6739 / 10000)) : Level8 := by
  obtain ⟨K, hK, hB⟩ := h8
  exact ⟨fun θ h0 h1 => levelTheorem A E 8 K _ θ hK hB h0 (by linarith) (by linarith),
    fun c₀ c₁ h0 h01 h1 => squaresTheorem A E 8 K _ c₀ c₁ hK hB h0 h01 (by linarith) (by linarith)⟩

theorem wA_one (A : AllItems) (N : ℕ) (hN : 1 ≤ N) : wA N 1 = 7 / 25 := by
  rw [← A.D03 N 1]; exact A.D02 A.D01 N hN

theorem wA_zero (N d : ℕ) (hd : ¬ Nat.Coprime d 6) : wA N d = 0 := by
  unfold wA
  refine Finset.sum_eq_zero fun n hn => ?_
  have : ¬ d ∣ n := fun h => hd (Nat.Coprime.coprime_dvd_left h (mem_palSet hn).2.2.2)
  simp [this]

theorem sieve8Input (A : AllItems) (h8 : Level8) : Sieve8Input := by
  classical
  obtain ⟨c, hc, N₁, h1⟩ := h8.1 (3369 / 10000) (by norm_num) (by norm_num)
  obtain ⟨η, hη, N₂, h2⟩ := h8.2 (3369 / 10000 * (7 / 1000)) ((2 - 3369 / 10000) / 5) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨c, η, hc, hη, max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 1 ≤ N := le_trans (le_max_right _ _) hN
  refine ⟨fun n hn => ?_, wA_one A N hN3, ?_, h2 N hN2⟩
  · obtain ⟨hlo, -, -, h6⟩ := mem_palSet hn
    have : 1 ≤ 3 ^ (2 * N) := Nat.one_le_pow _ _ (by norm_num)
    exact ⟨by omega, mem_palSet_lt hn, h6, (A.O01 N n).1, (A.O01 N n).2.2⟩
  · refine le_trans ?_ (h1 N hN1)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun d _ => ?_
    by_cases h6 : Nat.Coprime d 6
    · rw [ite_eq_left h6, ite_eq_left h6, mul_one]
      by_cases hs : Squarefree d
      · rw [ite_eq_left hs]
      · rw [ite_eq_right hs]; positivity
    · rw [ite_eq_right h6, ite_eq_right h6, wA_zero N d h6]
      by_cases hs : Squarefree d
      · rw [ite_eq_left hs]; simp
      · rw [ite_eq_right hs]

/-- The three targets. -/
theorem skeleton (A : AllItems) (E : Ext) :
    LevelTheorem ∧ SquaresTheorem ∧ LevelSieveTheorem ∧ Omega3CountFromBlock ∧ Omega3FromBlock :=
  ⟨levelTheorem A E, squaresTheorem A E, levelSieveTheorem A E, omega3Count A E, omega3FromBlock A E⟩

end B3Level
