import B4Level.Statements
import Omega3.SkelLevel

/-!
# Skeleton: all targets from the item statements

`Ext` collects the statements of Omega3 (palprimes) and of item 0232 that are used; all of them are proved
(`B4Level/FinalExt.lean`), so `Ext` is not an assumption of the final theorems. `BlockStmt` comes from `B4Block`.
-/

set_option linter.style.longLine false

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B4Level

open B3Block (box)

/-- Proved statements from other packages. -/
structure Ext : Prop where
  l09 : Omega3.ItemL09
  l11 : Omega3.ItemL11
  l12 : Omega3.ItemL12
  l13 : Omega3.ItemL13
  q03 : Omega3.ItemQ03
  sieve : L0232.Item_AbsCountB

theorem bigB4 : Palprimes.bigB 4 = 60 := rfl

theorem xx4 (N : ℕ) : Omega3.xx 4 N = xN N := by simp [Omega3.xx, xN]

theorem xN_pos (N : ℕ) : 0 < xN N := by unfold xN; positivity

theorem one_lt_xN (N : ℕ) : 1 < xN N := one_lt_pow₀ (by norm_num) (by omega)

/-! ## The block gives the majorant -/

/-- The majorant. -/
theorem maj_pointwise (A : AllItems) (H K N M : ℕ) (μ : (Fin K → ℤ) → ℝ) (p : ℝ) (hL : IsLaw H K μ)
    (hmaj : ∀ y : Fin K → ℝ, ∏ k, ‖Omega3.Gg 4 g4 (y k)‖ ^ p ≤
      ∑ v ∈ box H K, μ v * Real.cos (2 * Real.pi * ∑ k, (v k : ℝ) * y k))
    (hp0 : 0 < p) (hM : M * K ≤ N) (α : ℝ) :
    ‖Omega3.fg 4 g4 N α‖ ^ p ≤ blockP H K μ N M α := by
  set y : Fin M → Fin K → ℝ := fun m i => (palC N (N - M * K + m * K + i) : ℝ) * α with hy
  have h1 := A.G03 A.G01 K M N α hM
  have h2 : blockP H K μ N M α =
      ∏ m, ∑ v ∈ box H K, μ v * Real.cos (∑ j, (v j : ℝ) * (2 * Real.pi * y m j)) := by
    rw [A.B04 H K M μ hL fun m j => 2 * Real.pi * y m j]
    unfold blockP
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 2
    unfold carW
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy]; ring
  have h3 : ∀ m, ∏ i : Fin K, ‖Omega3.Gg 4 g4 (y m i)‖ ^ p ≤
      ∑ v ∈ box H K, μ v * Real.cos (∑ j, (v j : ℝ) * (2 * Real.pi * y m j)) := fun m => by
    refine (hmaj (y m)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnn : ∀ m : Fin M, 0 ≤ ∏ i : Fin K, ‖Omega3.Gg 4 g4 (y m i)‖ := fun m =>
    Finset.prod_nonneg fun i _ => norm_nonneg _
  calc ‖Omega3.fg 4 g4 N α‖ ^ p ≤ (∏ m : Fin M, ∏ i : Fin K, ‖Omega3.Gg 4 g4 (y m i)‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
    _ = ∏ m : Fin M, (∏ i : Fin K, ‖Omega3.Gg 4 g4 (y m i)‖) ^ p :=
        (Real.finsetProd_rpow _ _ (fun m _ => hnn m) _).symm
    _ = ∏ m : Fin M, ∏ i : Fin K, ‖Omega3.Gg 4 g4 (y m i)‖ ^ p :=
        Finset.prod_congr rfl fun m _ => (Real.finsetProd_rpow _ _ (fun i _ => norm_nonneg _) _).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun m _ => Finset.prod_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
        (fun m _ => h3 m)
    _ = _ := h2.symm

/-- **The block gives the majorant.** -/
theorem maj_of_block (A : AllItems) (hR : NoCarry) (H K : ℕ) (p ρ : ℝ) (hH : H ≤ 12) (hK : 1 ≤ K) (hp0 : 0 < p)
    (hρ : 0 ≤ ρ) (hB : BlockHyp p H K ρ) : MajStmt H p ρ ((4 : ℝ) ^ (ρ * (K : ℝ))) := by
  obtain ⟨μ, hL, hmaj, h0⟩ := hB
  intro N
  set M := N / K with hM
  have hMK : M * K ≤ N := Nat.div_mul_le_self N K
  refine ⟨blockP H K μ N M, fun α => maj_pointwise A H K N M μ p hL hmaj hp0 hMK α, ?_⟩
  intro Qs β Td hQ hTd hw
  refine (A.B07 A.B05 A.B06 H K N M μ hMK hL Qs β Td hQ hTd hw).trans ?_
  have hdiag : carNu H K μ N M ≤ (4 : ℝ) ^ (ρ * (K : ℝ)) * (4 : ℝ) ^ (-ρ * (N : ℝ)) := by
    rw [A.R01 hR H K N M μ hH hMK]
    calc μ 0 ^ M ≤ ((4 : ℝ) ^ (-ρ * (K : ℝ))) ^ M := pow_le_pow_left₀ (hL.nonneg 0) h0 M
      _ = (4 : ℝ) ^ (-ρ * ((K : ℝ) * (M : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
      _ ≤ _ := A.B09 K N ρ hK hρ
  have := mul_le_mul_of_nonneg_left hdiag (show 0 ≤ ∑ q ∈ Qs, (q : ℝ) from Finset.sum_nonneg fun q _ => by positivity)
  linarith

/-! ## The level -/

/-- **LevelTheorem.** -/
theorem levelTheorem (A : AllItems) (E : Ext) : LevelTheorem := by
  intro hR H K p ρ θ hH hK hp0 hp1 hB hθ0 hθ hθρ
  have hMaj := maj_of_block A hR H K p ρ hH hK hp0 (by linarith) hB
  -- TL1, window start θ/2
  set κ : ℝ := min ((ρ - 2 * θ) / 4) ((1 - p) * θ / 64) with hκ
  have hg : 0 < ρ - 2 * θ := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hpθ : 0 < (1 - p) * θ := mul_pos h1p hθ0
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ (ρ - 2 * θ) / 4 := min_le_left _ _
  have hκ2 : κ ≤ (1 - p) * θ / 64 := min_le_right _ _
  have hpκ : (1 - p) * κ ≤ κ := by nlinarith
  have hTL : Omega3.TL1w 4 g4 θ κ (θ / 2) :=
    A.C02 A.G01 E.l09 A.C01 H p ρ _ θ (θ / 2) κ hp0 hp1 (by positivity) hκ0 (by linarith) (by linarith) hθ
      (by nlinarith) (by nlinarith) hMaj
  have hSS := E.l11 4 g4 θ κ (θ / 2) (by norm_num) A.G01.1 (by linarith) (by linarith) hκ0 hTL
  have hLK := E.l12 4 g4 (by norm_num) A.G01.1
  obtain ⟨c, hc, N₁, hN₁⟩ := A.L01 A.G01 θ κ hθ0 hθ hκ0 hLK hSS
  obtain ⟨N₂, hN₂⟩ := A.L03 θ c hθ0 hθ hc
  refine ⟨c / 2, by positivity, max N₁ N₂, fun N hN => ?_⟩
  have hNa : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNb : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have h1 := A.L02 N ⌊xN N ^ θ⌋₊ (Real.exp (-c * Real.sqrt (Real.log (xN N)))) (fun k hk => by
    have := hN₁ N hNa k hk
    rwa [xx4] at this)
  refine le_trans (le_of_eq ?_) (h1.trans (hN₂ N hNb))
  unfold levelAll
  rw [bigB4]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hco : Nat.Coprime q 60 := (Finset.mem_filter.1 hq).2
  have hρ : Omega3.rhoB 4 q = 1 := by unfold Omega3.rhoB; rw [bigB4]; simp [hco]
  unfold Omega3.RW Omega3.XW
  rw [A.D03 N q, A.D03 N 1, hρ, mul_one]

/-! ## The level in the shape of the Lean sieve -/

theorem levelSumB_le (N D : ℕ) :
    L0232.levelSumB 4 (palSet N) (palWeight N) (wA N 1) D ≤
      ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q 60), (3 : ℝ) ^ ω q * |wA N q - wA N 1 / q| := by
  unfold L0232.levelSumB
  rw [bigB4]
  calc _ = ∑ d ∈ (Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d 60),
        (3 : ℝ) ^ ω d * |wA N d - wA N 1 / d| := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hco : Nat.Coprime d 60 := (Finset.mem_filter.1 hd).2.2
        have hρ : Omega3.rhoB 4 d = 1 := by unfold Omega3.rhoB; rw [bigB4]; simp [hco]
        unfold L0232.RdB
        rw [hρ, mul_one]; rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => by positivity)
        obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hd
        exact Finset.mem_filter.2 ⟨h1, h3⟩

/-- The total weight is bounded below (Omega3's L13 at `b = 4`). -/
theorem wA_lower (A : AllItems) (E : Ext) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c ≤ wA N 1 := by
  obtain ⟨c, hc, N₀, h⟩ := E.l13 4 g4 (by norm_num) A.G01.1 A.G01.2.1 A.G01.2.2.1
  exact ⟨c, hc, N₀, fun N hN => by rw [← A.D03 N 1]; exact h N hN⟩

theorem levelSieveB4 (A : AllItems) (E : Ext) (h : LevelB4) : LevelSieveB4 := by
  obtain ⟨c, hc, N₀, h⟩ := h (17 / 50) (by norm_num) (by norm_num)
  exact ⟨⟨c, hc, N₀, fun N hN => (levelSumB_le N _).trans (h N hN)⟩, wA_lower A E⟩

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
  intro hR H K p ρ c₀ c₁ hH hK hp0 hp1 hB hc₀ hc₀₁ hc₁ hc₁ρ
  have hMaj := maj_of_block A hR H K p ρ hH hK hp0 (by linarith) hB
  obtain ⟨C', hC', hnum⟩ := A.Q04 A.G01 H p ρ _ c₁ hp0 hp1
    (show (0 : ℝ) ≤ (4 : ℝ) ^ (ρ * (K : ℝ)) by positivity) (by linarith) hc₁ hc₁ρ
  refine A.Q05 (fun N r => wA N (r ^ 2)) c₀ c₁ C' ((1 - p) / 24) (fun N r => wA_nonneg A N _) hc₀ hc₀₁ hc₁ hC'
    (by have : 0 < 1 - p := by linarith
        positivity) (fun N Q hQ hQx => ?_)
  obtain ⟨j, t, hj1, hjN, hjQ, ht, hle⟩ := hnum N Q hQ hQx
  obtain ⟨P, hP⟩ := hMaj N
  have h := A.Q03 A.G01 A.Q01 A.Q02 E.q03 N H p _ P hp0 hp1 (by positivity) hP Q j t (by omega) hj1 hjN hjQ ht
  have hD : ∀ N q : ℕ, Omega3.AW 4 g4 N q = wA N q := A.D03
  simp only [hD] at h
  exact h.trans hle

/-! ## The block of `B4Block` -/

theorem levelB4 (A : AllItems) (E : Ext) (B : BlockStmt) : LevelB4 := by
  obtain ⟨hR, K, hK, hB⟩ := B
  exact fun θ h0 h1 => levelTheorem A E hR 6 K _ _ θ (by norm_num) hK (by norm_num) (by norm_num) hB h0 (by linarith)
    (by linarith)

theorem squaresB4 (A : AllItems) (E : Ext) (B : BlockStmt) : SquaresB4 := by
  obtain ⟨hR, K, hK, hB⟩ := B
  exact fun c₀ c₁ h0 h01 h1 => squaresTheorem A E hR 6 K _ _ c₀ c₁ (by norm_num) hK (by norm_num) (by norm_num) hB h0 h01
    (by linarith) (by linarith)

/-! ## Ω ≤ 3 -/

theorem xN_large (X : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, X ≤ xN N := by
  obtain ⟨N₀, h⟩ := Omega3.xx_large 4 (by norm_num) X
  exact ⟨N₀, fun N hN => by rw [← xx4]; exact h N hN⟩

theorem mem_palSet {N n : ℕ} (h : n ∈ palSet N) :
    4 ^ (2 * N) ≤ n ∧ n < 4 ^ (2 * N + 1) ∧ (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.Coprime n 60 := by
  simp only [palSet, mem_filter, mem_Ico] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem mem_palSet_lt {N n : ℕ} (h : n ∈ palSet N) : (n : ℝ) < xN N := by
  unfold xN; exact_mod_cast (mem_palSet h).2.1

/-- **Ω ≤ 3, counting form.** -/
theorem countB4 (A : AllItems) (E : Ext) (hL : LevelSieveB4) (hS : SquaresB4) : CountB4 := by
  classical
  obtain ⟨⟨cl, hcl, Nl, hNl⟩, cX, hcX, NX, hNX⟩ := hL
  obtain ⟨η, hη, Ns, hNs⟩ := hS (1 / 250) (83 / 250) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hc, B, hB0, y₀, hsieve⟩ := E.sieve 4 (by norm_num)
  obtain ⟨Na, hNa⟩ := A.O02 (c * cX) B cl η (by positivity) hB0 hcl hη
  obtain ⟨Nx, hNx⟩ := xN_large ((max y₀ 1) ^ (50 / 17 : ℝ))
  refine ⟨c * cX, by positivity, max (max (max Nl Ns) (max Na Nx)) (max NX 1), fun N hN => ?_⟩
  have hl : Nl ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
  have hs : Ns ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
  have ha : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hxn : Nx ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hX := hNX N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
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
  have key := hsieve y hyy (palSet N) (palWeight N) (wA N 1) (fun n hn => ?_) (fun n => palWeight_nonneg A N n)
    (wA_nonneg A N 1)
  swap
  · obtain ⟨h1, -, -, h4⟩ := mem_palSet hn
    refine ⟨?_, ?_, h4⟩
    · have : 4 ^ 2 ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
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
  have hmain : c * cX * (50 / 17) / Real.log (xN N) ≤ c * wA N 1 / Real.log y := by
    rw [hlogy]
    have e : c * wA N 1 / (17 / 50 * Real.log (xN N)) = c * wA N 1 * (50 / 17) / Real.log (xN N) := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have := mul_le_mul_of_nonneg_left hX hc.le
    linarith
  have hgood : c * cX * (33 / 17) / Real.log (xN N) ≤ L0194.goodSum (palSet N) (palWeight N) y := by
    have e : c * cX * (50 / 17) / Real.log (xN N) - c * cX / Real.log (xN N) =
        c * cX * (33 / 17) / Real.log (xN N) := by field_simp; norm_num
    linarith
  -- removal of the weights
  set G := (palSet N).filter fun n => Ω n ≤ 3 ∧ ∀ p ∈ n.primeFactors, xN N ^ (1 / 250 : ℝ) < (p : ℝ) with hG
  have hmm : y ^ Omega3.mm = xN N ^ (1 / 250 : ℝ) := by
    rw [hpw, show (17 / 50 : ℝ) * Omega3.mm = 1 / 250 by norm_num [Omega3.mm]]
  have hcount : L0194.goodSum (palSet N) (palWeight N) y ≤ (G.card : ℝ) * (3 / 10 : ℝ) ^ (N + 1) := by
    unfold L0194.goodSum
    rw [← Finset.sum_filter, ← nsmul_eq_mul]
    have hGe : (palSet N).filter (fun n => L0194.IsGood y n) = G := by
      rw [hG]
      refine Finset.filter_congr fun n _ => ?_
      unfold L0194.IsGood
      rw [hmm]
    rw [hGe]
    exact Finset.sum_le_card_nsmul _ _ _ fun n _ => (A.O01 N n).2.1
  -- log x ≤ 6 N
  have hlogx : Real.log (xN N) ≤ 6 * N := by
    unfold xN
    rw [Real.log_pow]
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    push_cast
    nlinarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h1 : c * cX * (33 / 17) / (6 * N) ≤ (G.card : ℝ) * (3 / 10 : ℝ) ^ (N + 1) :=
    le_trans (div_le_div_of_nonneg_left (by positivity) hL0 hlogx) (hgood.trans hcount)
  have h52 : (10 / 3 : ℝ) ^ N * (3 / 10 : ℝ) ^ (N + 1) = 3 / 10 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 / 3 * (10 / 3) ^ N by positivity)
  have e3 : 10 / 3 * (10 / 3 : ℝ) ^ N * ((G.card : ℝ) * (3 / 10 : ℝ) ^ (N + 1)) = G.card := by
    calc _ = 10 / 3 * ((10 / 3 : ℝ) ^ N * (3 / 10 : ℝ) ^ (N + 1)) * G.card := by ring
      _ = _ := by rw [h52]; ring
  rw [e3] at h2
  refine le_trans ?_ h2
  have e4 : 10 / 3 * (10 / 3 : ℝ) ^ N * (c * cX * (33 / 17) / (6 * N)) = 55 / 51 * (c * cX * (10 / 3 : ℝ) ^ N / N) := by
    field_simp; norm_num
  rw [e4]
  have : 0 ≤ c * cX * (10 / 3 : ℝ) ^ N / N := by positivity
  linarith

/-- **Ω ≤ 3 in base 4.** -/
theorem omega3B4_of_count (h : CountB4) : Omega3B4 := by
  obtain ⟨c, hc, N₀, hcount⟩ := h
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  set N := max N₀ (M + 1) with hN
  have hN1 : 1 ≤ N := le_trans (by omega) (le_max_right N₀ (M + 1))
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 := hcount N (le_max_left _ _)
  have hpos : (0 : ℝ) < c * (10 / 3 : ℝ) ^ N / N := by positivity
  obtain ⟨n, hn⟩ := Finset.card_pos.1 (by exact_mod_cast lt_of_lt_of_le hpos h1)
  obtain ⟨hnP, hn3, -⟩ := Finset.mem_filter.1 hn
  obtain ⟨hlo, -, hpal, -⟩ := mem_palSet hnP
  have h3 : N < 4 ^ N := Nat.lt_pow_self (by norm_num)
  have h4 : 4 ^ N ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : n ≤ M := hM ⟨hpal, by omega, hn3⟩
  have : M + 1 ≤ N := le_max_right _ _
  omega

/-- All targets from the items, the proved external inputs and the block. -/
theorem skeleton (A : AllItems) (E : Ext) :
    LevelTheorem ∧ SquaresTheorem ∧ (BlockStmt → LevelB4 ∧ SquaresB4 ∧ LevelSieveB4 ∧ CountB4 ∧ Omega3B4) := by
  refine ⟨levelTheorem A E, squaresTheorem A E, fun B => ?_⟩
  have h1 := levelB4 A E B
  have h2 := squaresB4 A E B
  have h3 := levelSieveB4 A E h1
  have h4 := countB4 A E h3 h2
  exact ⟨h1, h2, h3, h4, omega3B4_of_count h4⟩

end B4Level
