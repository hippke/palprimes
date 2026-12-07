import B2Cons.Statements
import Palprimes.MainTerm.Decomp

set_option linter.style.longLine false

open Finset

namespace B2Cons.W04

open Palprimes.Greaves

lemma mem_PZ (z u : ℝ) (p : ℕ) : p ∈ primesZU z u ↔ p.Prime ∧ (p : ℝ) < u ∧ z ≤ (p : ℝ) := by
  classical
  unfold primesZU
  simp only [Finset.mem_filter, mem_primesBelow, and_assoc]

lemma PZ_self (z : ℝ) : primesZU z z = ∅ := by
  ext p
  rw [mem_PZ]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  · intro h
    exact absurd h (by simp)

lemma gB_nonneg' (p : ℕ) : 0 ≤ Palprimes.MT.gB 2 p := by
  unfold Palprimes.MT.gB
  split_ifs
  · positivity
  · exact le_rfl

lemma split_PZ (z u w : ℝ) (F : ℕ → ℝ) (hzu : z ≤ u) (huw : u ≤ w) :
    ∑ p ∈ primesZU z w, F p = ∑ p ∈ primesZU z u, F p + ∑ p ∈ primesZU u w, F p := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (primesZU z w) (fun p : ℕ => (p : ℝ) < u) F]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, mem_PZ]
    constructor
    · rintro ⟨⟨hp, -, hz⟩, hlt⟩
      exact ⟨hp, hlt, hz⟩
    · rintro ⟨hp, hlt, hz⟩
      exact ⟨⟨hp, by linarith, hz⟩, hlt⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, mem_PZ, not_lt]
    constructor
    · rintro ⟨⟨hp, hpw, -⟩, hup⟩
      exact ⟨hp, hpw, hup⟩
    · rintro ⟨hp, hpw, hup⟩
      exact ⟨⟨hp, hpw, by linarith⟩, hup⟩

/-- The cells `[y^(c j), y^(c (j+1)))` tile `[y^(c 0), y^(c K))`. -/
lemma tele (F : ℕ → ℝ) (c : ℕ → ℝ) (y : ℝ) (hy : 1 ≤ y) (hmono : Monotone c) (K : ℕ) :
    ∑ j ∈ Finset.range K, ∑ p ∈ primesZU (y ^ c j) (y ^ c (j + 1)), F p =
      ∑ p ∈ primesZU (y ^ c 0) (y ^ c K), F p := by
  induction K with
  | zero => simp [PZ_self]
  | succ K ih =>
    have h1 : y ^ c 0 ≤ y ^ c K := Real.rpow_le_rpow_of_exponent_le hy (hmono (Nat.zero_le K))
    have h2 : y ^ c K ≤ y ^ c (K + 1) := Real.rpow_le_rpow_of_exponent_le hy (hmono (Nat.le_succ K))
    rw [Finset.sum_range_succ, ih, split_PZ (y ^ c 0) (y ^ c K) (y ^ c (K + 1)) F h1 h2]

lemma unif_close (f : ℝ → ℝ) (a v ω δ : ℝ)
    (hδ : ∀ x ∈ Set.Icc a v, ∀ y ∈ Set.Icc a v, dist x y < δ → dist (f x) (f y) < ω)
    (x y : ℝ) (hx : x ∈ Set.Icc a v) (hy : y ∈ Set.Icc a v) (h : |x - y| < δ) : |f x - f y| < ω := by
  have := hδ x hx y hy (by rwa [Real.dist_eq])
  rwa [Real.dist_eq] at this

/-- The cell sum is at most `(f c + ω)` times the cell's density sum. -/
lemma cell_upper (f : ℝ → ℝ) (a v ω δ y c d : ℝ) (hy : 1 < y) (ha : a ≤ c) (hcd : c < d) (hdv : d ≤ v)
    (hδc : d - c < δ) (hu : ∀ s ∈ Set.Icc a v, ∀ t ∈ Set.Icc a v, |s - t| < δ → |f s - f t| < ω) :
    ∑ p ∈ primesZU (y ^ c) (y ^ d), Palprimes.MT.gB 2 p * f (Real.log p / Real.log y) ≤
      (f c + ω) * ∑ p ∈ primesZU (y ^ c) (y ^ d), Palprimes.MT.gB 2 p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpp, hpd, hpc⟩ := (mem_PZ _ _ p).1 hp
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hlogp : Real.log (y ^ c) ≤ Real.log p := Real.log_le_log (by positivity) hpc
  have hlogp' : Real.log p < Real.log (y ^ d) := Real.log_lt_log hp0 hpd
  rw [Real.log_rpow hy0] at hlogp hlogp'
  have ht1 : c ≤ Real.log p / Real.log y := by
    rw [le_div_iff₀ hlog]
    linarith
  have ht2 : Real.log p / Real.log y < d := by
    rw [div_lt_iff₀ hlog]
    linarith
  have hmem : Real.log p / Real.log y ∈ Set.Icc a v := ⟨by linarith, by linarith⟩
  have hcmem : c ∈ Set.Icc a v := ⟨ha, by linarith⟩
  have hclose : |Real.log p / Real.log y - c| < δ := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h := hu _ hmem c hcmem hclose
  have hfl : f (Real.log p / Real.log y) ≤ f c + ω := by
    have := (abs_lt.1 h).2
    linarith
  have hgb := gB_nonneg' p
  linarith [mul_le_mul_of_nonneg_left hfl hgb, mul_comm (Palprimes.MT.gB 2 p) (f c + ω)]

lemma int_ok (f : ℝ → ℝ) (a v c d : ℝ) (hf : ContinuousOn f (Set.Icc a v)) (hc : 0 < c) (hcd : c ≤ d)
    (ha : a ≤ c) (hdv : d ≤ v) : IntervalIntegrable (fun t => f t / t) MeasureTheory.volume c d := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hcd]
  apply ContinuousOn.div (hf.mono (Set.Icc_subset_Icc ha hdv)) continuousOn_id
  intro t ht
  exact (lt_of_lt_of_le hc ht.1).ne'

/-- The integral over a cell is at least `(f c - ω)` times the logarithm of the ratio. -/
lemma cell_int (f : ℝ → ℝ) (a v ω c d : ℝ) (hf : ContinuousOn f (Set.Icc a v)) (hc : 0 < c) (hcd : c ≤ d)
    (ha : a ≤ c) (hdv : d ≤ v) (hlow : ∀ t ∈ Set.Icc c d, f c - ω ≤ f t) :
    (f c - ω) * Real.log (d / c) ≤ ∫ t in c..d, f t / t := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hint1 : IntervalIntegrable (fun t => (f c - ω) * t⁻¹) MeasureTheory.volume c d := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hcd]
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro t ht
    exact (lt_of_lt_of_le hc ht.1).ne'
  have hmono := intervalIntegral.integral_mono_on hcd hint1 (int_ok f a v c d hf hc hcd ha hdv)
    (fun t ht => by
      have h1 := hlow t ht
      have htpos : 0 < t := lt_of_lt_of_le hc ht.1
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 htpos.le))
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hc hd] at hmono
  exact hmono

lemma main04 (h7 : B2Cons.ItemW07) (a v ρ : ℝ) (f : ℝ → ℝ) (ha : 0 < a) (hav : a < v) (hv1 : v < 1)
    (hρ : 0 < ρ) (hf : ContinuousOn f (Set.Icc a v)) :
    ∃ y₀ : ℝ, ∀ y ≥ y₀, ∑ p ∈ primesZU (y ^ a) (y ^ v), Palprimes.MT.gB 2 p * f (Real.log p / Real.log y) ≤
      (∫ t in a..v, f t / t) + ρ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hB' : ∀ t ∈ Set.Icc a v, |f t| ≤ B := fun t ht => by simpa [Real.norm_eq_abs] using hB t ht
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB' a ⟨le_rfl, hav.le⟩)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (v / a) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact Real.log_nonneg ((one_le_div ha).2 hav.le)
  have hℓv : ℓ = Real.log v - Real.log a := by
    rw [hℓ]
    exact Real.log_div (ne_of_gt (lt_trans ha hav)) ha.ne'
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = ρ / (4 * (ℓ + 1)) := ⟨_, rfl⟩
  have hω0 : 0 < ω := by
    rw [hω]
    positivity
  have hωℓ : 2 * ω * ℓ ≤ ρ / 2 := by
    have e : ω * (ℓ + 1) = ρ / 4 := by
      rw [hω]
      field_simp
    nlinarith
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 hunif ω hω0
  have huni : ∀ s ∈ Set.Icc a v, ∀ t ∈ Set.Icc a v, |s - t| < δ → |f s - f t| < ω :=
    fun s hs t ht h => unif_close f a v ω δ hδ s t hs ht h
  -- the grid
  obtain ⟨N, hN⟩ := exists_nat_gt ((v - a) / δ)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = N + 1 := ⟨_, rfl⟩
  have hKpos : (0 : ℝ) < K := by
    rw [hK]
    positivity
  have hKδ : v - a < δ * K := by
    have h1 := (div_lt_iff₀ hδ0).1 hN
    rw [hK]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun j : ℕ => a + (v - a) * (j : ℝ) / K := ⟨_, rfl⟩
  have hc0 : c 0 = a := by
    rw [hc]
    simp
  have hcK : c K = v := by
    rw [hc]
    field_simp
    ring
  have hcmono : Monotone c := by
    intro i j hij
    rw [hc]
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h1 : (v - a) * i / K ≤ (v - a) * j / K :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hij' (by linarith)) hKpos.le
    simp only
    linarith
  have hc_pos : ∀ j, 0 < c j := by
    intro j
    rw [hc]
    have h1 : 0 ≤ (v - a) * j / K := by
      apply div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg j)) hKpos.le
    simp only
    linarith
  have hc_ge : ∀ j, a ≤ c j := by
    intro j
    rw [hc]
    have h1 : 0 ≤ (v - a) * j / K := by
      apply div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg j)) hKpos.le
    simp only
    linarith
  have hc_le : ∀ j ≤ K, c j ≤ v := by
    intro j hj
    rw [hc]
    have hj' : (j : ℝ) ≤ K := by exact_mod_cast hj
    have h1 : (v - a) * j / K ≤ (v - a) * K / K :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj' (by linarith)) hKpos.le
    have h2 : (v - a) * (K : ℝ) / K = v - a := by field_simp
    simp only
    linarith
  have hc_step : ∀ j, c (j + 1) - c j = (v - a) / K := by
    intro j
    rw [hc]
    simp only
    push_cast
    ring
  have hc_lt : ∀ j, c j < c (j + 1) := by
    intro j
    have : 0 < (v - a) / K := div_pos (by linarith) hKpos
    linarith [hc_step j]
  have hc_δ : ∀ j, c (j + 1) - c j < δ := by
    intro j
    rw [hc_step j, div_lt_iff₀ hKpos]
    linarith
  have hc_1 : ∀ j < K, c (j + 1) < 1 := by
    intro j hj
    have := hc_le (j + 1) (by omega)
    linarith
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : ℝ, ρ₁ = ρ / (4 * (K * (B + ω + 1))) := ⟨_, rfl⟩
  have hBω : 0 < B + ω + 1 := by linarith
  have hρ₁0 : 0 < ρ₁ := by
    rw [hρ₁]
    exact div_pos hρ (mul_pos (by norm_num) (mul_pos hKpos hBω))
  have hKρ : K * ((B + ω) * ρ₁) ≤ ρ / 4 := by
    have hq : (B + ω) / (B + ω + 1) ≤ 1 := by
      rw [div_le_one hBω]
      linarith
    calc (K : ℝ) * ((B + ω) * ρ₁) = ρ / 4 * ((B + ω) / (B + ω + 1)) := by
          rw [hρ₁]
          field_simp
      _ ≤ ρ / 4 * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ρ / 4 := mul_one _
  -- the W07 bound on every cell, for large y
  have hev : ∀ j ∈ Finset.range K, ∀ᶠ y in Filter.atTop,
      |∑ p ∈ primesZU (y ^ c j) (y ^ c (j + 1)), Palprimes.MT.gB 2 p - Real.log (c (j + 1) / c j)| ≤ ρ₁ := by
    intro j hj
    have hj' : j < K := Finset.mem_range.1 hj
    obtain ⟨y₀, hy₀⟩ := h7 (c j) (c (j + 1)) ρ₁ (hc_pos j) (hc_lt j) (hc_1 j hj') hρ₁0
    exact Filter.eventually_atTop.2 ⟨y₀, hy₀⟩
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1
    (((Filter.eventually_all_finset (Finset.range K)).2 hev).and (Filter.eventually_gt_atTop 1))
  refine ⟨Y, fun y hy => ?_⟩
  obtain ⟨hcells, hy1⟩ := hY y hy
  -- each cell
  have hcell : ∀ j ∈ Finset.range K,
      ∑ p ∈ primesZU (y ^ c j) (y ^ c (j + 1)), Palprimes.MT.gB 2 p * f (Real.log p / Real.log y) ≤
        (∫ t in c j..c (j + 1), f t / t) + 2 * ω * Real.log (c (j + 1) / c j) + (B + ω) * ρ₁ := by
    intro j hj
    have hj' : j < K := Finset.mem_range.1 hj
    have hle : c j ≤ c (j + 1) := (hc_lt j).le
    have hcu := cell_upper f a v ω δ y (c j) (c (j + 1)) hy1 (hc_ge j) (hc_lt j) (hc_le (j + 1) (by omega))
      (hc_δ j) huni
    have hm := hcells j hj
    have hfc : |f (c j) + ω| ≤ B + ω := by
      have h1 := hB' (c j) ⟨hc_ge j, hc_le j (by omega)⟩
      calc |f (c j) + ω| ≤ |f (c j)| + |ω| := abs_add_le _ _
        _ ≤ B + ω := by rw [abs_of_pos hω0]; linarith
    have hA : (f (c j) + ω) * (∑ p ∈ primesZU (y ^ c j) (y ^ c (j + 1)), Palprimes.MT.gB 2 p -
        Real.log (c (j + 1) / c j)) ≤ (B + ω) * ρ₁ := by
      calc (f (c j) + ω) * (∑ p ∈ primesZU (y ^ c j) (y ^ c (j + 1)), Palprimes.MT.gB 2 p -
            Real.log (c (j + 1) / c j))
          ≤ |(f (c j) + ω) * (∑ p ∈ primesZU (y ^ c j) (y ^ c (j + 1)), Palprimes.MT.gB 2 p -
            Real.log (c (j + 1) / c j))| := le_abs_self _
        _ = |f (c j) + ω| * |∑ p ∈ primesZU (y ^ c j) (y ^ c (j + 1)), Palprimes.MT.gB 2 p -
            Real.log (c (j + 1) / c j)| := abs_mul _ _
        _ ≤ (B + ω) * ρ₁ := mul_le_mul hfc hm (abs_nonneg _) (by linarith)
    have hlow : ∀ t ∈ Set.Icc (c j) (c (j + 1)), f (c j) - ω ≤ f t := by
      intro t ht
      have hta : t ∈ Set.Icc a v := ⟨by linarith [ht.1, hc_ge j], by linarith [ht.2, hc_le (j + 1) (by omega)]⟩
      have hcja : c j ∈ Set.Icc a v := ⟨hc_ge j, hc_le j (by omega)⟩
      have habs : |t - c j| < δ := by
        rw [abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2, hc_δ j]
      have := unif_close f a v ω δ hδ t (c j) hta hcja habs
      linarith [(abs_lt.1 this).1]
    have hint := cell_int f a v ω (c j) (c (j + 1)) hf (hc_pos j) hle (hc_ge j) (hc_le (j + 1) (by omega)) hlow
    nlinarith [hcu, hA, hint]
  -- telescoping of the cells, of the integrals and of the logarithms
  have htele := tele (fun p => Palprimes.MT.gB 2 p * f (Real.log p / Real.log y)) c y hy1.le hcmono K
  rw [hc0, hcK] at htele
  have hint_sum : ∑ j ∈ Finset.range K, (∫ t in c j..c (j + 1), f t / t) = ∫ t in a..v, f t / t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := c) (n := K)
      (f := fun t => f t / t) (fun k hk => int_ok f a v (c k) (c (k + 1)) hf (hc_pos k) (hc_lt k).le
        (hc_ge k) (hc_le (k + 1) (by omega)))
    rw [hc0, hcK] at this
    exact this
  have hlog_sum : ∑ j ∈ Finset.range K, Real.log (c (j + 1) / c j) = ℓ := by
    rw [hℓv, ← hc0, ← hcK]
    rw [← Finset.sum_range_sub (fun j => Real.log (c j)) K]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.log_div (ne_of_gt (hc_pos (j + 1))) (ne_of_gt (hc_pos j))]
  rw [← htele]
  calc ∑ j ∈ Finset.range K, ∑ p ∈ primesZU (y ^ c j) (y ^ c (j + 1)), Palprimes.MT.gB 2 p * f (Real.log p / Real.log y)
      ≤ ∑ j ∈ Finset.range K, ((∫ t in c j..c (j + 1), f t / t) + 2 * ω * Real.log (c (j + 1) / c j) + (B + ω) * ρ₁) :=
        Finset.sum_le_sum hcell
    _ = (∫ t in a..v, f t / t) + 2 * ω * ℓ + K * ((B + ω) * ρ₁) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hint_sum, hlog_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (∫ t in a..v, f t / t) + ρ := by linarith

end B2Cons.W04

theorem B2Cons.itemW04 : B2Cons.ItemW04 := by
  unfold B2Cons.ItemW04
  intro h7 a v ρ f ha hav hv1 hρ hf
  exact B2Cons.W04.main04 h7 a v ρ f ha hav hv1 hρ hf
