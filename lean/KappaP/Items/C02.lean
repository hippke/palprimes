import KappaP.Statements
import B3Level.Items.B01
import B3Level.Items.B02
import B3Level.Items.B03
import B3Level.Items.B08
import B3Level.Items.G02

set_option linter.style.longLine false

namespace KappaP.C02

open B3Level B3Block Finset

lemma digitF_nonneg' (θ : ℝ) : 0 ≤ digitF θ := by
  unfold digitF
  exact abs_nonneg _

/-- The palindrome form at `N = M K` is the carry form `W`. -/
lemma palW_eq_carryW (K M : ℕ) (u : Fin M → Fin K → ℤ) :
    KappaP.palW 3 u = carryW K (M * K) M u := by
  unfold KappaP.palW KappaP.uform carryW
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  simp [palCoeff]

/-- The sum defining `nuP` is the carry quantity at `N = M K`. -/
lemma nuP_eq_carryNu (K M : ℕ) (μ : (Fin K → ℤ) → ℝ) :
    KappaP.nuP 3 14 K μ M = carryNu 14 K μ (M * K) M := by
  unfold KappaP.nuP carryNu
  have hf : (KappaP.ubox 14 K M).filter (fun u => KappaP.palW 3 u = 0) =
      (Fintype.piFinset fun _ : Fin M => box 14 K).filter (fun u => carryW K (M * K) M u = 0) := by
    ext u
    simp only [Finset.mem_filter, KappaP.ubox, palW_eq_carryW]
  rw [hf]

lemma carryNu_nonneg (H K M N : ℕ) (μ : (Fin K → ℤ) → ℝ) (hμ : ∀ v, 0 ≤ μ v) :
    0 ≤ carryNu H K μ N M :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hμ _

/-- The flattened block majorises `∏ |G|^p`, as `BMajor`. -/
lemma bmajor_flat (K : ℕ) (μ : (Fin K → ℤ) → ℝ) (hμ : IsBlock digitF 14 K μ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    KappaP.BMajor 3 B3Level.g3 14 K p (B3Level.flat p μ) := by
  intro y
  have hG : ∀ t : ℝ, ‖KappaOmega2.Gg 3 B3Level.g3 t‖ = digitF (2 * Real.pi * t) :=
    fun t => B3Level.itemG02 t
  have h2 := (B3Level.itemB02 14 K μ p hμ hp0 hp1).2 (fun i => 2 * Real.pi * y i)
  have hc : ∀ v : Fin K → ℤ, ∑ j, (v j : ℝ) * (2 * Real.pi * y j) = 2 * Real.pi * ∑ j, (v j : ℝ) * y j := by
    intro v
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hc] at h2
  simp only [hG]
  rw [Real.finsetProd_rpow _ (fun i => digitF (2 * Real.pi * y i)) (fun i _ => digitF_nonneg' _)]
  exact h2

/-- The block of degree `14` and length `K ≥ 1` with carry rate `6801/10000`, flattened: a block of exponent
`p ∈ [999/1000, 1)` with rate `17/25`. Only `1 ≤ K` is used. -/
lemma flat_block (K : ℕ) (hK : 1 ≤ K) (μ : (Fin K → ℤ) → ℝ) (hμ : IsBlock digitF 14 K μ)
    (hcar : ∀ N M : ℕ, M * K ≤ N →
      carryNu 14 K μ N M ≤ (3 : ℝ) ^ (-(6801 / 10000 : ℝ) * ((K : ℝ) * (M : ℝ)))) :
    ∃ p : ℝ, 999 / 1000 ≤ p ∧ p < 1 ∧ KappaP.BlockP 3 B3Level.g3 14 K p (17 / 25) := by
  have hμ0 : 0 < μ 0 := B3Level.itemB01 14 K μ hμ
  obtain ⟨p₀, hp₀0, hp₀1, hp₀⟩ := B3Level.itemB08 (μ 0) (1 / 10000) hμ0 (by norm_num)
  have hp_ge : 999 / 1000 ≤ max p₀ (999 / 1000 : ℝ) := le_max_right _ _
  have hp1 : max p₀ (999 / 1000 : ℝ) < 1 := max_lt hp₀1 (by norm_num)
  have hp0 : 0 < max p₀ (999 / 1000 : ℝ) := lt_of_lt_of_le hp₀0 (le_max_left _ _)
  have hL : 1 + (1 - max p₀ (999 / 1000 : ℝ)) / μ 0 ≤ (3 : ℝ) ^ ((1 : ℝ) / 10000) := by
    refine le_trans ?_ hp₀
    have hdiv : (1 - max p₀ (999 / 1000 : ℝ)) / μ 0 ≤ (1 - p₀) / μ 0 :=
      div_le_div_of_nonneg_right (by linarith [le_max_left p₀ (999 / 1000 : ℝ)]) hμ0.le
    linarith
  refine ⟨max p₀ (999 / 1000 : ℝ), hp_ge, hp1, ?_⟩
  unfold KappaP.BlockP
  have hflat := B3Level.itemB02 14 K μ (max p₀ (999 / 1000 : ℝ)) hμ hp0 hp1.le
  refine ⟨B3Level.flat (max p₀ (999 / 1000 : ℝ)) μ, hflat.1,
    bmajor_flat K μ hμ _ hp0 hp1.le, fun M => ?_⟩
  rw [nuP_eq_carryNu]
  simp only [Nat.cast_ofNat]
  have hB03 := B3Level.itemB03 14 K μ (max p₀ (999 / 1000 : ℝ)) hμ.nonneg hμ0 hp0.le hp1.le (M * K) M
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hM : (0 : ℝ) ≤ M := by positivity
  have hA0 : 0 ≤ 1 + (1 - max p₀ (999 / 1000 : ℝ)) / μ 0 := by
    have : 0 ≤ (1 - max p₀ (999 / 1000 : ℝ)) / μ 0 := div_nonneg (by linarith) hμ0.le
    linarith
  have hpow : (1 + (1 - max p₀ (999 / 1000 : ℝ)) / μ 0) ^ M ≤ ((3 : ℝ) ^ ((1 : ℝ) / 10000)) ^ M :=
    pow_le_pow_left₀ hA0 hL M
  have hrw : ((3 : ℝ) ^ ((1 : ℝ) / 10000)) ^ M = (3 : ℝ) ^ ((1 : ℝ) / 10000 * (M : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hc := hcar (M * K) M le_rfl
  have hcn := carryNu_nonneg 14 K M (M * K) μ hμ.nonneg
  calc carryNu 14 K (B3Level.flat (max p₀ (999 / 1000 : ℝ)) μ) (M * K) M
      ≤ (1 + (1 - max p₀ (999 / 1000 : ℝ)) / μ 0) ^ M * carryNu 14 K μ (M * K) M := hB03
    _ ≤ ((3 : ℝ) ^ ((1 : ℝ) / 10000)) ^ M * (3 : ℝ) ^ (-(6801 / 10000 : ℝ) * ((K : ℝ) * (M : ℝ))) :=
        mul_le_mul hpow hc hcn (by positivity)
    _ = (3 : ℝ) ^ ((1 : ℝ) / 10000 * (M : ℝ) + -(6801 / 10000 : ℝ) * ((K : ℝ) * (M : ℝ))) := by
        rw [hrw, Real.rpow_add (by norm_num)]
    _ ≤ (3 : ℝ) ^ (-(17 / 25 : ℝ) * ((K : ℝ) * (M : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith [mul_nonneg (sub_nonneg.2 hK') hM]

end KappaP.C02

open KappaP KappaP.C02 Finset in
theorem KappaP.itemC02 : KappaP.ItemC02 := by
  intro h
  obtain ⟨μ, hμ, hcar⟩ := h (400 * 10 ^ 556) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by norm_num))
  have hK : 1 ≤ 400 * 10 ^ 556 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨p, hp1, hp2, hB⟩ := flat_block (400 * 10 ^ 556) hK μ hμ hcar
  exact ⟨400 * 10 ^ 556, p, hK, hp1, hp2, hB⟩
