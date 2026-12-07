import KappaP.Statements
import KappaOmega2.Items.LK10_Base

namespace KappaP.K10
open Finset

lemma gg_le_one (b : ℕ) (g : ℕ → ℝ) (hg : KappaOmega2.IsDigitWeight b g) (t : ℝ) :
    ‖KappaOmega2.Gg b g t‖ ≤ 1 :=
  KappaOmega2.LK10_Gg_norm_le b g hg t

lemma block_prod (f : ℕ → ℝ) (m d : ℕ) (h : d ≤ m) :
    ∏ k ∈ Ico (m - d) m, f k = ∏ j ∈ range d, f (m - d + j) := by
  rw [Finset.prod_Ico_eq_prod_range, show m - (m - d) = d by omega]

lemma prod_range_le_Ico (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1) (m d : ℕ)
    (h : d ≤ m) : ∏ k ∈ range m, f k ≤ ∏ k ∈ Ico (m - d) m, f k := by
  rw [← Finset.prod_range_mul_prod_Ico f (show m - d ≤ m by omega)]
  apply mul_le_of_le_one_left
  · exact Finset.prod_nonneg fun k _ => hf k
  · exact Finset.prod_le_one₀ (fun k _ => hf k) (fun k _ => hf1 k)

/-- The first `M K` factors of the product, to the power `p`, are at most the cosine sum of `M02`. -/
lemma pow_prod_le (b H K M N : ℕ) (g : ℕ → ℝ) (p : ℝ) (μ : (Fin K → ℤ) → ℝ) (α : ℝ)
    (hg : KappaOmega2.IsDigitWeight b g) (hp : 0 < p) (hμ : B3Level.IsLaw H K μ)
    (hBM : BMajor b g H K p μ) (hMK : M * K ≤ mK N) (hM02 : ItemM02) :
    (∏ k ∈ range (mK N), ‖KappaOmega2.Gg b g ((Palprimes.cK b N k : ℝ) * α)‖) ^ p ≤
      ∑ u ∈ ubox H K M, (∏ m, μ (u m)) *
        Real.cos (2 * Real.pi * (uform (fun j => Palprimes.cK b N (mK N - M * K + j)) u : ℝ) * α) := by
  have h1 : ∏ k ∈ range (mK N), ‖KappaOmega2.Gg b g ((Palprimes.cK b N k : ℝ) * α)‖ ≤
      ∏ k ∈ Ico (mK N - M * K) (mK N), ‖KappaOmega2.Gg b g ((Palprimes.cK b N k : ℝ) * α)‖ :=
    prod_range_le_Ico _ (fun k => norm_nonneg _) (fun k => gg_le_one b g hg _) _ _ hMK
  have h2 := Real.rpow_le_rpow (Finset.prod_nonneg fun k _ => norm_nonneg _) h1 hp.le
  have h3 : ∏ k ∈ Ico (mK N - M * K) (mK N), ‖KappaOmega2.Gg b g ((Palprimes.cK b N k : ℝ) * α)‖ =
      ∏ j ∈ range (M * K), ‖KappaOmega2.Gg b g ((Palprimes.cK b N (mK N - M * K + j) : ℝ) * α)‖ :=
    block_prod (fun k => ‖KappaOmega2.Gg b g ((Palprimes.cK b N k : ℝ) * α)‖) _ _ hMK
  rw [h3] at h2
  exact h2.trans (hM02 b H K M g p μ (fun j => Palprimes.cK b N (mK N - M * K + j)) α hp hμ hBM)

lemma prod_ubox_one (H K M : ℕ) (μ : (Fin K → ℤ) → ℝ) (hμ : B3Level.IsLaw H K μ) :
    ∑ u ∈ ubox H K M, ∏ m, μ (u m) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin M => B3Block.box H K) (fun _ v => μ v)
  simp only [hμ.mass, Finset.prod_const_one] at h
  unfold ubox
  exact h.symm

/-- Symmetric sum over `sint S`: the centre term plus the paired terms `u` and `-u`. -/
lemma sint_sum (S : ℕ) (g : ℤ → ℝ) :
    ∑ s ∈ sint S, g s = g 0 + ∑ u ∈ Icc 1 S, (g (u : ℤ) + g (-(u : ℤ))) := by
  induction S with
  | zero =>
    have h0 : sint 0 = {0} := by
      ext u; simp only [sint, Finset.mem_Icc, Finset.mem_singleton]; push_cast; omega
    rw [h0, Finset.sum_singleton]
    simp
  | succ S ih =>
    have e : sint (S + 1) = insert ((S + 1 : ℕ) : ℤ) (insert (-((S + 1 : ℕ) : ℤ)) (sint S)) := by
      ext u; simp only [sint, Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have h1 : -((S + 1 : ℕ) : ℤ) ∉ sint S := by
      simp only [sint, Finset.mem_Icc]; push_cast; omega
    have h2 : ((S + 1 : ℕ) : ℤ) ∉ insert (-((S + 1 : ℕ) : ℤ)) (sint S) := by
      simp only [sint, Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert h2, Finset.sum_insert h1, ih,
      Finset.sum_Icc_succ_top (show 1 ≤ S + 1 by omega)]
    ring

lemma sint_natAbs_sum (S : ℕ) (κ : ℕ → ℝ) (hκ : ∀ s, 0 ≤ κ s) :
    ∑ s ∈ sint S, κ s.natAbs = KappaOmega2.trigMass S κ := by
  rw [sint_sum]
  unfold KappaOmega2.trigMass
  simp [abs_of_nonneg (hκ 0), abs_of_nonneg (hκ _), Finset.sum_add_distrib, two_mul]

/-- The zero-frequency part of the majorant is at most `κ₀` times `ν(M)`. -/
lemma zero_mass (b H K M N S : ℕ) (κ : ℕ → ℝ) (μ : (Fin K → ℤ) → ℝ) (p : ℝ)
    (hμ : B3Level.IsLaw H K μ) (hκ00 : ∀ s, 0 ≤ κ s) (hR : RelK) (hb : 3 ≤ b)
    (hH : H ≤ (b - 1) ^ 2 * (b + 1)) (hMK : M * K ≤ mK N) (hW : 2 * b ^ 2 ≤ WK b N)
    (hS : 2 * S < WK b N)
    (hκ0 : κ 0 ≤ 100 * (1 + Real.log (WK b N)) * (WK b N : ℝ) ^ (-p)) :
    ∑ q ∈ (ubox H K M ×ˢ sint S).filter (fun q => freqK b N K M q = 0),
        (∏ m, μ (q.1 m)) * κ q.2.natAbs ≤
      100 * (1 + Real.log (WK b N)) * (WK b N : ℝ) ^ (-p) * nuP b H K μ M := by
  have hnu0 : 0 ≤ nuP b H K μ M := by
    unfold nuP
    exact Finset.sum_nonneg fun u _ => Finset.prod_nonneg fun m _ => hμ.nonneg _
  have hsub : (ubox H K M ×ˢ sint S).filter (fun q => freqK b N K M q = 0) ⊆
      ((ubox H K M).filter (fun u => palW b u = 0)) ×ˢ ({0} : Finset ℤ) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hqu, hqs⟩, hf⟩ := hq
    have hs : |q.2| ≤ (S : ℤ) := by
      simp only [sint, Finset.mem_Icc] at hqs
      exact abs_le.2 hqs
    have hS' : 2 * (S : ℤ) < (WK b N : ℤ) := by exact_mod_cast hS
    have h2 : 2 * |q.2| ≤ (WK b N : ℤ) := by linarith
    obtain ⟨hs0, hp0⟩ := hR b H K M N q.1 q.2 hb hH hMK hW hqu h2 hf
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨⟨hqu, hp0⟩, hs0⟩
  have heq : ∑ q ∈ ((ubox H K M).filter (fun u => palW b u = 0)) ×ˢ ({0} : Finset ℤ),
      (∏ m, μ (q.1 m)) * κ q.2.natAbs = κ 0 * nuP b H K μ M := by
    rw [Finset.sum_product]
    simp only [Finset.sum_singleton, Int.natAbs_zero]
    unfold nuP
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hle : ∑ q ∈ (ubox H K M ×ˢ sint S).filter (fun q => freqK b N K M q = 0),
      (∏ m, μ (q.1 m)) * κ q.2.natAbs ≤ κ 0 * nuP b H K μ M :=
    heq ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => mul_nonneg (Finset.prod_nonneg fun m _ => hμ.nonneg _) (hκ00 _))
  exact hle.trans (mul_le_mul_of_nonneg_right hκ0 hnu0)

/-- The total mass of the coefficients is at most `100`. -/
lemma total_mass (H K M S : ℕ) (κ : ℕ → ℝ) (μ : (Fin K → ℤ) → ℝ) (hμ : B3Level.IsLaw H K μ)
    (hκ00 : ∀ s, 0 ≤ κ s) (hm : KappaOmega2.trigMass S κ ≤ 100) :
    ∑ q ∈ ubox H K M ×ˢ sint S, (∏ m, μ (q.1 m)) * κ q.2.natAbs ≤ 100 := by
  have e : ∑ u ∈ ubox H K M, ∑ s ∈ sint S, (∏ m, μ (u m)) * κ s.natAbs =
      (∑ u ∈ ubox H K M, ∏ m, μ (u m)) * ∑ s ∈ sint S, κ s.natAbs := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  rw [Finset.sum_product]
  show ∑ u ∈ ubox H K M, ∑ s ∈ sint S, (∏ m, μ (u m)) * κ s.natAbs ≤ 100
  rw [e, prod_ubox_one H K M μ hμ, sint_natAbs_sum S κ hκ00, one_mul]
  exact hm

end KappaP.K10

open KappaP KappaP.K10 Finset in
open KappaOmega2 (xx Gg IsDigitWeight Mmid trigEval trigMass KmidStmt) in
open B3Level (IsLaw) in
/-- K10. The majorant at length `N`. -/
theorem KappaP.itemK10 : KappaP.ItemK10 := by
  unfold KappaP.ItemK10
  intro hT hR hK09 hM01 hM02 hKm b H K M N g p μ hb hg hH hp1 hp2 hμ hBM hMK hW
  have hW16 : 16 ≤ WK b N := by
    have h9 : 3 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
    have h18 : 2 * 3 ^ 2 ≤ 2 * b ^ 2 := by omega
    omega
  obtain ⟨S, κ, hS, hκ00, hKm', hκ0, hmass⟩ := hKm (WK b N) p hW16 hp1 hp2
  have hp0 : (0 : ℝ) < p := by linarith
  unfold CosMaj
  refine ⟨(Fin M → Fin K → ℤ) × ℤ, ubox H K M ×ˢ sint S,
    fun q => (∏ m, μ (q.1 m)) * κ q.2.natAbs, freqK b N K M, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun q _ => mul_nonneg (Finset.prod_nonneg fun m _ => hμ.nonneg _) (hκ00 _)
  · intro α
    rw [hT b N g α hb]
    have hY := pow_prod_le b H K M N g p μ α hg hp0 hμ hBM hMK hM02
    have hPm0 : 0 ≤ ∏ k ∈ range (mK N), ‖Gg b g ((Palprimes.cK b N k : ℝ) * α)‖ :=
      Finset.prod_nonneg fun k _ => norm_nonneg _
    have hMn0 : 0 ≤ ‖Mmid (WK b N) ((b : ℝ) ^ mK N * α)‖ := norm_nonneg _
    have hYnn : 0 ≤ ∑ u ∈ ubox H K M, (∏ m, μ (u m)) *
        Real.cos (2 * Real.pi * (uform (fun j => Palprimes.cK b N (mK N - M * K + j)) u : ℝ) * α) :=
      le_trans (Real.rpow_nonneg hPm0 _) hY
    have hM01' := hM01 (Fin M → Fin K → ℤ) (ubox H K M) (fun u => ∏ m, μ (u m))
      (fun u => uform (fun j => Palprimes.cK b N (mK N - M * K + j)) u) S κ
      ((b ^ mK N : ℕ) : ℤ) α
    have hEc : (((b ^ mK N : ℕ) : ℤ) : ℝ) = (b : ℝ) ^ mK N := by simp
    rw [hEc] at hM01'
    calc _ = (∏ k ∈ range (mK N), ‖Gg b g ((Palprimes.cK b N k : ℝ) * α)‖) ^ p *
          ‖Mmid (WK b N) ((b : ℝ) ^ mK N * α)‖ ^ p := Real.mul_rpow hPm0 hMn0
      _ ≤ (∑ u ∈ ubox H K M, (∏ m, μ (u m)) *
            Real.cos (2 * Real.pi * (uform (fun j => Palprimes.cK b N (mK N - M * K + j)) u : ℝ) * α)) *
          ‖Mmid (WK b N) ((b : ℝ) ^ mK N * α)‖ ^ p :=
        mul_le_mul_of_nonneg_right hY (Real.rpow_nonneg hMn0 _)
      _ ≤ (∑ u ∈ ubox H K M, (∏ m, μ (u m)) *
            Real.cos (2 * Real.pi * (uform (fun j => Palprimes.cK b N (mK N - M * K + j)) u : ℝ) * α)) *
          trigEval S κ ((b : ℝ) ^ mK N * α) :=
        mul_le_mul_of_nonneg_left (hKm' _) hYnn
      _ = ∑ q ∈ ubox H K M ×ˢ sint S, ((∏ m, μ (q.1 m)) * κ q.2.natAbs) *
            Real.cos (2 * Real.pi * (freqK b N K M q : ℝ) * α) := hM01'
  · exact zero_mass b H K M N S κ μ p hμ hκ00 hR hb hH hMK hW hS hκ0
  · exact (total_mass H K M S κ μ hμ hκ00 hmass).trans (by
      have : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      linarith)
  · exact hK09 b H K M N S hb hMK hS
