import KappaP.Statements
import KappaOmega2.Items.LK09_Core
import Palprimes.ExpSum.Collision

namespace KappaP.D04
open Finset

/-- An energy bound: a law bounded by `M` with total mass one has `m_w(4) ≤ M`. -/
lemma mw4_le_of_bound (X : ℕ) (a : ℕ → ℝ) (M : ℝ) (ha0 : ∀ n, 0 ≤ a n) (haM : ∀ n, a n ≤ M)
    (hsum : ∑ n ∈ range X, a n = 1) : KappaOmega2.mw4 X a ≤ M := by
  have hM : 0 ≤ M := le_trans (ha0 0) (haM 0)
  rw [KappaOmega2.LK09.mw4_eq]
  have hc0 : ∀ s, 0 ≤ KappaOmega2.LK09.cc X a s := by
    intro s
    unfold KappaOmega2.LK09.cc
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact mul_nonneg (ha0 _) (ha0 _)
    · exact le_rfl
  have hcM : ∀ s, KappaOmega2.LK09.cc X a s ≤ M := by
    intro s
    unfold KappaOmega2.LK09.cc
    calc ∑ i ∈ range (s + 1), (if i < X ∧ s - i < X then a i * a (s - i) else 0)
        ≤ ∑ i ∈ range (s + 1), (if i < X ∧ s - i < X then M * a (s - i) else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_right (haM i) (ha0 _)
          · exact le_rfl
      _ = M * ∑ i ∈ (range (s + 1)).filter (fun i => i < X ∧ s - i < X), a (s - i) := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
      _ ≤ M * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          have hinj : Set.InjOn (fun i => s - i)
              (((range (s + 1)).filter (fun i => i < X ∧ s - i < X) : Finset ℕ) : Set ℕ) := by
            intro i hi j hj hij
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
            have hij' : s - i = s - j := hij
            omega
          calc ∑ i ∈ (range (s + 1)).filter (fun i => i < X ∧ s - i < X), a (s - i)
              = ∑ j ∈ ((range (s + 1)).filter (fun i => i < X ∧ s - i < X)).image (fun i => s - i),
                  a j := (Finset.sum_image hinj).symm
            _ ≤ ∑ j ∈ range X, a j := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => ha0 j
                intro j hj
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
                exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2.2
            _ = 1 := hsum
      _ = M := mul_one M
  have htot : ∑ s ∈ range (2 * X - 1), KappaOmega2.LK09.cc X a s = 1 := by
    have hprod : ∑ x ∈ range X, ∑ y ∈ range X, a x * a y = 1 := by
      calc ∑ x ∈ range X, ∑ y ∈ range X, a x * a y
          = (∑ x ∈ range X, a x) * (∑ y ∈ range X, a y) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = 1 := by rw [hsum, one_mul]
    calc ∑ s ∈ range (2 * X - 1), KappaOmega2.LK09.cc X a s
        = ∑ s ∈ range (2 * X - 1),
            ∑ p ∈ (range X ×ˢ range X).filter (fun p : ℕ × ℕ => p.1 + p.2 = s), a p.1 * a p.2 :=
          Finset.sum_congr rfl fun s _ => (KappaOmega2.LK09.conv_fiber X a s).symm
      _ = ∑ p ∈ range X ×ˢ range X, a p.1 * a p.2 := by
          refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
      _ = 1 := by
          rw [Finset.sum_product]
          exact hprod
  calc ∑ s ∈ range (2 * X - 1), KappaOmega2.LK09.cc X a s ^ 2
      ≤ ∑ s ∈ range (2 * X - 1), M * KappaOmega2.LK09.cc X a s := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hcM s) (hc0 s)
    _ = M * ∑ s ∈ range (2 * X - 1), KappaOmega2.LK09.cc X a s := by rw [Finset.mul_sum]
    _ = M := by rw [htot, mul_one]

lemma unif_sum (W : ℕ) (hW : 1 ≤ W) : ∑ a ∈ range W, KappaP.unifW W a = 1 := by
  have h : ∀ a ∈ range W, KappaP.unifW W a = 1 / (W : ℝ) := by
    intro a ha
    rw [Finset.mem_range] at ha
    unfold KappaP.unifW
    rw [if_pos ha]
  have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one_div_cancel hW0]

lemma hi_sum (W : ℕ) (hW : 1 ≤ W) : ∑ a ∈ range (2 * W), KappaP.hiW W a = 1 := by
  rw [two_mul, Finset.sum_range_add]
  have h1 : ∑ x ∈ range W, KappaP.hiW W x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_range] at hx
    unfold KappaP.hiW
    rw [if_neg (show ¬ (W ≤ x ∧ x < 2 * W) by omega)]
  have h2 : ∀ x ∈ range W, KappaP.hiW W (W + x) = 1 / (W : ℝ) := by
    intro x hx
    rw [Finset.mem_range] at hx
    unfold KappaP.hiW
    rw [if_pos (show W ≤ W + x ∧ W + x < 2 * W by omega)]
  have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [h1, zero_add, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one_div_cancel hW0]

lemma gg_unif (W : ℕ) (t : ℝ) :
    KappaOmega2.Gg W (KappaP.unifW W) t = KappaOmega2.Mmid W t := by
  rw [KappaOmega2.LK09.Mmid_eq]
  unfold KappaOmega2.Gg
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  simp only [KappaP.unifW, if_pos ha]

lemma gg_hi (W : ℕ) (t : ℝ) :
    KappaOmega2.Gg (2 * W) (KappaP.hiW W) t = Palprimes.ee ((W : ℝ) * t) * KappaOmega2.Mmid W t := by
  have hA : ∑ x ∈ range W, ((KappaP.hiW W x : ℝ) : ℂ) * Palprimes.ee ((x : ℝ) * t) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_range] at hx
    unfold KappaP.hiW
    rw [if_neg (show ¬ (W ≤ x ∧ x < 2 * W) by omega)]
    simp
  have hB : ∀ x ∈ range W,
      ((KappaP.hiW W (W + x) : ℝ) : ℂ) * Palprimes.ee (((W + x : ℕ) : ℝ) * t) =
        Palprimes.ee ((W : ℝ) * t) * ((1 / (W : ℂ)) * Palprimes.ee ((x : ℝ) * t)) := by
    intro x hx
    rw [Finset.mem_range] at hx
    unfold KappaP.hiW
    rw [if_pos (show W ≤ W + x ∧ W + x < 2 * W by omega)]
    rw [show ((W + x : ℕ) : ℝ) * t = (W : ℝ) * t + (x : ℝ) * t by push_cast; ring,
      Palprimes.ee_add]
    push_cast
    ring
  unfold KappaOmega2.Gg KappaOmega2.Mmid
  rw [two_mul, Finset.sum_range_add, hA, zero_add, Finset.sum_congr rfl hB, ← Finset.mul_sum,
    ← Finset.mul_sum]

end KappaP.D04

open Finset in
open KappaP.D04 in
theorem KappaP.itemD04 : KappaP.ItemD04 := by
  unfold KappaP.ItemD04 KappaOmega2.IsDigitWeight
  intro W hW
  have hun_nn : ∀ a, 0 ≤ KappaP.unifW W a := fun a => by
    unfold KappaP.unifW
    split_ifs
    · positivity
    · exact le_rfl
  have hun_le : ∀ a, KappaP.unifW W a ≤ 1 / (W : ℝ) := fun a => by
    unfold KappaP.unifW
    split_ifs
    · exact le_rfl
    · positivity
  have hhi_nn : ∀ a, 0 ≤ KappaP.hiW W a := fun a => by
    unfold KappaP.hiW
    split_ifs
    · positivity
    · exact le_rfl
  have hhi_le : ∀ a, KappaP.hiW W a ≤ 1 / (W : ℝ) := fun a => by
    unfold KappaP.hiW
    split_ifs
    · exact le_rfl
    · positivity
  refine ⟨fun t => ?_, fun t => ?_, ⟨hun_nn, unif_sum W hW⟩, ⟨hhi_nn, hi_sum W hW⟩,
    mw4_le_of_bound W (KappaP.unifW W) (1 / (W : ℝ)) hun_nn hun_le (unif_sum W hW),
    mw4_le_of_bound (2 * W) (KappaP.hiW W) (1 / (W : ℝ)) hhi_nn hhi_le (hi_sum W hW)⟩
  · rw [gg_unif]
  · rw [gg_hi, norm_mul, Palprimes.norm_ee, one_mul]
