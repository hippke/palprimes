import KappaP.Statements
import KappaOmega2.Items.LK10_Base

namespace KappaP.N05
open Finset
open Palprimes (bigB)
open KappaOmega2 (xx Gg IsDigitWeight Mmid)

/-- Pure real arithmetic: a product of two factors `≤ 1` is at most `R` if one factor is `≤ R`. -/
lemma N05_arith (P M Q R : ℝ) (hP0 : 0 ≤ P) (hP : P ≤ 1) (hM : 0 ≤ M) (hQ : Q ≤ 1)
    (hMR : M ≤ R) : P * M * Q ≤ R := by
  have h1 : P * M ≤ M := mul_le_of_le_one_left hM hP
  have h2 : P * M * Q ≤ P * M := mul_le_of_le_one_right (mul_nonneg hP0 hM) hQ
  linarith

/-- `x^(1/10) ≤ b^3 V` for `x = b^(2N+1)`, `V = b^(f-1)`, since `10 (f - 1 + 3) ≥ 2N + 1`. -/
lemma N05_V_bound (b N : ℕ) (hb : 3 ≤ b) :
    xx b N ^ ((1 : ℝ) / 10) ≤ (b : ℝ) ^ 3 * (VN b N : ℝ) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have h1 : xx b N ^ ((1 : ℝ) / 10) = (b : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * (1 / 10)) := by
    unfold xx
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
  have hexp : ((2 * N + 1 : ℕ) : ℝ) * (1 / 10) ≤ ((3 + (fN N - 1) : ℕ) : ℝ) := by
    have h : 2 * N + 1 ≤ 10 * (3 + (fN N - 1)) := by unfold fN; omega
    have h' : ((2 * N + 1 : ℕ) : ℝ) ≤ 10 * ((3 + (fN N - 1) : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have h2 : (b : ℝ) ^ ((3 + (fN N - 1) : ℕ) : ℝ) = (b : ℝ) ^ 3 * (VN b N : ℝ) := by
    rw [Real.rpow_natCast, pow_add, VN, Nat.cast_pow]
  calc xx b N ^ ((1 : ℝ) / 10) = (b : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * (1 / 10)) := h1
    _ ≤ (b : ℝ) ^ ((3 + (fN N - 1) : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hexp
    _ = (b : ℝ) ^ 3 * (VN b N : ℝ) := h2

end KappaP.N05

open Finset in
open Palprimes (bigB) in
open KappaOmega2 (xx Gg IsDigitWeight Mmid) in
theorem KappaP.itemN05 : KappaP.ItemN05 := by
  intro hT hD b g hb hg
  unfold FamSmall
  refine ⟨(bigB b : ℝ) * (b : ℝ) ^ 3, 4, fun N hN q h k hq hqB hhq => ?_⟩
  have hb2 : 2 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hxpos : 0 < xx b N := by unfold xx; exact pow_pos hb0 _
  have hVpos : 1 ≤ VN b N := by unfold VN; exact Nat.one_le_pow _ _ (by omega)
  have hV0 : (0 : ℝ) < (VN b N : ℝ) := by exact_mod_cast (by omega : 0 < VN b N)
  have hF := hT b N g ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ)) hb hN
  rw [hF]
  refine KappaP.N05.N05_arith _ _ _ _ ?_ ?_ (norm_nonneg _) ?_ ?_
  · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  · exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => KappaOmega2.LK10_Gg_norm_le b g hg _)
  · exact KappaOmega2.LK10_Mmid_le_one (VN b N) hVpos _
  · have hM := hD b (VN b N) 0 q h k hb2 hVpos hq hqB hhq
    rw [pow_zero, one_mul] at hM
    have hs0 : 0 < xx b N ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hxpos _
    have hsV := KappaP.N05.N05_V_bound b N (by omega)
    rw [Real.rpow_neg hxpos.le]
    have hinv : 1 / (VN b N : ℝ) ≤ (b : ℝ) ^ 3 * (xx b N ^ ((1 : ℝ) / 10))⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hV0 hs0]
      linarith
    calc ‖Mmid (VN b N) ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖ ≤ (q : ℝ) * (bigB b : ℝ) / (VN b N : ℝ) := hM
      _ = ((q : ℝ) * (bigB b : ℝ)) * (1 / (VN b N : ℝ)) := by ring
      _ ≤ ((q : ℝ) * (bigB b : ℝ)) * ((b : ℝ) ^ 3 * (xx b N ^ ((1 : ℝ) / 10))⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (bigB b : ℝ) * (b : ℝ) ^ 3 * (q : ℝ) * (xx b N ^ ((1 : ℝ) / 10))⁻¹ := by ring
