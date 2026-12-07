import KappaP.Statements
import KappaOmega2.Items.LK10_Base

namespace KappaP.K04
open Finset
open Palprimes (bigB)
open KappaOmega2 (xx Gg IsDigitWeight Mmid)

/-- `x^(1/10) ≤ W` for `x = b^(2N+1)`, `W = b^ℓ`, since `10 ℓ ≥ 2N+1`. -/
lemma K04_W_ge (b N : ℕ) (hb : 1 ≤ b) :
    xx b N ^ ((1 : ℝ) / 10) ≤ (WK b N : ℝ) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : xx b N ^ ((1 : ℝ) / 10) = (b : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * (1 / 10)) := by
    unfold xx
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
  have hexp : ((2 * N + 1 : ℕ) : ℝ) * (1 / 10) ≤ (ellK N : ℝ) := by
    have h : 2 * N + 1 ≤ 10 * ellK N := by unfold ellK mK; omega
    have h' : ((2 * N + 1 : ℕ) : ℝ) ≤ 10 * (ellK N : ℝ) := by exact_mod_cast h
    linarith
  calc xx b N ^ ((1 : ℝ) / 10) = (b : ℝ) ^ (((2 * N + 1 : ℕ) : ℝ) * (1 / 10)) := h1
    _ ≤ (b : ℝ) ^ ((ellK N : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hexp
    _ = (WK b N : ℝ) := by unfold WK; rw [Real.rpow_natCast, Nat.cast_pow]

end KappaP.K04

open Finset in
open Palprimes (bigB) in
open KappaOmega2 (xx Gg) in
theorem KappaP.itemK04 : KappaP.ItemK04 := by
  intro hT hD b g hb hg
  unfold FamSmall
  refine ⟨(bigB b : ℝ), 0, fun N _ q h k hq hqB hhq => ?_⟩
  have hb2 : 2 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hxpos : 0 < xx b N := by unfold xx; exact pow_pos hb0 _
  have hWpos : 1 ≤ WK b N := by unfold WK; exact Nat.one_le_pow _ _ (by omega)
  have hF := hT b N g ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ)) hb
  rw [hF]
  have hprod : (∏ j ∈ range (mK N),
      ‖Gg b g ((Palprimes.cK b N j : ℝ) * ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ)))‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => KappaOmega2.LK10_Gg_norm_le b g hg _)
  have hM := hD b (WK b N) (mK N) q h k hb2 hWpos hq hqB hhq
  refine le_trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)) ?_
  rw [one_mul]
  refine le_trans hM ?_
  rw [Real.rpow_neg hxpos.le]
  have hs0 : 0 < xx b N ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hxpos _
  have hsW := KappaP.K04.K04_W_ge b N (by omega)
  rw [show (bigB b : ℝ) * (q : ℝ) * (xx b N ^ ((1 : ℝ) / 10))⁻¹
      = ((q : ℝ) * (bigB b : ℝ)) / xx b N ^ ((1 : ℝ) / 10) by ring]
  exact div_le_div_of_nonneg_left (by positivity) hs0 hsW
