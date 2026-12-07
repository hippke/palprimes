import KappaP.Statements
import KappaOmega2.SkelLevelK

namespace KappaP.A08

end KappaP.A08

open Finset in
open Palprimes (bigB redRes three_pow_omega_le_rpow) in
open KappaOmega2 (Gg xx) in
open KappaP in
theorem KappaP.itemA08 : KappaP.ItemA08 := by
  intro b a hb hS
  obtain ⟨A, N₀, hA⟩ := hS
  obtain ⟨C, hC⟩ := three_pow_omega_le_rpow 1 one_pos
  obtain ⟨A', hA'0, hAA'⟩ : ∃ A' : ℝ, 0 ≤ A' ∧ A ≤ A' := ⟨max A 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C', hC'0, hCC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ C ≤ C' := ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  have h8 : 0 ≤ 8 * C' * A' := mul_nonneg (mul_nonneg (by norm_num) hC'0) hA'0
  set K : ℝ := 8 * C' * A' + 1 with hK
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨N₁, hN₁⟩ := KappaOmega2.xx_large b hb (K ^ ((200 : ℝ) / 7))
  refine ⟨1 / 20, by norm_num, max N₀ N₁, ?_⟩
  intro N hN k
  have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN₁' : K ^ ((200 : ℝ) / 7) ≤ xx b N := hN₁ N (le_trans (le_max_right _ _) hN)
  have hx1 : 1 ≤ xx b N := le_trans (Real.one_le_rpow hK1 (by norm_num)) hN₁'
  set x : ℝ := xx b N with hx
  have hxpos : 0 < x := by linarith
  set u : ℝ := x ^ (1 / 200 : ℝ) with hu
  set T : ℝ := x ^ (-(1 / 10) : ℝ) with hT
  have hu0 : 0 ≤ u := Real.rpow_nonneg hxpos.le _
  have hT0 : 0 ≤ T := Real.rpow_nonneg hxpos.le _
  have hid : u * u * u * T = x ^ (-(17 / 200) : ℝ) := by
    rw [hu, hT, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    congr 1
    norm_num
  have hxK : K ≤ x ^ ((7 : ℝ) / 200) := by
    have h1 : (K ^ ((200 : ℝ) / 7)) ^ ((7 : ℝ) / 200) ≤ x ^ ((7 : ℝ) / 200) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hN₁' (by norm_num)
    rwa [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ K),
      show (200 : ℝ) / 7 * ((7 : ℝ) / 200) = 1 by norm_num, Real.rpow_one] at h1
  have hK8 : 8 * C' * A' ≤ x ^ ((7 : ℝ) / 200) := by linarith
  set S := (Icc 2 ⌊2 * u⌋₊).filter fun q => Nat.Coprime q (bigB b) with hS
  have hterm : ∀ q ∈ S, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
      ∑ h ∈ redRes q, ‖Gg (b ^ (2 * N + 1)) (a N) ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖
        ≤ C' * A' * (2 * u) ^ 2 * T := by
    intro q hq
    rw [hS, mem_filter, mem_Icc] at hq
    obtain ⟨⟨hq2, hqM⟩, hqc⟩ := hq
    have hq2R : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hq0pos : (0 : ℝ) < q := by linarith
    have hqR : (q : ℝ) ≤ 2 * u := by
      have h1 : (q : ℝ) ≤ (⌊2 * u⌋₊ : ℝ) := by exact_mod_cast hqM
      exact h1.trans (Nat.floor_le (by linarith))
    have hcard : #(redRes q) ≤ q := by
      unfold redRes
      exact (Finset.card_filter_le _ _).trans (card_range q).le
    have hcardR : (#(redRes q) : ℝ) ≤ q := by exact_mod_cast hcard
    have hY : ∑ h ∈ redRes q, ‖Gg (b ^ (2 * N + 1)) (a N) ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖
        ≤ A' * (q : ℝ) ^ 2 * T := by
      calc ∑ h ∈ redRes q, ‖Gg (b ^ (2 * N + 1)) (a N) ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖
          ≤ ∑ h ∈ redRes q, (A' * (q : ℝ) * T) := by
            apply Finset.sum_le_sum
            intro h hh
            unfold redRes at hh
            rw [mem_filter, mem_range] at hh
            have h1 := hA N hN₀ q h k hq2 hqc hh.2
            exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAA' hq0) hT0)
        _ = (#(redRes q) : ℝ) * (A' * (q : ℝ) * T) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (A' * (q : ℝ) * T) :=
            mul_le_mul_of_nonneg_right hcardR (mul_nonneg (mul_nonneg hA'0 hq0) hT0)
        _ = A' * (q : ℝ) ^ 2 * T := by ring
    have hw : (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q ≤ C' * q := by
      have h := hC q (by omega)
      rw [Real.rpow_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right hCC' hq0)
    have hdiv : (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q ≤ C' :=
      (div_le_iff₀ hq0pos).mpr hw
    have hY0 : 0 ≤ ∑ h ∈ redRes q, ‖Gg (b ^ (2 * N + 1)) (a N) ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h ∈ redRes q, ‖Gg (b ^ (2 * N + 1)) (a N) ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖
        ≤ C' * ∑ h ∈ redRes q, ‖Gg (b ^ (2 * N + 1)) (a N) ((h : ℝ) / q + (k : ℝ) / (bigB b : ℝ))‖ :=
          mul_le_mul_of_nonneg_right hdiv hY0
      _ ≤ C' * (A' * (q : ℝ) ^ 2 * T) := mul_le_mul_of_nonneg_left hY hC'0
      _ ≤ C' * (A' * (2 * u) ^ 2 * T) := by
          apply mul_le_mul_of_nonneg_left _ hC'0
          apply mul_le_mul_of_nonneg_right _ hT0
          apply mul_le_mul_of_nonneg_left _ hA'0
          exact pow_le_pow_left₀ hq0 hqR 2
      _ = C' * A' * (2 * u) ^ 2 * T := by ring
  have hScard : (#S : ℝ) ≤ 2 * u := by
    have h1 : #S ≤ ⌊2 * u⌋₊ := by
      rw [hS]
      have := Finset.card_filter_le (Icc 2 ⌊2 * u⌋₊) (fun q => Nat.Coprime q (bigB b))
      rw [Nat.card_Icc] at this
      omega
    have h2 : (⌊2 * u⌋₊ : ℝ) ≤ 2 * u := Nat.floor_le (by linarith)
    have h3 : (#S : ℝ) ≤ ⌊2 * u⌋₊ := by exact_mod_cast h1
    linarith
  have hc0 : 0 ≤ C' * A' * (2 * u) ^ 2 * T :=
    mul_nonneg (mul_nonneg (mul_nonneg hC'0 hA'0) (sq_nonneg _)) hT0
  unfold fareyS
  calc _ ≤ ∑ q ∈ S, C' * A' * (2 * u) ^ 2 * T := Finset.sum_le_sum hterm
    _ = (#S : ℝ) * (C' * A' * (2 * u) ^ 2 * T) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * u) * (C' * A' * (2 * u) ^ 2 * T) := mul_le_mul_of_nonneg_right hScard hc0
    _ = 8 * C' * A' * (u * u * u * T) := by ring
    _ = 8 * C' * A' * x ^ (-(17 / 200) : ℝ) := by rw [hid]
    _ ≤ x ^ ((7 : ℝ) / 200) * x ^ (-(17 / 200) : ℝ) :=
        mul_le_mul_of_nonneg_right hK8 (Real.rpow_nonneg hxpos.le _)
    _ = x ^ (-(1 / 20) : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
