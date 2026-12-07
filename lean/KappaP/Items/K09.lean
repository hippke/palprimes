import KappaP.Statements
import Omega3.Items.L08

namespace KappaP.K09
open Finset KappaP

lemma sum_range_blocks (φ : ℕ → ℤ) (a M K : ℕ) :
    ∑ m ∈ range M, ∑ i ∈ range K, φ (a + m * K + i) = ∑ j ∈ range (M * K), φ (a + j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc]

lemma sum_blocks_eq_Ico (φ : ℕ → ℤ) (a M K : ℕ) :
    ∑ m : Fin M, ∑ i : Fin K, φ (a + m * K + i) = ∑ k ∈ Ico a (a + M * K), φ k := by
  rw [Fin.sum_univ_eq_sum_range (fun m => ∑ i : Fin K, φ (a + m * K + i))]
  rw [Finset.sum_congr rfl (fun m _ => Fin.sum_univ_eq_sum_range (fun i => φ (a + m * K + i)) K)]
  rw [sum_range_blocks, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]

lemma mK_le (N : ℕ) : mK N ≤ N := by
  unfold mK; omega

/-- The block sum of the middle coefficients is at most `b^(2N+1)`. -/
lemma block_sum_le (b N M K : ℕ) (hb : 3 ≤ b) :
    ∑ k ∈ Ico (mK N - M * K) (mK N), ((Palprimes.cK b N k : ℕ) : ℤ) ≤ (b : ℤ) ^ (2 * N + 1) := by
  have hsub : Ico (mK N - M * K) (mK N) ⊆ range N := by
    intro k hk
    simp only [mem_Ico] at hk
    simp only [mem_range]
    have := mK_le N
    omega
  have hlt := Omega3.L08.l8_csum b N (by omega) (Ico (mK N - M * K) (mK N)) hsub
  have hcast : ∑ k ∈ Ico (mK N - M * K) (mK N), ((Palprimes.cK b N k : ℕ) : ℤ) =
      ((∑ k ∈ Ico (mK N - M * K) (mK N), Palprimes.cK b N k : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
  rw [hcast]
  exact_mod_cast hlt.le

/-- The middle part of the linear form. -/
lemma uform_abs_le (b N H K M : ℕ) (hb : 3 ≤ b) (u : Fin M → Fin K → ℤ)
    (hu : u ∈ ubox H K M) (hMK : M * K ≤ mK N) :
    |uform (fun j => Palprimes.cK b N (mK N - M * K + j)) u| ≤ (H : ℤ) * (b : ℤ) ^ (2 * N + 1) := by
  simp only [ubox, Fintype.mem_piFinset] at hu
  have hbox : ∀ m i, |u m i| ≤ (H : ℤ) := by
    intro m i
    have h := hu m
    simp only [B3Block.box, Fintype.mem_piFinset, Finset.mem_Icc] at h
    exact abs_le.2 (h i)
  have h1 : |uform (fun j => Palprimes.cK b N (mK N - M * K + j)) u| ≤
      ∑ m : Fin M, ∑ i : Fin K, |u m i| * ((Palprimes.cK b N (mK N - M * K + (m * K + i)) : ℕ) : ℤ) := by
    unfold uform
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, Nat.abs_cast]
  have h2 : ∑ m : Fin M, ∑ i : Fin K, |u m i| * ((Palprimes.cK b N (mK N - M * K + (m * K + i)) : ℕ) : ℤ) ≤
      (H : ℤ) * ∑ m : Fin M, ∑ i : Fin K, ((Palprimes.cK b N (mK N - M * K + (m * K + i)) : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hbox m i) (by positivity)
  have h3 : ∑ m : Fin M, ∑ i : Fin K, ((Palprimes.cK b N (mK N - M * K + (m * K + i)) : ℕ) : ℤ) =
      ∑ k ∈ Ico (mK N - M * K) (mK N), ((Palprimes.cK b N k : ℕ) : ℤ) := by
    simp only [← add_assoc]
    rw [sum_blocks_eq_Ico (fun k => ((Palprimes.cK b N k : ℕ) : ℤ)) (mK N - M * K) M K,
      Nat.sub_add_cancel hMK]
  have h4 := block_sum_le b N M K hb
  have hH0 : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg H
  calc |uform (fun j => Palprimes.cK b N (mK N - M * K + j)) u|
      ≤ ∑ m : Fin M, ∑ i : Fin K, |u m i| * ((Palprimes.cK b N (mK N - M * K + (m * K + i)) : ℕ) : ℤ) := h1
    _ ≤ (H : ℤ) * ∑ m : Fin M, ∑ i : Fin K, ((Palprimes.cK b N (mK N - M * K + (m * K + i)) : ℕ) : ℤ) := h2
    _ = (H : ℤ) * ∑ k ∈ Ico (mK N - M * K) (mK N), ((Palprimes.cK b N k : ℕ) : ℤ) := by rw [h3]
    _ ≤ (H : ℤ) * (b : ℤ) ^ (2 * N + 1) := mul_le_mul_of_nonneg_left h4 hH0

/-- The free part: `S * b^(mK N) ≤ b^(2N+1)` when `2 S < W`. -/
lemma tail_le (b N S : ℕ) (hb : 3 ≤ b) (hS : 2 * S < WK b N) :
    (S : ℤ) * ((b ^ mK N : ℕ) : ℤ) ≤ (b : ℤ) ^ (2 * N + 1) := by
  have hnat : 2 * S * b ^ mK N ≤ b ^ (2 * N + 1) := by
    calc 2 * S * b ^ mK N ≤ WK b N * b ^ mK N := by gcongr
      _ = b ^ (ellK N + mK N) := by unfold WK; rw [pow_add]
      _ ≤ b ^ (2 * N + 1) := Nat.pow_le_pow_right (by omega) (by unfold ellK mK; omega)
  have hz : 2 * (S : ℤ) * ((b ^ mK N : ℕ) : ℤ) ≤ (b : ℤ) ^ (2 * N + 1) := by
    exact_mod_cast hnat
  have hpos : (0 : ℤ) ≤ (S : ℤ) * ((b ^ mK N : ℕ) : ℤ) := by positivity
  nlinarith

end KappaP.K09

open Finset in
theorem KappaP.itemK09 : KappaP.ItemK09 := by
  intro b H K M N S hb hMK hS q hq
  obtain ⟨u, t⟩ := q
  simp only [Finset.mem_product] at hq
  obtain ⟨hu, ht⟩ := hq
  have ht' : |t| ≤ (S : ℤ) := by
    simp only [sint, Finset.mem_Icc] at ht
    exact abs_le.2 ht
  have hA := KappaP.K09.uform_abs_le b N H K M hb u hu hMK
  have hT : (0 : ℤ) ≤ (b : ℤ) ^ (2 * N + 1) := by positivity
  have hP : |t * ((b ^ mK N : ℕ) : ℤ)| ≤ (b : ℤ) ^ (2 * N + 1) := by
    rw [abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _)).trans (KappaP.K09.tail_le b N S hb hS)
  have hfin : |freqK b N K M (u, t)| ≤ (H : ℤ) * (b : ℤ) ^ (2 * N + 1) + (b : ℤ) ^ (2 * N + 1) := by
    unfold freqK
    refine (abs_add_le _ _).trans (add_le_add hA ?_)
    exact hP
  have hZ : |freqK b N K M (u, t)| ≤ 100 * ((H : ℤ) + 1) * (b : ℤ) ^ (2 * N + 1) := by
    have hH : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg H
    nlinarith
  have hxx : KappaOmega2.xx b N = (b : ℝ) ^ (2 * N + 1) := rfl
  rw [hxx, ← Int.cast_abs]
  exact_mod_cast hZ
