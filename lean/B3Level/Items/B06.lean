import B3Level.Statements
import Omega3.Items.L08

namespace B3Level.B06

open B3Level B3Block Finset

lemma palCoeff_nonneg (N k : ℕ) : (0 : ℤ) ≤ palCoeff N k := by
  unfold palCoeff
  positivity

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

lemma sum_palCoeff_range_le (N : ℕ) :
    ∑ k ∈ range N, palCoeff N k ≤ (3 : ℤ) ^ (2 * N + 1) := by
  have hlt := Omega3.L08.l8_csum 3 N (by norm_num) (range N) Subset.rfl
  have hcast : ∑ k ∈ range N, palCoeff N k = ((∑ k ∈ range N, Palprimes.cK 3 N k : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k < N := mem_range.1 hk
    simp [palCoeff, Palprimes.cK, hkN]
  rw [hcast]
  exact_mod_cast hlt.le

end B3Level.B06

theorem B3Level.itemB06 : B3Level.ItemB06 := by
  intro H K N M u hMN hu
  have h1 : |B3Block.carryW K N M u| ≤
      ∑ m : Fin M, ∑ i : Fin K, |u m i| * B3Block.palCoeff N (N - M * K + m * K + i) := by
    unfold B3Block.carryW
    calc |∑ m, ∑ i, u m i * B3Block.palCoeff N (N - M * K + m * K + i)|
        ≤ ∑ m, |∑ i, u m i * B3Block.palCoeff N (N - M * K + m * K + i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, ∑ i, |u m i * B3Block.palCoeff N (N - M * K + m * K + i)| :=
          Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m, ∑ i, |u m i| * B3Block.palCoeff N (N - M * K + m * K + i) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (B3Level.B06.palCoeff_nonneg N _)]
  have h2 : ∑ m : Fin M, ∑ i : Fin K, |u m i| * B3Block.palCoeff N (N - M * K + m * K + i) ≤
      (H : ℤ) * ∑ m : Fin M, ∑ i : Fin K, B3Block.palCoeff N (N - M * K + m * K + i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hum : u m ∈ B3Block.box H K := hu m
    simp only [B3Block.box, Fintype.mem_piFinset, Finset.mem_Icc] at hum
    have habs : |u m i| ≤ (H : ℤ) := abs_le.2 (hum i)
    exact mul_le_mul_of_nonneg_right habs (B3Level.B06.palCoeff_nonneg N _)
  have h3 : ∑ m : Fin M, ∑ i : Fin K, B3Block.palCoeff N (N - M * K + m * K + i) =
      ∑ k ∈ Finset.Ico (N - M * K) N, B3Block.palCoeff N k := by
    rw [B3Level.B06.sum_blocks_eq_Ico (B3Block.palCoeff N) (N - M * K) M K, Nat.sub_add_cancel hMN]
  have h4 : ∑ k ∈ Finset.Ico (N - M * K) N, B3Block.palCoeff N k ≤
      ∑ k ∈ Finset.range N, B3Block.palCoeff N k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => B3Level.B06.palCoeff_nonneg N k)
    intro k hk
    simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
    exact hk.2
  have h5 : ∑ k ∈ Finset.range N, B3Block.palCoeff N k ≤ (3 : ℤ) ^ (2 * N + 1) :=
    B3Level.B06.sum_palCoeff_range_le N
  have hH0 : (0 : ℤ) ≤ H := Int.natCast_nonneg H
  calc |B3Block.carryW K N M u|
      ≤ (H : ℤ) * ∑ m : Fin M, ∑ i : Fin K, B3Block.palCoeff N (N - M * K + m * K + i) := h1.trans h2
    _ = (H : ℤ) * ∑ k ∈ Finset.Ico (N - M * K) N, B3Block.palCoeff N k := by rw [h3]
    _ ≤ (H : ℤ) * ∑ k ∈ Finset.range N, B3Block.palCoeff N k := mul_le_mul_of_nonneg_left h4 hH0
    _ ≤ (H : ℤ) * 3 ^ (2 * N + 1) := mul_le_mul_of_nonneg_left h5 hH0
