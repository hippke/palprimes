import B2Level.Statements

set_option linter.style.longLine false

open Finset

namespace B2Level.F02

lemma palCoeff_nonneg (N k : ℕ) : (0 : ℤ) ≤ B2Level.palC N k := by
  unfold B2Level.palC
  positivity

/-- Closed form of the sums: `∑_{k<m} c_k + 2^(2N+1-m) = 2^m - 1 + 2^(2N+1)` for `m ≤ N`. -/
lemma sum_palC_closed (N : ℕ) : ∀ m : ℕ, m ≤ N →
    ∑ k ∈ range m, B2Level.palC N k + 2 ^ (2 * N + 1 - m) = 2 ^ m - 1 + 2 ^ (2 * N + 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have e1 : 2 * N + 1 - (m + 1) = 2 * N - m := by omega
    have e2 : 2 * N + 1 - m = (2 * N - m) + 1 := by omega
    rw [e2, pow_succ] at ih'
    have hc : B2Level.palC N m = 2 ^ m + 2 ^ (2 * N - m) := rfl
    rw [e1, Finset.sum_range_succ, pow_succ, hc]
    linarith

lemma sum_palC_le (N : ℕ) : ∑ k ∈ range N, B2Level.palC N k ≤ 2 ^ (2 * N + 1) := by
  have h := sum_palC_closed N N le_rfl
  have e : 2 * N + 1 - N = N + 1 := by omega
  rw [e, pow_succ] at h
  have hpos : (0 : ℤ) ≤ 2 ^ N := by positivity
  linarith

/-- The innermost `n` coefficients form the block `Ico (N - n) N`. -/
lemma sum_palC_Ico (N n : ℕ) (hn : n ≤ N) :
    ∑ j : Fin n, B2Level.palC N (N - n + j) = ∑ k ∈ Ico (N - n) N, B2Level.palC N k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => B2Level.palC N (N - n + j)) n, Finset.sum_Ico_eq_sum_range,
    Nat.sub_sub_self hn]

end B2Level.F02

theorem B2Level.itemF02 : B2Level.ItemF02 := by
  intro H N n u hn hu
  have h1 : |B2Level.Wn N n u| ≤ ∑ j, |u j| * B2Level.palC N (N - n + j) := by
    unfold B2Level.Wn
    calc |∑ j, u j * B2Level.palC N (N - n + j)|
        ≤ ∑ j, |u j * B2Level.palC N (N - n + j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |u j| * B2Level.palC N (N - n + j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (B2Level.F02.palCoeff_nonneg N _)]
  have h2 : ∑ j, |u j| * B2Level.palC N (N - n + j) ≤
      (H : ℤ) * ∑ j : Fin n, B2Level.palC N (N - n + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hum : u ∈ B3Block.box H n := hu
    simp only [B3Block.box, Fintype.mem_piFinset, Finset.mem_Icc] at hum
    have habs : |u j| ≤ (H : ℤ) := abs_le.2 (hum j)
    exact mul_le_mul_of_nonneg_right habs (B2Level.F02.palCoeff_nonneg N _)
  have h3 : ∑ k ∈ Finset.Ico (N - n) N, B2Level.palC N k ≤ ∑ k ∈ Finset.range N, B2Level.palC N k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => B2Level.F02.palCoeff_nonneg N k)
    intro k hk
    simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
    exact hk.2
  have h4 : ∑ k ∈ Finset.range N, B2Level.palC N k ≤ 2 ^ (2 * N + 1) :=
    B2Level.F02.sum_palC_le N
  have hH0 : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg H
  calc |B2Level.Wn N n u|
      ≤ (H : ℤ) * ∑ j : Fin n, B2Level.palC N (N - n + j) := h1.trans h2
    _ = (H : ℤ) * ∑ k ∈ Finset.Ico (N - n) N, B2Level.palC N k := by
        rw [B2Level.F02.sum_palC_Ico N n hn]
    _ ≤ (H : ℤ) * ∑ k ∈ Finset.range N, B2Level.palC N k := mul_le_mul_of_nonneg_left h3 hH0
    _ ≤ (H : ℤ) * 2 ^ (2 * N + 1) := mul_le_mul_of_nonneg_left h4 hH0
