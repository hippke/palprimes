import B2Level.Statements
import B3High.SkelBase

/-! # Skeleton, the polynomials: `|P|² ≥ f` at degree 10 (adapted from `B3High.SkelPoly`) -/

set_option linter.style.longLine false

open Finset

namespace B2Level

/-- Chebyshev polynomials as functions. -/
def ch : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, c => c
  | n + 2, c => 2 * c * ch (n + 1) c - ch n c

lemma cos_nat (θ : ℝ) (d : ℕ) : Real.cos ((d : ℝ) * θ) = ch d (Real.cos θ) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [ch]
  | one => simp [ch]
  | more n h1 h2 =>
    rw [ch, ← h1, ← h2]
    have e1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have e2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]; ring

lemma cos_diff (θ : ℝ) (k l : ℕ) :
    Real.cos (((k : ℝ) - (l : ℝ)) * θ) = ch ((k - l) + (l - k)) (Real.cos θ) := by
  rcases le_total l k with h | h
  · rw [← cos_nat, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  · rw [← cos_nat, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, ← Real.cos_neg]
    congr 1; ring

lemma modsq11 (z : Fin 11 → ℝ) (θ : ℝ) :
    ‖B3Block.trigP (H := 10) z θ‖ ^ 2 = ∑ k : Fin 11, ∑ l : Fin 11,
      z k * z l * ch (((k : ℕ) - (l : ℕ)) + ((l : ℕ) - (k : ℕ))) (Real.cos θ) := by
  rw [B3High.I.A01 10 z θ]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [cos_diff θ k l]

/-- Reading off the 225 terms over a list of integers. -/
lemma list11 (z : List ℤ) (T : ℕ → ℝ) :
    ∑ k : Fin 11, ∑ l : Fin 11, ((z.getD (k : ℕ) 0 : ℤ) : ℝ) / 10 ^ 6 * (((z.getD (l : ℕ) 0 : ℤ) : ℝ) / 10 ^ 6) * T (((k : ℕ) - (l : ℕ)) + ((l : ℕ) - (k : ℕ))) =
    (∑ d ∈ Finset.range 11, ((∑ k ∈ Finset.range 11, (if d = 0 then 1 else 2) * z.getD k 0 * (if k + d < 11 then z.getD (k + d) 0 else 0) : ℤ) : ℝ) * T d) / 10 ^ 12 := by
  simp only [Fin.sum_univ_eq_sum_range (fun k => ∑ l : Fin 11, ((z.getD k 0 : ℤ) : ℝ) / 10 ^ 6 * (((z.getD (l : ℕ) 0 : ℤ) : ℝ) / 10 ^ 6) * T ((k - (l : ℕ)) + ((l : ℕ) - k))) 11]
  simp only [fun k => Fin.sum_univ_eq_sum_range (fun l => ((z.getD k 0 : ℤ) : ℝ) / 10 ^ 6 * (((z.getD l 0 : ℤ) : ℝ) / 10 ^ 6) * T ((k - l) + (l - k))) 11]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  generalize z.getD 0 0 = z0
  generalize z.getD 1 0 = z1
  generalize z.getD 2 0 = z2
  generalize z.getD 3 0 = z3
  generalize z.getD 4 0 = z4
  generalize z.getD 5 0 = z5
  generalize z.getD 6 0 = z6
  generalize z.getD 7 0 = z7
  generalize z.getD 8 0 = z8
  generalize z.getD 9 0 = z9
  generalize z.getD 10 0 = z10
  norm_num
  ring

lemma mod_gen (z : List ℤ) (θ : ℝ) :
    ‖B3Block.trigP (H := 10) (zR z) θ‖ ^ 2 =
    (∑ d ∈ Finset.range 11, ((∑ k ∈ Finset.range 11, (if d = 0 then 1 else 2) * z.getD k 0 *
      (if k + d < 11 then z.getD (k + d) 0 else 0) : ℤ) : ℝ) * ch d (Real.cos θ)) / 10 ^ 12 := by
  rw [modsq11]; exact list11 z fun d => ch d (Real.cos θ)

/-- `cos θ = 2 cos²(θ/2) - 1`, in terms of `s = f2 θ`. -/
lemma cos_f2 (θ : ℝ) : Real.cos θ = 2 * f2 θ ^ 2 - 1 := by
  unfold f2
  rw [sq_abs, ← Real.cos_two_mul]
  congr 1; ring

lemma f2_le_of (z : List ℤ) (Q : ℝ → ℝ) (hQ : Majorises Q)
    (h : ∀ θ, ‖B3Block.trigP (H := 10) (zR z) θ‖ ^ 2 = Q (f2 θ)) (θ : ℝ) :
    f2 θ ≤ ‖B3Block.trigP (H := 10) (zR z) θ‖ ^ 2 := by
  rw [h θ]
  exact hQ _ (abs_nonneg _) (Real.abs_cos_le_one _)

set_option maxHeartbeats 4000000 in
lemma mod1 (θ : ℝ) : ‖B3Block.trigP (H := 10) (zR cert1.z) θ‖ ^ 2 = QP1 (f2 θ) := by
  rw [mod_gen, cos_f2]
  generalize f2 θ = s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert1, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP1]
  ring

set_option maxHeartbeats 4000000 in
lemma mod2 (θ : ℝ) : ‖B3Block.trigP (H := 10) (zR cert2.z) θ‖ ^ 2 = QP2 (f2 θ) := by
  rw [mod_gen, cos_f2]
  generalize f2 θ = s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert2, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP2]
  ring

set_option maxHeartbeats 4000000 in
lemma mod3 (θ : ℝ) : ‖B3Block.trigP (H := 10) (zR cert3.z) θ‖ ^ 2 = QP3 (f2 θ) := by
  rw [mod_gen, cos_f2]
  generalize f2 θ = s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert3, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP3]
  ring

set_option maxHeartbeats 4000000 in
lemma mod4 (θ : ℝ) : ‖B3Block.trigP (H := 10) (zR cert4.z) θ‖ ^ 2 = QP4 (f2 θ) := by
  rw [mod_gen, cos_f2]
  generalize f2 θ = s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert4, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP4]
  ring

set_option maxHeartbeats 4000000 in
lemma mod5 (θ : ℝ) : ‖B3Block.trigP (H := 10) (zR cert5.z) θ‖ ^ 2 = QP5 (f2 θ) := by
  rw [mod_gen, cos_f2]
  generalize f2 θ = s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert5, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP5]
  ring

set_option maxHeartbeats 4000000 in
lemma mod6 (θ : ℝ) : ‖B3Block.trigP (H := 10) (zR cert6.z) θ‖ ^ 2 = QP6 (f2 θ) := by
  rw [mod_gen, cos_f2]
  generalize f2 θ = s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert6, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP6]
  ring

set_option maxHeartbeats 4000000 in
lemma mod7 (θ : ℝ) : ‖B3Block.trigP (H := 10) (zR cert7.z) θ‖ ^ 2 = QP7 (f2 θ) := by
  rw [mod_gen, cos_f2]
  generalize f2 θ = s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert7, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP7]
  ring

set_option maxHeartbeats 4000000 in
lemma mod8 (θ : ℝ) : ‖B3Block.trigP (H := 10) (zR cert8.z) θ‖ ^ 2 = QP8 (f2 θ) := by
  rw [mod_gen, cos_f2]
  generalize f2 θ = s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert8, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP8]
  ring

end B2Level
