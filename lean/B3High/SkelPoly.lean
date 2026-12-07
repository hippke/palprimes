import B3High.SkelBase

/-! # Skeleton, the polynomials: `|P|² ≥ f` at degree 14 -/

set_option linter.style.longLine false

open Finset

namespace B3High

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

lemma sum15 (g : Fin 15 → ℝ) : ∑ k, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl

lemma modsq15 (z : Fin 15 → ℝ) (θ : ℝ) :
    ‖B3Block.trigP (H := 14) z θ‖ ^ 2 = ∑ k : Fin 15, ∑ l : Fin 15,
      z k * z l * ch (((k : ℕ) - (l : ℕ)) + ((l : ℕ) - (k : ℕ))) (Real.cos θ) := by
  rw [I.A01 14 z θ]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [cos_diff θ k l]

/-- Reading off the 225 terms over a list of integers. -/
lemma list15 (z : List ℤ) (T : ℕ → ℝ) :
    ∑ k : Fin 15, ∑ l : Fin 15, ((z.getD (k : ℕ) 0 : ℤ) : ℝ) / 10 ^ 6 * (((z.getD (l : ℕ) 0 : ℤ) : ℝ) / 10 ^ 6) * T (((k : ℕ) - (l : ℕ)) + ((l : ℕ) - (k : ℕ))) =
    (∑ d ∈ Finset.range 15, ((∑ k ∈ Finset.range 15, (if d = 0 then 1 else 2) * z.getD k 0 * (if k + d < 15 then z.getD (k + d) 0 else 0) : ℤ) : ℝ) * T d) / 10 ^ 12 := by
  simp only [Fin.sum_univ_eq_sum_range (fun k => ∑ l : Fin 15, ((z.getD k 0 : ℤ) : ℝ) / 10 ^ 6 * (((z.getD (l : ℕ) 0 : ℤ) : ℝ) / 10 ^ 6) * T ((k - (l : ℕ)) + ((l : ℕ) - k))) 15]
  simp only [fun k => Fin.sum_univ_eq_sum_range (fun l => ((z.getD k 0 : ℤ) : ℝ) / 10 ^ 6 * (((z.getD l 0 : ℤ) : ℝ) / 10 ^ 6) * T ((k - l) + (l - k))) 15]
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
  generalize z.getD 11 0 = z11
  generalize z.getD 12 0 = z12
  generalize z.getD 13 0 = z13
  generalize z.getD 14 0 = z14
  norm_num
  ring

lemma mod_gen (z : List ℤ) (θ : ℝ) :
    ‖B3Block.trigP (H := 14) (zR z) θ‖ ^ 2 =
    (∑ d ∈ Finset.range 15, ((∑ k ∈ Finset.range 15, (if d = 0 then 1 else 2) * z.getD k 0 *
      (if k + d < 15 then z.getD (k + d) 0 else 0) : ℤ) : ℝ) * ch d (Real.cos θ)) / 10 ^ 12 := by
  rw [modsq15]; exact list15 z fun d => ch d (Real.cos θ)

lemma digitF_le_of (z : List ℤ) (Q : ℝ → ℝ) (hQ : Majorises Q)
    (h : ∀ θ, ‖B3Block.trigP (H := 14) (zR z) θ‖ ^ 2 = Q (Real.cos θ)) (θ : ℝ) :
    B3Block.digitF θ ≤ ‖B3Block.trigP (H := 14) (zR z) θ‖ ^ 2 := by
  rw [h θ]
  exact hQ _ (Real.neg_one_le_cos θ) (Real.cos_le_one θ)

set_option maxHeartbeats 4000000 in
lemma mod1 (θ : ℝ) : ‖B3Block.trigP (H := 14) (zR cert1.z) θ‖ ^ 2 = QP1 (Real.cos θ) := by
  rw [mod_gen]
  generalize Real.cos θ = c
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert1, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP1]
  ring

set_option maxHeartbeats 4000000 in
lemma mod2 (θ : ℝ) : ‖B3Block.trigP (H := 14) (zR cert2.z) θ‖ ^ 2 = QP2 (Real.cos θ) := by
  rw [mod_gen]
  generalize Real.cos θ = c
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert2, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP2]
  ring

set_option maxHeartbeats 4000000 in
lemma mod3 (θ : ℝ) : ‖B3Block.trigP (H := 14) (zR cert3.z) θ‖ ^ 2 = QP3 (Real.cos θ) := by
  rw [mod_gen]
  generalize Real.cos θ = c
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert3, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP3]
  ring

set_option maxHeartbeats 4000000 in
lemma mod4 (θ : ℝ) : ‖B3Block.trigP (H := 14) (zR cert4.z) θ‖ ^ 2 = QP4 (Real.cos θ) := by
  rw [mod_gen]
  generalize Real.cos θ = c
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert4, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP4]
  ring

set_option maxHeartbeats 4000000 in
lemma mod5 (θ : ℝ) : ‖B3Block.trigP (H := 14) (zR cert5.z) θ‖ ^ 2 = QP5 (Real.cos θ) := by
  rw [mod_gen]
  generalize Real.cos θ = c
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert5, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP5]
  ring

set_option maxHeartbeats 4000000 in
lemma mod6 (θ : ℝ) : ‖B3Block.trigP (H := 14) (zR cert6.z) θ‖ ^ 2 = QP6 (Real.cos θ) := by
  rw [mod_gen]
  generalize Real.cos θ = c
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert6, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP6]
  ring

set_option maxHeartbeats 4000000 in
lemma mod7 (θ : ℝ) : ‖B3Block.trigP (H := 14) (zR cert7.z) θ‖ ^ 2 = QP7 (Real.cos θ) := by
  rw [mod_gen]
  generalize Real.cos θ = c
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cert7, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num [ch, QP7]
  ring

end B3High
