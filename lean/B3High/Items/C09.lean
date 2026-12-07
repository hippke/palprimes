import B3High.Statements

namespace B3High.C09
open Finset

/-- Digit `d` is admissible at `s`: `3 ∣ s₁ + d` and the target is a relevant state. -/
def ok (s : ℤ × ℤ) (d : ℤ) : Bool :=
  decide (3 ∣ s.1 + d ∧ ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates)

lemma sum_runW_eq (r : ℤ → ℝ) (g : ℤ × ℤ → ℝ) (s : ℤ × ℤ) :
    ∑ d ∈ Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ), r d * runW g s [d] =
      ∑ d ∈ (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok s d = true),
        r d * g ((s.1 + d) / 3, 3 * s.2 + d) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [runW, ok, decide_eq_true_eq]
  split_ifs <;> simp

lemma f_0_0 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (0, 0) d = true) = {(-6), (-3), 0, 3, 6} := by decide +kernel

lemma f_1_m5 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (1, -5) d = true) = {11, 14} := by decide +kernel

lemma f_m1_5 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (-1, 5) d = true) = {(-14), (-11)} := by decide +kernel

lemma f_1_3 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (1, 3) d = true) = {(-13), (-10), (-7), (-4)} := by decide +kernel

lemma f_m1_m3 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (-1, -3) d = true) = {4, 7, 10, 13} := by decide +kernel

lemma f_2_m2 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (2, -2) d = true) = {1, 4, 7, 10} := by decide +kernel

lemma f_m2_2 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (-2, 2) d = true) = {(-10), (-7), (-4), (-1)} := by decide +kernel

lemma f_2_6 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (2, 6) d = true) = {(-14)} := by decide +kernel

lemma f_m2_m6 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (-2, -6) d = true) = {14} := by decide +kernel

lemma f_3_1 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (3, 1) d = true) = {(-9), (-6), (-3), 0, 3} := by decide +kernel

lemma f_m3_m1 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (-3, -1) d = true) = {(-3), 0, 3, 6, 9} := by decide +kernel

lemma f_4_m4 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (4, -4) d = true) = {8, 11, 14} := by decide +kernel

lemma f_m4_4 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (-4, 4) d = true) = {(-14), (-11), (-8)} := by decide +kernel

lemma f_4_4 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (4, 4) d = true) = {(-13), (-10), (-7)} := by decide +kernel

lemma f_m4_m4 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (-4, -4) d = true) = {7, 10, 13} := by decide +kernel

lemma f_5_m1 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (5, -1) d = true) = {(-2), 1, 4, 7} := by decide +kernel

lemma f_m5_1 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (-5, 1) d = true) = {(-7), (-4), (-1), 2} := by decide +kernel

lemma f_6_2 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (6, 2) d = true) = {(-12), (-9), (-6), (-3), 0} := by decide +kernel

lemma f_m6_m2 : (Finset.Icc (-((14 : ℕ) : ℤ)) ((14 : ℕ) : ℤ)).filter (fun d => ok (-6, -2) d = true) = {0, 3, 6, 9, 12} := by decide +kernel

end B3High.C09

theorem B3High.itemC09 : B3High.ItemC09 := by
  intro r W hr hW i hi s hs
  rw [B3High.C09.sum_runW_eq]
  -- the sign identities of W on the targets (targets are ± representatives)

  have hW_m1_5 : W (-1, 5) = W (1, -5) := by
    have h := hW (1, -5) (by decide)
    simpa using h

  have hW_m1_m3 : W (-1, -3) = W (1, 3) := by
    have h := hW (1, 3) (by decide)
    simpa using h

  have hW_m2_2 : W (-2, 2) = W (2, -2) := by
    have h := hW (2, -2) (by decide)
    simpa using h

  have hW_m2_m6 : W (-2, -6) = W (2, 6) := by
    have h := hW (2, 6) (by decide)
    simpa using h

  have hW_m3_m1 : W (-3, -1) = W (3, 1) := by
    have h := hW (3, 1) (by decide)
    simpa using h

  have hW_m4_4 : W (-4, 4) = W (4, -4) := by
    have h := hW (4, -4) (by decide)
    simpa using h

  have hW_m4_m4 : W (-4, -4) = W (4, 4) := by
    have h := hW (4, 4) (by decide)
    simpa using h

  have hW_m5_1 : W (-5, 1) = W (5, -1) := by
    have h := hW (5, -1) (by decide)
    simpa using h

  have hW_m6_m2 : W (-6, -2) = W (6, 2) := by
    have h := hW (6, 2) (by decide)
    simpa using h

  interval_cases i

  · rcases hs with rfl | rfl
    · rw [show repStates.getD 0 (0, 0) = (0, 0) from rfl, B3High.C09.f_0_0]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 0 (0, 0) = (0, 0) from rfl, B3High.C09.f_0_0]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
  · rcases hs with rfl | rfl
    · rw [show repStates.getD 1 (0, 0) = (1, -5) from rfl, B3High.C09.f_1_m5]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 1 (0, 0) = (-1, 5) from rfl, B3High.C09.f_m1_5]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
  · rcases hs with rfl | rfl
    · rw [show repStates.getD 2 (0, 0) = (1, 3) from rfl, B3High.C09.f_1_3]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 2 (0, 0) = (-1, -3) from rfl, B3High.C09.f_m1_m3]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
  · rcases hs with rfl | rfl
    · rw [show repStates.getD 3 (0, 0) = (2, -2) from rfl, B3High.C09.f_2_m2]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 3 (0, 0) = (-2, 2) from rfl, B3High.C09.f_m2_2]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
  · rcases hs with rfl | rfl
    · rw [show repStates.getD 4 (0, 0) = (2, 6) from rfl, B3High.C09.f_2_6]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 4 (0, 0) = (-2, -6) from rfl, B3High.C09.f_m2_m6]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
  · rcases hs with rfl | rfl
    · rw [show repStates.getD 5 (0, 0) = (3, 1) from rfl, B3High.C09.f_3_1]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 5 (0, 0) = (-3, -1) from rfl, B3High.C09.f_m3_m1]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
  · rcases hs with rfl | rfl
    · rw [show repStates.getD 6 (0, 0) = (4, -4) from rfl, B3High.C09.f_4_m4]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 6 (0, 0) = (-4, 4) from rfl, B3High.C09.f_m4_4]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
  · rcases hs with rfl | rfl
    · rw [show repStates.getD 7 (0, 0) = (4, 4) from rfl, B3High.C09.f_4_4]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 7 (0, 0) = (-4, -4) from rfl, B3High.C09.f_m4_m4]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
  · rcases hs with rfl | rfl
    · rw [show repStates.getD 8 (0, 0) = (5, -1) from rfl, B3High.C09.f_5_m1]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 8 (0, 0) = (-5, 1) from rfl, B3High.C09.f_m5_1]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
  · rcases hs with rfl | rfl
    · rw [show repStates.getD 9 (0, 0) = (6, 2) from rfl, B3High.C09.f_6_2]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith
    · rw [show -repStates.getD 9 (0, 0) = (-6, -2) from rfl, B3High.C09.f_m6_m2]
      norm_num [rowsN, repStates, hr, hW_m1_5, hW_m1_m3, hW_m2_2, hW_m2_m6, hW_m3_m1, hW_m4_4, hW_m4_m4, hW_m5_1, hW_m6_m2, Finset.sum_insert, Finset.sum_singleton] <;> linarith