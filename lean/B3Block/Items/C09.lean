import B3Block.Statements

namespace B3Block.C09
open B3Block Finset

def ok (s : ℤ × ℤ) (d : ℤ) : Bool :=
  decide (3 ∣ s.1 + d ∧ ((s.1 + d) / 3, 3 * s.2 + d) ∈ relStates)

lemma sum_runW_eq (r : ℤ → ℝ) (g : ℤ × ℤ → ℝ) (s : ℤ × ℤ) :
    ∑ d ∈ Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ), r d * runW g s [d] =
      ∑ d ∈ (Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ)).filter (fun d => ok s d = true),
        r d * g ((s.1 + d) / 3, 3 * s.2 + d) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [runW, ok, decide_eq_true_eq]
  split_ifs <;> simp

lemma f_00 : (Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ)).filter (fun d => ok (0, 0) d = true) = {-3, 0, 3} := by decide
lemma f_13 : (Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ)).filter (fun d => ok (1, 3) d = true) = {-7} := by decide
lemma f_n1n3 : (Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ)).filter (fun d => ok (-1, -3) d = true) = {7} := by decide
lemma f_n22 : (Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ)).filter (fun d => ok (-2, 2) d = true) = {-7, -4} := by decide
lemma f_2n2 : (Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ)).filter (fun d => ok (2, -2) d = true) = {4, 7} := by decide
lemma f_n3n1 : (Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ)).filter (fun d => ok (-3, -1) d = true) = {0, 3, 6} := by decide
lemma f_31 : (Finset.Icc (-((8 : ℕ) : ℤ)) ((8 : ℕ) : ℤ)).filter (fun d => ok (3, 1) d = true) = {-6, -3, 0} := by decide

end B3Block.C09

theorem B3Block.itemC09 : B3Block.ItemC09 := by
  intro r wA wC wD L hr hO hA hC hD s hs
  rw [B3Block.C09.sum_runW_eq]
  have hr3 : r (-3) = r 3 := hr 3
  have hr4 : r (-4) = r 4 := hr 4
  have hr6 : r (-6) = r 6 := hr 6
  have hr7 : r (-7) = r 7 := hr 7
  simp only [relStates, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [B3Block.C09.f_00]
    norm_num [wvec]
    rw [hr3]
    linarith
  · rw [B3Block.C09.f_13]
    norm_num [wvec]
    rw [hr7]
    linarith
  · rw [B3Block.C09.f_n1n3]
    norm_num [wvec]
    linarith
  · rw [B3Block.C09.f_n22]
    norm_num [wvec]
    rw [hr4, hr7]
    linarith
  · rw [B3Block.C09.f_2n2]
    norm_num [wvec]
    linarith
  · rw [B3Block.C09.f_n3n1]
    norm_num [wvec]
    linarith
  · rw [B3Block.C09.f_31]
    norm_num [wvec]
    rw [hr3, hr6]
    linarith
