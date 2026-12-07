import KappaP.Statements

-- further imports: none beyond KappaP.Statements (the statement uses Palprimes and KappaP names)

namespace KappaP.N16
open Finset

/-- A nonzero value of a digit law is attained by a digit vector of nonzero weight. -/
theorem exists_mem_of_dlaw_ne_zero (j : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (n : ℕ)
    (h : KappaP.dlaw j B c g n ≠ 0) :
    ∃ t ∈ KappaP.dbox j B, KappaP.dval j c t = n ∧ ∏ i : Fin j, g i (t i) ≠ 0 := by
  unfold KappaP.dlaw at h
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨t, ht, ?_, ?_⟩
  · by_contra hc
    exact hne (by simp [hc])
  · intro hp
    exact hne (by simp [hp])

/-- Splitting a digit sum over `Fin (m+2)` into its two ends and the core. -/
theorem sum_split (m : ℕ) (c : ℕ → ℕ) (t : Fin (m + 2) → ℕ) :
    ∑ i : Fin (m + 2), t i * c i =
      t 0 * c 0 + (∑ k ∈ Icc 1 m, if h : k < m + 2 then t ⟨k, h⟩ * c k else 0)
        + t (Fin.last (m + 1)) * c (m + 1) := by
  have h1 : ∑ i : Fin (m + 2), t i * c i =
      ∑ k ∈ range (m + 1 + 1), (if h : k < m + 2 then t ⟨k, h⟩ * c k else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < m + 2 then t ⟨k, h⟩ * c k else 0)]
    apply Finset.sum_congr rfl
    intro i _
    simp [i.isLt]
  have hIcc : Icc 1 m = Ico 1 (m + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_Ico_succ_top (by omega), hIcc]
  simp [Fin.last]
  ring

end KappaP.N16

open Finset in
open KappaP in
open Palprimes (cK) in
theorem KappaP.itemN16 : KappaP.ItemN16 := by
  intro b N n g hN h
  have h' : KappaP.dlaw (nN N + 2) (nB b N) (nC b N) (nG b g N) n ≠ 0 := h
  obtain ⟨t, ht, hv, hp⟩ := KappaP.N16.exists_mem_of_dlaw_ne_zero _ _ _ _ _ h'
  have ht' : ∀ i : Fin (nN N + 2), t i < nB b N i := fun i =>
    Finset.mem_range.mp (Fintype.mem_piFinset.mp ht i)
  -- the two ends
  have hv0 : t 0 < VN b N := by
    have := ht' 0
    simpa [nB] using this
  have hwt : nG b g N (nN N + 1) (t (Fin.last (nN N + 1))) ≠ 0 := by
    have := Finset.prod_ne_zero_iff.mp hp (Fin.last (nN N + 1)) (Finset.mem_univ _)
    simpa [Fin.val_last] using this
  have hG : nG b g N (nN N + 1) = hiW (VN b N) := by
    unfold nG
    simp [show ¬ (nN N + 1 ≤ nN N) by omega]
  rw [hG] at hwt
  have hVw : VN b N ≤ t (Fin.last (nN N + 1)) ∧ t (Fin.last (nN N + 1)) < 2 * VN b N := by
    by_contra hc
    exact hwt (by unfold hiW; rw [if_neg hc])
  -- the digit sum
  have hsum := KappaP.N16.sum_split (nN N) (nC b N) t
  unfold KappaP.dval at hv
  rw [hsum] at hv
  have hc0 : nC b N 0 = 1 := by simp [nC]
  have hcl : nC b N (nN N + 1) = b ^ (2 * N + 1 - fN N) := by
    unfold nC
    simp
  have mid : (∑ k ∈ Icc 1 (nN N), if h : k < nN N + 2 then t ⟨k, h⟩ * nC b N k else 0) =
      b ^ fN N * ∑ k ∈ Icc 1 (nN N), (if h : k < nN N + 2 then t ⟨k, h⟩ else 0) * cK b (nN N) k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkn : k < nN N + 2 := by omega
    have hcK : nC b N k = b ^ fN N * cK b (nN N) k := by
      unfold nC
      rw [if_neg (by omega), if_pos hk.2]
    rw [dif_pos hkn, dif_pos hkn, hcK]
    ring
  refine ⟨t 0, t (Fin.last (nN N + 1)),
    fun k => if h : k < nN N + 2 then t ⟨k, h⟩ else 0, hv0, hVw.1, hVw.2, ?_, ?_⟩
  · intro k hk
    dsimp only
    rw [Finset.mem_Icc] at hk
    rw [dif_pos (show k < nN N + 2 by omega)]
    have := ht' ⟨k, by omega⟩
    simp only [nB, if_neg (show k ≠ 0 by omega), if_pos hk.2] at this
    exact this
  · dsimp only
    rw [hc0, hcl, mid] at hv
    linarith
