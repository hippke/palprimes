import KappaP.Statements

-- further imports: none beyond KappaP.Statements (the statement uses Palprimes and KappaP names)

namespace KappaP.K15
open Finset

/-- A nonzero value of a digit law is attained by some digit vector. -/
theorem exists_mem_of_dlaw_ne_zero (j : ℕ) (B c : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (n : ℕ)
    (h : KappaP.dlaw j B c g n ≠ 0) : ∃ t ∈ KappaP.dbox j B, KappaP.dval j c t = n := by
  unfold KappaP.dlaw at h
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨t, ht, ?_⟩
  by_contra hc
  exact hne (by simp [hc])

end KappaP.K15

open Finset in
open KappaP in
open Palprimes (cK) in
theorem KappaP.itemK15 : KappaP.ItemK15 := by
  intro b N n g h
  have h' : dlaw (mK N + 1) (kB b N) (kC b N) (kG b g N) n ≠ 0 := h
  obtain ⟨t, ht, hv⟩ := KappaP.K15.exists_mem_of_dlaw_ne_zero _ _ _ _ _ h'
  have ht' : ∀ i : Fin (mK N + 1), t i < kB b N i := by
    intro i
    have := Fintype.mem_piFinset.mp ht i
    exact Finset.mem_range.mp this
  have hd : ∀ (k : ℕ) (hk : k < mK N), t ⟨k, by omega⟩ < b := by
    intro k hk
    have := ht' ⟨k, by omega⟩
    simpa [kB, hk] using this
  have hw : t (Fin.last (mK N)) < WK b N := by
    have := ht' (Fin.last (mK N))
    simpa [kB] using this
  unfold dval at hv
  refine ⟨fun k => if hk : k < mK N then t ⟨k, by omega⟩ else 0, t (Fin.last (mK N)), ?_, hw, ?_⟩
  · intro k hk
    simp only [dif_pos hk]
    exact hd k hk
  · rw [← hv, Fin.sum_univ_castSucc, Finset.sum_range]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hi : (i : ℕ) < mK N := i.isLt
      show t i.castSucc * kC b N (i.castSucc : ℕ) =
        (if hk : (i : ℕ) < mK N then t ⟨i, by omega⟩ else 0) * cK b N i
      rw [dif_pos hi, Fin.coe_castSucc, kC, if_pos hi]
      rfl
    · simp [kC]
