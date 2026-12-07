import KappaP.Statements

-- further imports: none beyond KappaP.Statements

namespace KappaP.N02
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

/-- `(r + P X) / P = X` for `r < P`. -/
lemma pdiv_helper (r X P : ℕ) (hr : r < P) (hP : 0 < P) : (r + P * X) / P = X := by
  rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hr, zero_add]

/-- Two numbers that differ only in their lowest `f` digits have the same quotient by `b^f`. -/
lemma pdiv_eq (b f K v v' w S : ℕ) (hb : 0 < b) (hfK : f ≤ K) (hv : v < b ^ f) (hv' : v' < b ^ f) :
    (v + b ^ f * S + w * b ^ K) / b ^ f = (v' + b ^ f * S + w * b ^ K) / b ^ f := by
  have hbK : b ^ K = b ^ f * b ^ (K - f) := by
    rw [← pow_add]; congr 1; omega
  have hP : 0 < b ^ f := pow_pos hb f
  have e : ∀ r : ℕ, r + b ^ f * S + w * b ^ K = r + b ^ f * (S + w * b ^ (K - f)) := by
    intro r; rw [hbK]; ring
  rw [e v, e v', pdiv_helper v _ _ hv hP, pdiv_helper v' _ _ hv' hP]

end KappaP.N02

open Finset in
open KappaP in
theorem KappaP.itemN02 : KappaP.ItemN02 := by
  intro hN1 hN16 hN17
  unfold SuppN
  intro b N n g hb hN h
  have h' : dlaw (nN N + 2) (nB b N) (nC b N) (nG b g N) n ≠ 0 := h
  obtain ⟨t, ht, hv, _⟩ := KappaP.N02.exists_mem_of_dlaw_ne_zero _ _ _ _ _ h'
  have hlt : n < b ^ (2 * N + 1) := by
    have := hN1 b N hb hN t ht
    rw [hv] at this
    exact this
  obtain ⟨v, w, d, hv_lt, hw1, hw2, hd, hn⟩ := hN16 b N n g hN h
  obtain ⟨v', hv'_lt, hpal⟩ := hN17 b N w d hb hN hw1 hw2 hd
  have hf1 : 1 ≤ fN N := by unfold fN; omega
  have hfN : fN N ≤ N := by unfold fN; omega
  have hVle : VN b N ≤ b ^ fN N := by
    unfold VN
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, hlt, ?_⟩
  · have h1 : VN b N * b ^ (2 * N + 1 - fN N) ≤ w * b ^ (2 * N + 1 - fN N) :=
      Nat.mul_le_mul_right _ hw1
    have h2 : b ^ (2 * N) = VN b N * b ^ (2 * N + 1 - fN N) := by
      unfold VN
      rw [← pow_add]
      congr 1
      omega
    rw [hn, h2]
    exact le_trans h1 (Nat.le_add_left _ _)
  · unfold PalExcept
    refine ⟨_, hpal, ?_⟩
    rw [hn]
    exact KappaP.N02.pdiv_eq b (fN N) (2 * N + 1 - fN N) v v' w _ (by omega)
      (by omega) (lt_of_lt_of_le hv_lt hVle) hv'_lt
