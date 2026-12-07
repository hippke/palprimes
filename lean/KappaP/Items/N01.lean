import KappaP.Statements

namespace KappaP.N01
open Finset

/-- Digit bound by induction on the number `r` of core digits `u_k` (`k = i + 1`, `i < r`):
the weighted sum `∑ u_k (b^k + b^{2n-k})` plus the tail `b^{2n-r} + b` is at most `b^{2n} + b^{r+1}`. -/
lemma key (b n : ℕ) : ∀ r, r ≤ n → ∀ u : Fin r → ℕ, (∀ i, u i + 1 ≤ b) →
    ∑ i : Fin r, u i * (b ^ ((i : ℕ) + 1) + b ^ (2 * n - ((i : ℕ) + 1))) + b ^ (2 * n - r) + b ≤
      b ^ (2 * n) + b ^ (r + 1) := by
  intro r
  induction r with
  | zero => intro _ u _; simp
  | succ r ih =>
    intro hr u hu
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hIH : ∑ i : Fin r, u (Fin.castSucc i) * (b ^ ((i : ℕ) + 1) + b ^ (2 * n - ((i : ℕ) + 1))) +
        b ^ (2 * n - r) + b ≤ b ^ (2 * n) + b ^ (r + 1) :=
      ih (by omega) (fun i => u (Fin.castSucc i)) (fun i => hu _)
    have hX : b ^ (2 * n - r) = b * b ^ (2 * n - (r + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hZ : b ^ (r + 1 + 1) = b * b ^ (r + 1) := by rw [pow_succ']
    have hm : (u (Fin.last r) + 1) * (b ^ (r + 1) + b ^ (2 * n - (r + 1))) ≤
        b * (b ^ (r + 1) + b ^ (2 * n - (r + 1))) := Nat.mul_le_mul_right _ (hu _)
    nlinarith [hm, hIH, hX, hZ]

end KappaP.N01

open Finset in
theorem KappaP.itemN01 : KappaP.ItemN01 := by
  intro b N hb hN t ht
  rw [dbox, Fintype.mem_piFinset] at ht
  have ht' : ∀ i : Fin (nN N + 2), t i < nB b N i := fun i => Finset.mem_range.mp (ht i)
  have hfN : fN N < N := by unfold fN; omega
  have hf1 : 1 ≤ fN N := by unfold fN; omega
  have hnf : nN N + fN N = N := by unfold nN; omega
  have hn1 : 1 ≤ nN N := by omega
  -- the digit ranges and coefficients of the core
  have hV : nB b N 0 = b ^ (fN N - 1) := by unfold nB VN; simp
  have hB : ∀ i, 1 ≤ i → i ≤ nN N → nB b N i = b := by
    intro i h1 h2; unfold nB; rw [if_neg (by omega), if_pos h2]
  have hT : nB b N (nN N + 1) = 2 * b ^ (fN N - 1) := by
    unfold nB VN; rw [if_neg (by omega), if_neg (by omega)]
  have hCc : ∀ i, 1 ≤ i → i ≤ nN N → nC b N i = b ^ fN N * Palprimes.cK b (nN N) i := by
    intro i h1 h2; unfold nC; rw [if_neg (by omega), if_pos h2]
  have hCt : nC b N (nN N + 1) = b ^ (2 * N + 1 - fN N) := by
    unfold nC; rw [if_neg (by omega), if_neg (by omega)]
  have hC0 : nC b N 0 = 1 := by unfold nC; simp
  -- split off the two ends
  have hdv : dval (nN N + 2) (nC b N) t = t 0 * 1 +
      ∑ i : Fin (nN N), t (Fin.succ (Fin.castSucc i)) * nC b N ((i : ℕ) + 1) +
      t (Fin.succ (Fin.last (nN N))) * nC b N (nN N + 1) := by
    unfold dval
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, hC0]
    ring
  -- the core is at most `b^f` times the weighted sum of the key lemma
  have hcore : ∑ i : Fin (nN N), t (Fin.succ (Fin.castSucc i)) * nC b N ((i : ℕ) + 1) ≤
      b ^ fN N * ∑ i : Fin (nN N), t (Fin.succ (Fin.castSucc i)) *
        (b ^ ((i : ℕ) + 1) + b ^ (2 * nN N - ((i : ℕ) + 1))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
    have hi2 : (i : ℕ) + 1 ≤ nN N := by have := i.isLt; omega
    have hck : Palprimes.cK b (nN N) ((i : ℕ) + 1) ≤
        b ^ ((i : ℕ) + 1) + b ^ (2 * nN N - ((i : ℕ) + 1)) := by
      unfold Palprimes.cK
      split_ifs with h
      · exact le_refl _
      · have e : (i : ℕ) + 1 = nN N := by omega
        rw [e]
        exact Nat.le_add_right _ _
    rw [hCc _ hi1 hi2]
    have h2 := Nat.mul_le_mul_left (t (Fin.succ (Fin.castSucc i))) hck
    have h3 := Nat.mul_le_mul_left (b ^ fN N) h2
    calc t (Fin.succ (Fin.castSucc i)) * (b ^ fN N * Palprimes.cK b (nN N) ((i : ℕ) + 1))
        = b ^ fN N * (t (Fin.succ (Fin.castSucc i)) * Palprimes.cK b (nN N) ((i : ℕ) + 1)) := by ring
      _ ≤ b ^ fN N * (t (Fin.succ (Fin.castSucc i)) *
            (b ^ ((i : ℕ) + 1) + b ^ (2 * nN N - ((i : ℕ) + 1)))) := h3
  -- digit bounds
  have hu1 : ∀ i : Fin (nN N), t (Fin.succ (Fin.castSucc i)) + 1 ≤ b := by
    intro i
    have h := ht' (Fin.succ (Fin.castSucc i))
    have e := hB ((Fin.succ (Fin.castSucc i) : Fin (nN N + 2)) : ℕ)
      (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      (by simp only [Fin.val_succ, Fin.val_castSucc]; have := i.isLt; omega)
    omega
  have h0 : t 0 < b ^ (fN N - 1) := by
    have h := ht' 0
    simp only [Fin.val_zero] at h
    rw [hV] at h
    exact h
  have hl : t (Fin.succ (Fin.last (nN N))) < 2 * b ^ (fN N - 1) := by
    have h := ht' (Fin.succ (Fin.last (nN N)))
    have e : ((Fin.succ (Fin.last (nN N)) : Fin (nN N + 2)) : ℕ) = nN N + 1 := by simp
    rw [e, hT] at h
    exact h
  -- the key lemma with `r = n`
  have hS : ∑ i : Fin (nN N), t (Fin.succ (Fin.castSucc i)) *
        (b ^ ((i : ℕ) + 1) + b ^ (2 * nN N - ((i : ℕ) + 1))) + b ^ (2 * nN N - nN N) + b ≤
      b ^ (2 * nN N) + b ^ (nN N + 1) :=
    KappaP.N01.key b (nN N) (nN N) le_rfl (fun i => t (Fin.succ (Fin.castSucc i))) hu1
  -- powers
  have E1 : b ^ fN N * b ^ (2 * nN N) * b = b ^ (2 * N + 1 - fN N) := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have E2 : b ^ (fN N - 1) * b ^ (2 * N + 1 - fN N) = b ^ (2 * N) := by
    rw [← pow_add]; congr 1; omega
  have E3 : b ^ fN N * b ^ (nN N + 1) = b ^ (N + 1) := by
    rw [← pow_add]; congr 1; omega
  have E4 : b ^ (fN N - 1) * b = b ^ fN N := by
    rw [← pow_succ]; congr 1; omega
  have E5 : b ^ (2 * N + 1) = b * b ^ (2 * N) := pow_succ' _ _
  have E6 : b ^ (fN N - 1) + b ^ (N + 1) ≤ b ^ (2 * N) := by
    have a1 : b ^ (fN N - 1) ≤ b ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : b ^ (N + 2) ≤ b ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : b ^ (N + 2) = b ^ N * (b * b) := by ring
    have h4 : b ^ (N + 1) = b ^ N * b := by ring
    have h5 : b ^ N * (b + 1) ≤ b ^ N * (b * b) := Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith
  have hSle : ∑ i : Fin (nN N), t (Fin.succ (Fin.castSucc i)) *
        (b ^ ((i : ℕ) + 1) + b ^ (2 * nN N - ((i : ℕ) + 1))) ≤
      b ^ (2 * nN N) + b ^ (nN N + 1) := by
    omega
  have hcoreB := Nat.mul_le_mul_left (b ^ fN N) hSle
  have hl' : t (Fin.succ (Fin.last (nN N))) + 1 ≤ 2 * b ^ (fN N - 1) := by omega
  have hmulH := Nat.mul_le_mul_right (b ^ (2 * N + 1 - fN N)) hl'
  rw [hdv, hCt, E5]
  have hX : b ^ fN N * b ^ (2 * nN N) ≤ b ^ (2 * N + 1 - fN N) := by
    rw [← E1]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h3D : 3 * b ^ (2 * N) ≤ b * b ^ (2 * N) := Nat.mul_le_mul_right _ hb
  linarith [hcore, hcoreB, hmulH, E2, E3, E6, hX, h0, h3D]
