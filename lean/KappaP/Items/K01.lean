import KappaP.Statements

namespace KappaP.K01
open Finset

/-- Induction on the number of digits: the weighted sum with digits `< b` plus the tail stays below. -/
lemma key (b N : ℕ) : ∀ r, r ≤ N → ∀ u : Fin r → ℕ, (∀ i, u i < b) →
    ∑ i : Fin r, u i * (b ^ (i : ℕ) + b ^ (2 * N - (i : ℕ))) + b ^ (2 * N + 1 - r) + 1 ≤
      b ^ (2 * N + 1) + b ^ r := by
  intro r
  induction r with
  | zero => intro _ u _; simp
  | succ r ih =>
    intro hr u hu
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have hIH : ∑ i : Fin r, u (Fin.castSucc i) * (b ^ (i : ℕ) + b ^ (2 * N - (i : ℕ))) +
        b ^ (2 * N + 1 - r) + 1 ≤ b ^ (2 * N + 1) + b ^ r :=
      ih (by omega) (fun i => u (Fin.castSucc i)) (fun i => hu _)
    have hur : u (Fin.last r) + 1 ≤ b := hu _
    have hY : b ^ (2 * N + 1 - r) = b * b ^ (2 * N - r) := by
      rw [← pow_succ']; congr 1; omega
    have hX : b ^ (r + 1) = b * b ^ r := by rw [pow_succ']
    have hE : b ^ (2 * N + 1 - (r + 1)) = b ^ (2 * N - r) := by congr 1; omega
    rw [hE, hX]
    rw [hY] at hIH
    have hm : (u (Fin.last r) + 1) * (b ^ r + b ^ (2 * N - r)) ≤ b * (b ^ r + b ^ (2 * N - r)) :=
      Nat.mul_le_mul_right _ hur
    nlinarith [hm, hIH]

end KappaP.K01

open Finset in
theorem KappaP.itemK01 : KappaP.ItemK01 := by
  intro b N hb t ht
  have hm : mK N ≤ N := by unfold mK; omega
  have hl : ellK N + mK N = 2 * N + 1 - mK N := by unfold ellK; omega
  rw [dbox, Fintype.mem_piFinset] at ht
  have ht' : ∀ i : Fin (mK N + 1), t i < kB b N i := fun i => Finset.mem_range.mp (ht i)
  have hsum : dval (mK N + 1) (kC b N) t =
      ∑ i : Fin (mK N), t (Fin.castSucc i) * (b ^ (i : ℕ) + b ^ (2 * N - (i : ℕ))) +
        t (Fin.last (mK N)) * b ^ mK N := by
    unfold dval
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hi : (i : ℕ) < mK N := i.isLt
      have hiN : (i : ℕ) < N := by omega
      simp only [Fin.coe_castSucc, kC, if_pos hi, Palprimes.cK, if_pos hiN]
    · simp [kC]
  have hu : ∀ i : Fin (mK N), t (Fin.castSucc i) < b := by
    intro i
    have h := ht' (Fin.castSucc i)
    have hi : (i : ℕ) < mK N := i.isLt
    simpa [kB, hi] using h
  have hlast : t (Fin.last (mK N)) + 1 ≤ b ^ ellK N := by
    have h := ht' (Fin.last (mK N))
    simp [kB, WK] at h
    omega
  have hkey : ∑ i : Fin (mK N), t (Fin.castSucc i) * (b ^ (i : ℕ) + b ^ (2 * N - (i : ℕ))) +
      b ^ (2 * N + 1 - mK N) + 1 ≤ b ^ (2 * N + 1) + b ^ mK N :=
    KappaP.K01.key b N (mK N) hm (fun i => t (Fin.castSucc i)) hu
  have hpow : b ^ ellK N * b ^ mK N = b ^ (2 * N + 1 - mK N) := by
    rw [← pow_add, hl]
  have hmul : (t (Fin.last (mK N)) + 1) * b ^ mK N ≤ b ^ ellK N * b ^ mK N :=
    Nat.mul_le_mul_right _ hlast
  rw [hsum]
  nlinarith [hmul, hkey, hpow]
