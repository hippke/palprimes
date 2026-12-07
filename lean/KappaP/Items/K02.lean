import KappaP.Statements

open KappaOmega2 (IsDigitWeight)

namespace KappaP.K02
open Finset

/-- The coefficient `c_0 = 1 + b^(2N)` of the outermost digit. -/
lemma kC_zero (b N : ℕ) (hN : 0 < N) (hm : 0 < mK N) : kC b N 0 = 1 + b ^ (2 * N) := by
  simp [kC, Palprimes.cK, hm, hN]

/-- Every coefficient `c_k`, `1 ≤ k ≤ m`, is a multiple of `b`. -/
lemma kC_dvd (b N k : ℕ) (hN : 0 < N) (hk : 1 ≤ k) (hkm : k ≤ mK N) : b ∣ kC b N k := by
  unfold kC
  split_ifs with h
  · unfold Palprimes.cK
    split_ifs with h2
    · exact dvd_add (dvd_pow_self b (by omega)) (dvd_pow_self b (by omega))
    · exact dvd_pow_self b (by omega)
  · exact dvd_pow_self b (by omega)

/-- Arithmetic: `x (1 + P) + S = 1` is impossible when `b ∣ S`, `b ≥ 3`, `P ≥ 1`. -/
lemma key_arith (b P x S : ℕ) (hb : 3 ≤ b) (hP : 1 ≤ P) (hS : b ∣ S) : x * (1 + P) + S ≠ 1 := by
  intro h
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx
    simp only [zero_mul, zero_add] at h
    subst h
    have := Nat.le_of_dvd (by norm_num) hS
    omega
  · nlinarith

/-- The value of a digit vector of the law `aK` is never `1`. -/
lemma dval_ne_one (b N : ℕ) (hb : 3 ≤ b) (hN : 0 < N) (hm : 0 < mK N) (t : Fin (mK N + 1) → ℕ) :
    dval (mK N + 1) (kC b N) t ≠ 1 := by
  unfold dval
  rw [Fin.sum_univ_succ]
  have hS : b ∣ ∑ i : Fin (mK N), t i.succ * kC b N (i.succ : ℕ) := by
    apply Finset.dvd_sum
    intro i _
    apply Dvd.dvd.mul_left
    apply kC_dvd b N _ hN
    · rw [Fin.val_succ]; omega
    · have := i.isLt
      rw [Fin.val_succ]; omega
  have h0 : kC b N ((0 : Fin (mK N + 1)) : ℕ) = 1 + b ^ (2 * N) := by
    rw [Fin.val_zero]; exact kC_zero b N hN hm
  rw [h0]
  have hP : 1 ≤ b ^ (2 * N) := Nat.one_le_pow _ _ (by omega)
  exact key_arith b (b ^ (2 * N)) (t 0) _ hb hP hS

end KappaP.K02

open Finset KappaP in
theorem KappaP.itemK02 : KappaP.ItemK02 := by
  unfold KappaP.ItemK02
  intro hD02 hD04 hK01 b g hb hg
  unfold KappaP.FamLaw
  refine ⟨2, fun N hN => ⟨?_, ?_⟩⟩
  · have hN1 : 0 < N := by omega
    have h1 : ∀ t ∈ dbox (mK N + 1) (kB b N), dval (mK N + 1) (kC b N) t < b ^ (2 * N + 1) :=
      hK01 b N hb
    have h2 : ∀ i < mK N + 1, IsDigitWeight (kB b N i) (kG b g N i) := by
      intro i hi
      by_cases hi' : i < mK N
      · simpa [kB, kG, hi'] using hg
      · have hW : 1 ≤ WK b N := by
          unfold WK
          exact Nat.one_le_pow _ _ (by omega)
        simpa [kB, kG, hi'] using (hD04 (WK b N) hW).2.2.1
    exact hD02 (mK N + 1) (b ^ (2 * N + 1)) (kB b N) (kC b N) (kG b g N) h1 h2
  · have hN1 : 0 < N := by omega
    have hm : 0 < mK N := by
      unfold mK
      omega
    unfold aK dlaw
    apply Finset.sum_eq_zero
    intro t _
    rw [ite_eq_right (KappaP.K02.dval_ne_one b N hb hN1 hm t)]
