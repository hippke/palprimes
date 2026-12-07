import B2Cons.Statements

open Finset

namespace B2Cons.P02

lemma Gg_norm_pow (t : ℝ) :
    ‖Omega3.Gg 2 (fun _ => (1 / 2 : ℝ)) t‖ ^ 4 = Palprimes.psiB 2 t ^ 2 := by
  have hG : Omega3.Gg 2 (fun _ => (1 / 2 : ℝ)) t
      = ((1 / 2 : ℝ) : ℂ) * ∑ d ∈ range 2, Palprimes.ee ((d : ℝ) * t) := by
    unfold Omega3.Gg
    rw [Finset.mul_sum]
  rw [hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  unfold Palprimes.psiB Palprimes.phiB
  norm_num
  ring

lemma gJ_pow (n : ℕ) (J : Finset ℕ) (α : ℝ) :
    ‖Omega3.gJ 2 (fun _ => (1 / 2 : ℝ)) n J α‖ ^ 4 = Palprimes.piK 2 n J α ^ 2 := by
  unfold Omega3.gJ Palprimes.piK
  rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro k _
  exact Gg_norm_pow _

end B2Cons.P02

theorem B2Cons.itemP02 : B2Cons.ItemP02 := by
  intro hQ03 n j p β hj hjn hp hp2 hbig
  have hQ : Omega3.SqParsevalStmt := hQ03
  have hnd : ¬ p ∣ 2 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hbig' : 2 * 2 ^ (2 * j + 1) ≤ p ^ 2 := by
    rw [show (2 : ℕ) * 2 ^ (2 * j + 1) = 2 ^ (2 * j + 2) by ring]
    exact hbig
  have hpars := hQ 2 (fun _ => (1 / 2 : ℝ)) n j p β le_rfl hj hjn hp hnd hbig'
  have hmw : Omega3.mw4 2 (fun _ => (1 / 2 : ℝ)) = 3 / 8 := by
    norm_num [Omega3.mw4, Finset.sum_range_succ]
  calc ∑ h ∈ range (p ^ 2), Palprimes.piK 2 n (Ico (n - j) n) ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ) + β) ^ 2
      = ∑ h ∈ range (p ^ 2),
          ‖Omega3.gJ 2 (fun _ => (1 / 2 : ℝ)) n (Ico (n - j) n) ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ) + β)‖ ^ 4 :=
        Finset.sum_congr rfl (fun x _ => (B2Cons.P02.gJ_pow _ _ _).symm)
    _ = (p : ℝ) ^ 2 * Omega3.mw4 2 (fun _ => (1 / 2 : ℝ)) ^ j := hpars
    _ = (p : ℝ) ^ 2 * (3 / 8 : ℝ) ^ j := by rw [hmw]
