import B3Level.Statements
import Palprimes.Digits.Palindromes

namespace B3Level.D01
open B3Level B3Block Finset

/-- `24`-coprimality of a natural number, as an odd number not divisible by `3`. -/
lemma coprime24_iff (n : ℕ) : Nat.Coprime n 24 ↔ n % 2 = 1 ∧ ¬ 3 ∣ n := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.coprime_mul_iff_right,
    Nat.coprime_pow_right_iff (by norm_num), Nat.coprime_two_right, Nat.odd_iff,
    Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]

lemma extDig_zero (N : ℕ) (d : Palprimes.DigVec 3 N) :
    Palprimes.extDig d 0 = (d 0 : ℕ) := by
  unfold Palprimes.extDig
  simp

lemma extDig_last (N : ℕ) (d : Palprimes.DigVec 3 N) :
    Palprimes.extDig d N = (d (Fin.last N) : ℕ) := by
  unfold Palprimes.extDig
  rw [dite_eq_left (Nat.lt_succ_self N)]
  rfl

end B3Level.D01

theorem B3Level.itemD01 : B3Level.ItemD01 := by
  intro N d hN
  have hb := Palprimes.palVal_modEq_base 3 N hN d
  have hs := Palprimes.palVal_modEq_sub 3 N d
  unfold Palprimes.tsum1 at hs
  rw [← Finset.mul_sum] at hs
  rw [show Palprimes.bigB 3 = 24 from rfl, B3Level.D01.coprime24_iff]
  rw [B3Level.D01.extDig_zero] at hb
  rw [B3Level.D01.extDig_last] at hs
  generalize (∑ k ∈ Finset.range N, (Palprimes.extDig d k : ℤ)) = S at hs
  have hx : (d 0 : ℕ) < 3 := (d 0).isLt
  have hy : (d (Fin.last N) : ℕ) < 3 := (d (Fin.last N)).isLt
  norm_num at hb hs
  omega
