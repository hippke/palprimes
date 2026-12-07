import SmallBases.Final
/-! Non-triviality and meaning tests for `SmallBases/Audit/Challenge.lean` (audit copy only). -/
open Filter

/-- `Nat.IsAtMostAlmostPrime 3 n` is `n ≠ 0 ∧ Ω n ≤ 3`, and `Ω` is the length of the list of prime factors. -/
theorem t_unfold (n : ℕ) : Nat.IsAtMostAlmostPrime 3 n ↔ n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 3 := Iff.rfl
theorem t_omega (n : ℕ) : ArithmeticFunction.cardFactors n = n.primeFactorsList.length := rfl
/-- The predicate of Palprimes is the one of the challenge. -/
theorem t_pal (b n : ℕ) : Palprimes.IsPalindrome b n ↔ (Nat.digits b n).reverse = Nat.digits b n := Iff.rfl

theorem omega_of_list {n : ℕ} {l : List ℕ} (h : l.prod = n) (hp : ∀ p ∈ l, p.Prime) :
    ArithmeticFunction.cardFactors n = l.length := by
  rw [t_omega]; exact ((Nat.primeFactorsList_unique h hp).length_eq).symm

def S (b : ℕ) : Set ℕ := {n : ℕ | (Nat.digits b n).reverse = Nat.digits b n ∧ Nat.IsAtMostAlmostPrime 3 n}

/-- Palindromes that fail `Ω ≤ 3`; `Ω` counts multiplicity (16 = 2⁴ has one distinct prime factor). -/
theorem t_out3 : (Nat.digits 3 16).reverse = Nat.digits 3 16 ∧ 16 ∉ S 3 := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := omega_of_list (n := 16) (l := [2, 2, 2, 2]) (by norm_num) (by norm_num)
  have h2 := h.2.2
  simp at this; omega
theorem t_out4 : (Nat.digits 4 150).reverse = Nat.digits 4 150 ∧ 150 ∉ S 4 := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := omega_of_list (n := 150) (l := [2, 3, 5, 5]) (by norm_num) (by norm_num)
  have h2 := h.2.2
  simp at this; omega
/-- Primes that fail the palindrome condition (trailing zeros are not padded); 0 is excluded by `n ≠ 0`. -/
theorem t_nonpal : 3 ∉ S 3 ∧ 5 ∉ S 3 ∧ 7 ∉ S 4 ∧ 0 ∉ S 3 ∧ 0 ∉ S 4 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => h.2.1 rfl, fun h => h.2.1 rfl⟩ <;>
  · have := h.1
    norm_num at this
/-- Members with `Ω` = 1, 2, 3. -/
theorem t_in3 : 13 ∈ S 3 ∧ 4 ∈ S 3 ∧ 8 ∈ S 3 := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩⟩
  · rw [omega_of_list (l := [13]) (by norm_num) (by norm_num)]; simp
  · rw [omega_of_list (l := [2, 2]) (by norm_num) (by norm_num)]; simp
  · rw [omega_of_list (l := [2, 2, 2]) (by norm_num) (by norm_num)]; simp
theorem t_in4 : 17 ∈ S 4 ∧ 25 ∈ S 4 ∧ 42 ∈ S 4 := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩⟩
  · rw [omega_of_list (l := [17]) (by norm_num) (by norm_num)]; simp
  · rw [omega_of_list (l := [5, 5]) (by norm_num) (by norm_num)]; simp
  · rw [omega_of_list (l := [2, 3, 7]) (by norm_num) (by norm_num)]; simp

/-- The sets of the counting forms at `N = 1`: the 3-digit palindromes coprime to 6 (60). -/
theorem t_set3 : (Finset.Ico (3 ^ (2 * 1)) (3 ^ (2 * 1 + 1))).filter
    (fun n => (Nat.digits 3 n).reverse = Nat.digits 3 n ∧ Nat.Coprime n 6) = {13, 23} := by decide +kernel
theorem t_set4 : (Finset.Ico (4 ^ (2 * 1)) (4 ^ (2 * 1 + 1))).filter
    (fun n => (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.Coprime n 60) = {17, 29, 59} := by decide +kernel
/-- `b ^ 3 - b` is not truncated. -/
theorem t_sub (b : ℕ) : ((b ^ 3 - b : ℕ) : ℤ) = (b : ℤ) ^ 3 - b := by
  rw [Nat.cast_sub (Nat.le_self_pow (by norm_num) b)]; push_cast; rfl

/-- The lower bounds of the counting forms tend to infinity. -/
theorem t_grow {c r : ℝ} (hc : 0 < c) (hr : 1 < r) : Tendsto (fun N : ℕ => c * r ^ N / N) atTop atTop := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ 1 / r ^ N) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨h, (eventually_gt_atTop 0).mono fun N hN => by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      have : (0 : ℝ) < r ^ N := by positivity
      simp only [Set.mem_Ioi]; positivity⟩
  have h3 := (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hc
  refine h3.congr fun N => ?_
  simp only [Function.comp, pow_one, inv_div]; ring

#print axioms t_out3
#print axioms t_out4
#print axioms t_nonpal
#print axioms t_in3
#print axioms t_in4
#print axioms t_set3
#print axioms t_set4
#print axioms t_sub
#print axioms t_grow
