import SmallBases.Final
/-! Non-triviality and meaning tests for the base-2 entries of `SmallBases/Audit/Challenge.lean` (audit copy only). -/
open Filter Finset

/-! ## The sets of the challenge, copied -/
def Pal (n : ℕ) : Prop := (Nat.digits 2 n).reverse = Nat.digits 2 n
instance : DecidablePred Pal := fun n => by unfold Pal; infer_instance
def SD : Set ℕ := {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧
      (Nat.IsAtMostAlmostPrime 3 n ∨
        (Nat.IsAlmostPrime 4 n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) < (n : ℝ) ^ ((48 : ℝ) / 125)) ∧
          ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 2 d → (n : ℝ) ^ ((31 : ℝ) / 100) < (d : ℝ)))}
def SE : Set ℕ := {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧
      (∀ p ∈ n.primeFactors, (n : ℝ) ^ ((157 : ℝ) / 2000) < (p : ℝ)) ∧
      (Nat.IsAtMostAlmostPrime 3 n ∨
        (Nat.IsAlmostPrime 4 n ∧ ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 3 d →
          ∃ p ∈ d.primeFactors, (n : ℝ) ^ ((7 : ℝ) / 25) < (p : ℝ)))}
def S4 : Set ℕ := {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.IsAtMostAlmostPrime 4 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 8) < (p : ℝ)}
def SA : Set ℕ := {n : ℕ | Nat.IsAtMostAlmostPrime 3 n ∧ ∃ m : ℕ, (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
      n / 2 ^ ((Nat.digits 2 n).length / 50) = m / 2 ^ ((Nat.digits 2 n).length / 50)}
/-- The copies are the sets of the theorems. -/
theorem t_copies : SD.Infinite ∧ SE.Infinite ∧ S4.Infinite ∧ SA.Infinite :=
  ⟨SmallBases.infinite_palindromes_dichotomy_base2, SmallBases.infinite_palindromes_dichotomy_large_factors_base2,
   SmallBases.infinite_palindromes_Omega_le_four_large_factors_base2, SmallBases.infinite_almost_palindromes_Omega_le_three_base2⟩

/-! ## Unfolding -/
theorem t_atmost (k n : ℕ) : Nat.IsAtMostAlmostPrime k n ↔ n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ k := Iff.rfl
theorem t_exact (k n : ℕ) : Nat.IsAlmostPrime k n ↔ n ≠ 0 ∧ ArithmeticFunction.cardFactors n = k := Iff.rfl
theorem t_omega (n : ℕ) : ArithmeticFunction.cardFactors n = n.primeFactorsList.length := rfl
/-- Ω counts multiplicity. -/
theorem t_mult : ArithmeticFunction.cardFactors 27 = 3 ∧ (27 : ℕ).primeFactors.card = 1 := by decide +kernel

/-- Comparison of powers with integers. -/
theorem lt_rp (p n a b : ℕ) (hb : b ≠ 0) : (p : ℝ) < (n : ℝ) ^ ((a : ℝ) / b) ↔ p ^ b < n ^ a := by
  have h : ((n : ℝ) ^ ((a : ℝ) / b)) ^ b = (n : ℝ) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ (by exact_mod_cast hb), Real.rpow_natCast]
  rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) hb, h]; exact_mod_cast Iff.rfl
theorem rp_lt (p n a b : ℕ) (hb : b ≠ 0) : (n : ℝ) ^ ((a : ℝ) / b) < (p : ℝ) ↔ n ^ a < p ^ b := by
  have h : ((n : ℝ) ^ ((a : ℝ) / b)) ^ b = (n : ℝ) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ (by exact_mod_cast hb), Real.rpow_natCast]
  rw [← pow_lt_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) hb, h]; exact_mod_cast Iff.rfl

/-- The two dichotomies, the Ω ≤ 4 set, in integers. -/
theorem mem_SD (n : ℕ) : n ∈ SD ↔ Pal n ∧ (Nat.IsAtMostAlmostPrime 3 n ∨ (Nat.IsAlmostPrime 4 n ∧
    (∀ p ∈ n.primeFactors, p ^ 125 < n ^ 48) ∧ ∀ d, d ∣ n → Nat.IsAlmostPrime 2 d → n ^ 31 < d ^ 100)) := by
  have h1 := fun p => lt_rp p n 48 125 (by norm_num)
  have h2 := fun d => rp_lt d n 31 100 (by norm_num)
  push_cast at h1 h2
  simp only [SD, Set.mem_ofPred_eq, h1, h2, Pal]
theorem mem_SE (n : ℕ) : n ∈ SE ↔ Pal n ∧ (∀ p ∈ n.primeFactors, n ^ 157 < p ^ 2000) ∧ (Nat.IsAtMostAlmostPrime 3 n ∨
    (Nat.IsAlmostPrime 4 n ∧ ∀ d, d ∣ n → Nat.IsAlmostPrime 3 d → ∃ p ∈ d.primeFactors, n ^ 7 < p ^ 25)) := by
  have h1 := fun p => rp_lt p n 157 2000 (by norm_num)
  have h2 := fun d => rp_lt d n 7 25 (by norm_num)
  push_cast at h1 h2
  simp only [SE, Set.mem_ofPred_eq, h1, h2, Pal]
theorem mem_S4 (n : ℕ) : n ∈ S4 ↔ Pal n ∧ Nat.IsAtMostAlmostPrime 4 n ∧ ∀ p ∈ n.primeFactors, n < p ^ 8 := by
  have h1 := fun p => rp_lt p n 1 8 (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one] at h1
  simp only [S4, Set.mem_ofPred_eq, h1, Pal]

theorem dvd_ball {n : ℕ} (hn : n ≠ 0) {P : ℕ → Prop} (h : ∀ d ∈ n.divisors, P d) : ∀ d, d ∣ n → P d :=
  fun d hd => h d (Nat.mem_divisors.2 ⟨hd, hn⟩)

/-! ## First dichotomy: members and non-members -/
/-- 189 = 3³·7 (10111101) is in it by the second alternative only. -/
theorem t_SD_in : 189 ∈ SD ∧ ¬ Nat.IsAtMostAlmostPrime 3 189 := by
  refine ⟨(mem_SD _).2 ⟨by decide +kernel, Or.inr ⟨by decide +kernel, by decide +kernel, dvd_ball (by norm_num) (by decide +kernel)⟩⟩,
    by decide +kernel⟩
/-- Palindromes with Ω = 4 outside it: 297 = 3³·11 (a prime factor is too large), 16095 = 3·5·29·37 (3·5 is too small). Ω = 5: 891. -/
theorem t_SD_out : (Pal 297 ∧ Nat.IsAlmostPrime 4 297 ∧ 297 ∉ SD) ∧
    (Pal 16095 ∧ Nat.IsAlmostPrime 4 16095 ∧ (∀ p ∈ (16095 : ℕ).primeFactors, p ^ 125 < 16095 ^ 48) ∧ 16095 ∉ SD) ∧
    (Pal 891 ∧ 891 ∉ SD) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, fun h => ?_⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩, ⟨by decide +kernel, fun h => ?_⟩⟩
  · rcases ((mem_SD _).1 h).2 with h | ⟨-, h, -⟩
    · revert h; decide +kernel
    · have := h 11 (by decide +kernel); norm_num at this
  · rcases ((mem_SD _).1 h).2 with h | ⟨-, -, h⟩
    · revert h; decide +kernel
    · have := h 15 (by norm_num) (by decide +kernel); norm_num at this
  · rcases ((mem_SD _).1 h).2 with h | ⟨h, -⟩ <;> revert h <;> decide +kernel
theorem t_SD_nonpal : 0 ∉ SD ∧ 2 ∉ SD ∧ 11 ∉ SD ∧ 17 ∈ SD := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, (mem_SD _).2 ⟨by decide +kernel, Or.inl (by decide +kernel)⟩⟩
  · rcases h.2 with h | h
    · exact h.1 rfl
    · exact h.1.1 rfl
  · have := ((mem_SD _).1 h).1; revert this; decide +kernel
  · have := ((mem_SD _).1 h).1; revert this; decide +kernel

/-! ## Second dichotomy, Ω ≤ 4 -/
/-- 693 = 3²·7·11 is in it with Ω = 4; 189 = 3³·7 is not (three factors 3, none above n^0.28). -/
theorem t_SE : 693 ∈ SE ∧ Nat.IsAlmostPrime 4 693 ∧ 189 ∉ SE := by
  refine ⟨(mem_SE _).2 ⟨by decide +kernel, by decide +kernel, Or.inr ⟨by decide +kernel, dvd_ball (by norm_num) (by decide +kernel)⟩⟩,
    by decide +kernel, fun h => ?_⟩
  rcases ((mem_SE _).1 h).2.2 with h | ⟨-, h⟩
  · revert h; decide +kernel
  · have := h 27 (by norm_num) (by decide +kernel); revert this; decide +kernel
/-- 693 is in the Ω ≤ 4 set; 16095 = 3·5·29·37 is not: 3⁸ < 16095. -/
theorem t_S4 : 693 ∈ S4 ∧ Nat.IsAtMostAlmostPrime 4 16095 ∧ 16095 ∉ S4 := by
  refine ⟨(mem_S4 _).2 ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, fun h => ?_⟩
  have := ((mem_S4 _).1 h).2.2 3 (by decide +kernel); norm_num at this

/-! ## Almost-palindromes -/
/-- 51 bits, one free bit: 2⁵⁰ agrees with the palindrome 2⁵⁰ + 1; 2⁵⁰ + 4 and 2⁵⁰ + 2 agree with none. -/
theorem t_len : (Nat.digits 2 (2 ^ 50)).length = 51 ∧ (Nat.digits 2 (2 ^ 50 + 2)).length = 51 ∧ (Nat.digits 2 (2 ^ 50 + 4)).length = 51 := by
  decide +kernel
theorem t_AP_in : ∃ m, Pal m ∧ 2 ^ 50 / 2 ^ 1 = m / 2 ^ 1 := ⟨2 ^ 50 + 1, by decide +kernel, by norm_num⟩
theorem t_AP_out : (¬ ∃ m, Pal m ∧ (2 ^ 50 + 2) / 2 ^ 1 = m / 2 ^ 1) ∧ ¬ ∃ m, Pal m ∧ (2 ^ 50 + 4) / 2 ^ 1 = m / 2 ^ 1 := by
  constructor <;> rintro ⟨m, hm, h⟩
  · have : m = 2 ^ 50 + 2 ∨ m = 2 ^ 50 + 3 := by omega
    rcases this with rfl | rfl <;> revert hm <;> decide +kernel
  · have : m = 2 ^ 50 + 4 ∨ m = 2 ^ 50 + 5 := by omega
    rcases this with rfl | rfl <;> revert hm <;> decide +kernel
/-- Below 50 bits no bit is free, so a prime non-palindrome is outside. -/
theorem t_AP_small : 11 ∉ SA := by
  rintro ⟨-, m, hm, h⟩
  have e : (Nat.digits 2 11).length / 50 = 0 := by decide +kernel
  rw [e] at h
  have : m = 11 := by omega
  subst this; revert hm; decide +kernel
/-- Position 0 of `Nat.digits` is the lowest bit: 6 = 110. -/
theorem t_order : Nat.digits 2 6 = [0, 1, 1] := by norm_num

/-! ## Near palindromes -/
/-- The condition can fail: no n with |n − m| < 2 m^(1/50) has Ω ≤ 3 at the palindrome m = 73073. -/
theorem t_near_out : Pal 73073 ∧ ¬ ∃ n : ℕ, Nat.IsAtMostAlmostPrime 3 n ∧ |(n : ℝ) - (73073 : ℕ)| < 2 * ((73073 : ℕ) : ℝ) ^ ((1 : ℝ) / 50) := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨n, hn, h⟩
  have hb : ((73073 : ℕ) : ℝ) ^ ((1 : ℝ) / 50) < 3 / 2 := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (50 : ℕ) ≠ 0), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h3 : |(n : ℝ) - (73073 : ℕ)| < 3 := lt_of_lt_of_le h ((mul_le_mul_of_nonneg_left hb.le (by norm_num)).trans (by norm_num))
  rw [abs_lt] at h3
  obtain ⟨h1, h2⟩ := h3
  have l : 73070 < n := by have : (73070 : ℝ) < n := by push_cast at h1; linarith
                           exact_mod_cast this
  have u : n < 73076 := by have : (n : ℝ) < 73076 := by push_cast at h2; linarith
                           exact_mod_cast this
  interval_cases n <;> revert hn <;> decide +kernel

/-! ## Counting sets and bounds -/
theorem t_count : ∀ N ∈ range 6, ((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter Pal).card = 2 ^ N := by decide +kernel
theorem t_set : (Ico (2 ^ (2 * 2)) (2 ^ (2 * 2 + 1))).filter (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6) = {17, 31} := by
  decide +kernel
/-- Binary palindromes with an even number of digits are divisible by 3 (checked to 10 digits). -/
theorem t_even : ∀ n ∈ range 1024, Pal n → (Nat.digits 2 n).length % 2 = 0 → 3 ∣ n := by decide +kernel
/-- The level sum is not over an empty range: x^0.314 ≥ 5 for N ≥ 4 (x = 512), and q = 5 is coprime to 6. -/
theorem t_level_range : (5 : ℝ) ≤ ((2 : ℝ) ^ (2 * 4 + 1)) ^ (157 / 500 : ℝ) := by
  have := (lt_rp 5 (2 ^ 9) 157 500 (by norm_num)).2 (by decide +kernel)
  push_cast at this; norm_num at this ⊢; exact this.le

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
#print axioms t_copies
#print axioms t_atmost
#print axioms t_exact
#print axioms t_omega
#print axioms t_mult
#print axioms lt_rp
#print axioms rp_lt
#print axioms mem_SD
#print axioms mem_SE
#print axioms mem_S4
#print axioms dvd_ball
#print axioms t_SD_in
#print axioms t_SD_out
#print axioms t_SD_nonpal
#print axioms t_SE
#print axioms t_S4
#print axioms t_len
#print axioms t_AP_in
#print axioms t_AP_out
#print axioms t_AP_small
#print axioms t_order
#print axioms t_near_out
#print axioms t_count
#print axioms t_set
#print axioms t_even
#print axioms t_level_range
#print axioms t_grow
