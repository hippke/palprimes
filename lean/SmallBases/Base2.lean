import B2Cons.Final

/-!
# Base 2: the level of distribution 0.314 and what follows from it

`Ω ≤ 3` for infinitely many palindromes is open in base 2. Proved here, from the libraries `B2Level` (the level) and `B2Cons`
(the consequences):

* `level_base2`, `level_elementary_base2`: level of distribution `157/500 = 0.314` of the binary palindromes coprime to 6;
* `squares_base2`: squares of primes up to `x^0.314`;
* `infinite_palindromes_dichotomy_base2`: `Ω ≤ 3`, or four prime factors of a restricted shape;
* `infinite_palindromes_dichotomy_large_factors_base2`: the same with another shape and all prime factors above `n^0.0785`;
* `infinite_palindromes_Omega_le_four_large_factors_base2`: `Ω ≤ 4` with all prime factors above `n^(1/8)`;
* `infinite_almost_palindromes_Omega_le_three_base2`, `near_palindromes_Omega_le_three_base2`: `Ω ≤ 3` for integers that
  are palindromes except for the lowest 2 % of their bits, and close to a positive proportion of the palindromes.

Here the palindromes are counted with equal weights. In the counting forms they have `2N + 1` binary digits and are coprime to
6 (every binary palindrome with an even number of digits is divisible by 3), and `x = 2^(2N+1)`. The constants `c`, `δ`, `η`,
`N₀` are not explicit. `Nat.IsAtMostAlmostPrime k n` is `n ≠ 0 ∧ Ω n ≤ k`, `Nat.IsAlmostPrime k n` is `n ≠ 0 ∧ Ω n = k`.
-/

open Finset

set_option linter.style.longLine false

namespace SmallBases

/-- `B2Level.palSet` is the set `Π*` of Palprimes (coprime to `2³ - 2 = 6`). -/
theorem palSet_eq_piStar_base2 (N : ℕ) : B2Level.palSet N = Palprimes.piStar 2 N := rfl

/-! ## Level of distribution and squares of primes -/

/-- **Level of distribution, base 2**: the binary palindromes with `2N + 1` digits coprime to 6 have level of distribution
`157/500 = 0.314` with weights `3^ω` and saving `log³ x`, over all moduli coprime to 6. The statement is that of
`Palprimes.MT.level_piStar_theta` (level 0.2608 in every base) at `b = 2`, where `Palprimes.bigB 2 = 6`. -/
theorem level_base2 :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∑ q ∈ (Icc 1 ⌊((2 : ℝ) ^ (2 * N + 1)) ^ (157 / 500 : ℝ)⌋₊).filter (fun q => Nat.Coprime q (Palprimes.bigB 2)),
          (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors q) *
            |(Palprimes.countDvd (Palprimes.piStar 2 N) q : ℝ) - (#(Palprimes.piStar 2 N) : ℝ) / q|
        ≤ (#(Palprimes.piStar 2 N) : ℝ) / (Real.log ((2 : ℝ) ^ (2 * N + 1))) ^ 3 := by
  obtain ⟨N₀, h⟩ := B2Level.main_level
  refine ⟨N₀, fun N hN => ?_⟩
  have h := h N hN
  rw [Nat.cast_ofNat] at h
  exact h

/-- **Level of distribution, base 2, in elementary terms**, for every `θ ≤ 157/500`. -/
theorem level_elementary_base2 (θ : ℝ) (hθ : θ ≤ 157 / 500) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ,
      S = (Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
        (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6) →
      ∑ q ∈ (Icc 1 ⌊((2 : ℝ) ^ (2 * N + 1)) ^ θ⌋₊).filter (fun q => Nat.Coprime q 6),
          (3 : ℝ) ^ q.primeFactors.card * |((S.filter fun n => q ∣ n).card : ℝ) - (S.card : ℝ) / q|
        ≤ (S.card : ℝ) / Real.log ((2 : ℝ) ^ (2 * N + 1)) ^ 3 := by
  obtain ⟨N₀, h⟩ := B2Level.main_elem θ hθ
  refine ⟨N₀, fun N hN S hS => ?_⟩
  subst hS
  exact h N hN

/-- **Squares of primes, base 2**: for every `c₀ > 0` there is `η > 0` such that, for large `N`,
`∑_{x^c₀ < p ≤ x^0.314} #{n : p² ∣ n} ≤ 2^N x^(-η)`, `n` over the binary palindromes with `2N + 1` digits coprime to 6. -/
theorem squares_base2 (c₀ : ℝ) (h0 : 0 < c₀) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∑ p ∈ (Icc 1 ⌊((2 : ℝ) ^ (2 * N + 1)) ^ (157 / 500 : ℝ)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ ((2 : ℝ) ^ (2 * N + 1)) ^ c₀ < (p : ℝ)),
        ((((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter fun n => p ^ 2 ∣ n).card : ℝ)
        ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ (2 * N + 1)) ^ (-η) :=
  B2Cons.main_squares c₀ h0

/-! ## At most three prime factors, or four of a restricted shape -/

open Classical in
/-- **The divisor form** behind the dichotomy: at least `c 2^N / N` binary palindromes with `2N + 1` digits coprime to 6 have
every divisor `d > 1` larger than `x^(0.314 (83 Ω(d) - 82)/85)`. -/
theorem many_palindromes_divisors_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ N / N ≤
        (Finset.card (((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter
          (fun n => ∀ d : ℕ, d ∣ n → 1 < d →
            ((2 : ℝ) ^ (2 * N + 1)) ^ (157 / 500 * ((83 * (ArithmeticFunction.cardFactors d : ℝ) - 82) / 85)) < (d : ℝ))) : ℝ) :=
  B2Cons.main_divisors

/-- **Dichotomy, base 2.** Infinitely many binary palindromes `n` have at most three prime factors, or have exactly four
(counted with multiplicity), where every prime factor is below `n^(48/125) = n^0.384` and the product of any two of them is
above `n^(31/100)`. (The theorem does not say which alternative occurs infinitely often.) -/
theorem infinite_palindromes_dichotomy_base2 :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧
      (Nat.IsAtMostAlmostPrime 3 n ∨
        (Nat.IsAlmostPrime 4 n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) < (n : ℝ) ^ ((48 : ℝ) / 125)) ∧
          ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 2 d → (n : ℝ) ^ ((31 : ℝ) / 100) < (d : ℝ)))}.Infinite :=
  B2Cons.main_dichotomy

open Classical in
/-- **Dichotomy, base 2, counting form.** At least `c 2^N / N` of the binary palindromes with `2N + 1` digits coprime to 6 are
as in `infinite_palindromes_dichotomy_base2` and have every prime factor `> x^(1/300)`. -/
theorem many_palindromes_dichotomy_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ N / N ≤
        (Finset.card (((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter
          (fun n => (Nat.IsAtMostAlmostPrime 3 n ∨
              (Nat.IsAlmostPrime 4 n ∧ (∀ p ∈ n.primeFactors, (p : ℝ) < (n : ℝ) ^ ((48 : ℝ) / 125)) ∧
                ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 2 d → (n : ℝ) ^ ((31 : ℝ) / 100) < (d : ℝ))) ∧
            ∀ p ∈ n.primeFactors, ((2 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 300) < (p : ℝ))) : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := B2Cons.main_dichotomy_count
  refine ⟨c, hc, N₀, fun N hN => (h N hN).trans_eq ?_⟩
  -- the two sides differ in the decidability instance of the filter only
  unfold B2Level.palSet B2Level.xN B2Cons.Dich
  congr!

/-- **Second dichotomy, base 2: large least prime factor.** Infinitely many binary palindromes `n` have every prime factor
above `n^(157/2000) = n^0.0785`, and at most three prime factors, or exactly four, where among any three of them (with
multiplicity) one is above `n^(7/25) = n^0.28`. -/
theorem infinite_palindromes_dichotomy_large_factors_base2 :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧
      (∀ p ∈ n.primeFactors, (n : ℝ) ^ ((157 : ℝ) / 2000) < (p : ℝ)) ∧
      (Nat.IsAtMostAlmostPrime 3 n ∨
        (Nat.IsAlmostPrime 4 n ∧ ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 3 d →
          ∃ p ∈ d.primeFactors, (n : ℝ) ^ ((7 : ℝ) / 25) < (p : ℝ)))}.Infinite :=
  B2Cons.main_dichotomy2

open Classical in
/-- **Second dichotomy, base 2, counting form.** At least `c 2^N / N` of the binary palindromes with `2N + 1` digits coprime to
6 have every prime factor `≥ x^0.0785` and the shape of `infinite_palindromes_dichotomy_large_factors_base2`. -/
theorem many_palindromes_dichotomy_large_factors_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ N / N ≤
        (Finset.card (((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter
          (fun n => (Nat.IsAtMostAlmostPrime 3 n ∨
              (Nat.IsAlmostPrime 4 n ∧ ∀ d : ℕ, d ∣ n → Nat.IsAlmostPrime 3 d →
                ∃ p ∈ d.primeFactors, (n : ℝ) ^ ((7 : ℝ) / 25) < (p : ℝ))) ∧
            ∀ p ∈ n.primeFactors, ((2 : ℝ) ^ (2 * N + 1)) ^ ((157 : ℝ) / 2000) ≤ (p : ℝ))) : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := B2Cons.main_dichotomy2_count
  refine ⟨c, hc, N₀, fun N hN => (h N hN).trans_eq ?_⟩
  -- the two sides differ in the decidability instance of the filter only
  unfold B2Level.palSet B2Level.xN B2Cons.Dich2
  congr!

/-! ## At most four prime factors, all large -/

/-- **`Ω ≤ 4` with large prime factors, base 2.** Infinitely many binary palindromes `n` have at most four prime factors and
every prime factor `> n^(1/8)`. (`Palprimes.MT.infinite_palindromes_Omega_le_four_large_factors`: `n^0.0326`, every base.) -/
theorem infinite_palindromes_Omega_le_four_large_factors_base2 :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.IsAtMostAlmostPrime 4 n ∧
      ∀ p ∈ n.primeFactors, (n : ℝ) ^ ((1 : ℝ) / 8) < (p : ℝ)}.Infinite :=
  B2Cons.main_omega4

open Classical in
/-- **`Ω ≤ 4` with large prime factors, base 2, counting form.** At least `c 2^N / N` of the binary palindromes with `2N + 1`
digits coprime to 6 have `Ω ≤ 4` and every prime factor `≥ x^(1/8)`. -/
theorem many_palindromes_Omega_le_four_large_factors_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ N / N ≤
        (Finset.card (((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter
          (fun n => (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ Nat.Coprime n 6)).filter
          (fun n => Nat.IsAtMostAlmostPrime 4 n ∧
            ∀ p ∈ n.primeFactors, ((2 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 8) ≤ (p : ℝ))) : ℝ) :=
  B2Cons.main_omega4_count

/-! ## At most three prime factors, almost a palindrome -/

/-- **Almost-palindromes, base 2.** Infinitely many `n` with at most three prime factors agree with a binary palindrome `m`
except possibly in their lowest `⌊L/50⌋` bits, `L` the number of binary digits of `n` (dividing by `2^f` deletes the lowest `f`
bits). The same digit by digit, with `m` of the same length:
`infinite_almost_palindromes_Omega_le_three_digits_base2`. -/
theorem infinite_almost_palindromes_Omega_le_three_base2 :
    {n : ℕ | Nat.IsAtMostAlmostPrime 3 n ∧ ∃ m : ℕ, (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
      n / 2 ^ ((Nat.digits 2 n).length / 50) = m / 2 ^ ((Nat.digits 2 n).length / 50)}.Infinite :=
  B2Cons.main_almost

/-- If `n` and `m` agree above the lowest `f` bits and `n` has more than `f` bits, they have the same length. -/
private theorem length_digits_eq {n m f : ℕ} (hf : f < (Nat.digits 2 n).length) (h : n / 2 ^ f = m / 2 ^ f) :
    (Nat.digits 2 m).length = (Nat.digits 2 n).length := by
  have key : ∀ k, f ≤ k → (n < 2 ^ k ↔ m < 2 ^ k) := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, mul_comm, ← Nat.div_lt_iff_lt_mul (by positivity), ← Nat.div_lt_iff_lt_mul (by positivity), h]
  have hiff : ∀ a k : ℕ, (Nat.digits 2 a).length ≤ k ↔ a < 2 ^ k := fun a k =>
    Nat.digits_length_le_iff (by norm_num) a
  have hnm : ∀ k, f ≤ k → ((Nat.digits 2 n).length ≤ k ↔ (Nat.digits 2 m).length ≤ k) := fun k hk => by
    rw [hiff, hiff, key k hk]
  have h1 := (hnm _ hf.le).1 le_rfl
  have h2 := hnm ((Nat.digits 2 n).length - 1) (by omega)
  omega

/-- **Almost-palindromes, base 2, digit by digit.** For infinitely many `n` with at most three prime factors there is a binary
palindrome `m` with the same number `L` of binary digits whose digits at the positions `i ≥ ⌊L/50⌋` (position 0 is the lowest)
are those of `n`. -/
theorem infinite_almost_palindromes_Omega_le_three_digits_base2 :
    {n : ℕ | Nat.IsAtMostAlmostPrime 3 n ∧ ∃ m : ℕ, (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
      (Nat.digits 2 m).length = (Nat.digits 2 n).length ∧
      ∀ i, (Nat.digits 2 n).length / 50 ≤ i → (Nat.digits 2 n).getD i 0 = (Nat.digits 2 m).getD i 0}.Infinite := by
  refine infinite_almost_palindromes_Omega_le_three_base2.mono ?_
  rintro n ⟨h3, m, hm, h⟩
  have hL : 0 < (Nat.digits 2 n).length := List.length_pos_iff.2 (Nat.digits_ne_nil_iff_ne_zero.2 h3.1)
  refine ⟨h3, m, hm, length_digits_eq (by omega) h, fun i hi => ?_⟩
  rw [Nat.getD_digits n i le_rfl, Nat.getD_digits m i le_rfl]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
  rw [hj, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

open Classical in
/-- **Almost-palindromes, base 2, counting form.** With `f = ⌊(2N+1)/50⌋`: at least `c 2^(N+f) / N` integers `n` with `2N + 1`
binary digits have `Ω ≤ 3`, every prime factor `> x^(1/250)`, and agree with a binary palindrome except possibly in their lowest
`f` bits. -/
theorem many_almost_palindromes_Omega_le_three_base2 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ (N + (2 * N + 1) / 50) / N ≤
        (Finset.card ((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter (fun n => Nat.IsAtMostAlmostPrime 3 n ∧
          (∀ p ∈ n.primeFactors, ((2 : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 250) < (p : ℝ)) ∧
          ∃ m : ℕ, (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
            n / 2 ^ ((2 * N + 1) / 50) = m / 2 ^ ((2 * N + 1) / 50))) : ℝ) :=
  B2Cons.main_almost_count

open Classical in
/-- **`Ω ≤ 3` next to a palindrome, base 2.** At least `δ 2^N` of the `2^N` binary palindromes `m` with `2N + 1` digits have an
`n` with at most three prime factors and `|n - m| < 2 m^(1/50)`, for every `N ≥ N₀`. -/
theorem near_palindromes_Omega_le_three_base2 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      δ * (2 : ℝ) ^ N ≤
        (Finset.card ((Ico (2 ^ (2 * N)) (2 ^ (2 * N + 1))).filter (fun m => (Nat.digits 2 m).reverse = Nat.digits 2 m ∧
          ∃ n : ℕ, Nat.IsAtMostAlmostPrime 3 n ∧ |(n : ℝ) - m| < 2 * (m : ℝ) ^ ((1 : ℝ) / 50))) : ℝ) :=
  B2Cons.main_near

end SmallBases
