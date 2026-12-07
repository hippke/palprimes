import B2Cons.Statements
import Palprimes.Sieve.SelbergSum

namespace B2Cons.U01

open Finset

lemma cnt_Ioc (d m n : ℕ) (hmn : m ≤ n) :
    ((Ioc m n).filter (fun x => d ∣ x)).card + m / d = n / d := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hins : Ioc m (n + 1) = insert (n + 1) (Ioc m n) := by
      ext x
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hins, Finset.filter_insert]
    by_cases h : d ∣ n + 1
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), Nat.succ_div, ite_eq_left h]
      omega
    · rw [ite_eq_right h, Nat.succ_div, ite_eq_right h]
      omega

lemma floor_real (u d : ℕ) (hd : 0 < d) :
    ((u / d : ℕ) : ℝ) * d ≤ u ∧ (u : ℝ) < (((u / d : ℕ) : ℝ) + 1) * d := by
  have e1 := Nat.div_add_mod u d
  have e2 := Nat.mod_lt u hd
  have e1R : (d : ℝ) * ((u / d : ℕ) : ℝ) + ((u % d : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast e1
  have e2R : ((u % d : ℕ) : ℝ) < d := by exact_mod_cast e2
  have e3R : (0 : ℝ) ≤ ((u % d : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith

lemma real_aux (u w d q1 q2 e : ℝ) (hd : 1 ≤ d) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (h1 : q1 * d ≤ u + w) (h2 : u + w < (q1 + 1) * d) (h3 : q2 * d ≤ u) (h4 : u < (q2 + 1) * d) :
    |e + q1 - q2 - (w + 1) / d| ≤ 2 := by
  have hd0 : 0 < d := by linarith
  have hA : (w + 1) / d ≤ e + q1 - q2 + 2 := by
    rw [div_le_iff₀ hd0]
    nlinarith [mul_nonneg he0 hd0.le]
  have hB : e + q1 - q2 - 2 ≤ (w + 1) / d := by
    rw [le_div_iff₀ hd0]
    nlinarith [mul_nonneg (sub_nonneg.2 he1) hd0.le]
  rw [abs_le]
  constructor <;> linarith

/-- The number of multiples of `d` in `[a, a + H)` is `H / d` up to an error `2`. -/
lemma count_bound (d a H : ℕ) (hd : 1 ≤ d) :
    |(((Ico a (a + H)).filter (fun x => d ∣ x)).card : ℝ) - (H : ℝ) / d| ≤ 2 := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  have hset : Ico a (a + (H' + 1)) = insert a (Ioc a (a + H')) := by
    ext x
    simp only [mem_Ico, mem_insert, mem_Ioc]
    omega
  have hnot : a ∉ Ioc a (a + H') := by simp
  have hcard : ((Ico a (a + (H' + 1))).filter (fun x => d ∣ x)).card =
      (if d ∣ a then 1 else 0) + ((Ioc a (a + H')).filter (fun x => d ∣ x)).card := by
    rw [hset, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [hnot])]
      omega
    · simp
  have hc := cnt_Ioc d a (a + H') (by omega)
  have hcN : ((Ico a (a + (H' + 1))).filter (fun x => d ∣ x)).card + a / d =
      (if d ∣ a then 1 else 0) + (a + H') / d := by
    rw [hcard]
    omega
  have hcR : (((Ico a (a + (H' + 1))).filter (fun x => d ∣ x)).card : ℝ) + ((a / d : ℕ) : ℝ) =
      (if d ∣ a then (1 : ℝ) else 0) + (((a + H') / d : ℕ) : ℝ) := by
    have : (((Ico a (a + (H' + 1))).filter (fun x => d ∣ x)).card : ℝ) + ((a / d : ℕ) : ℝ) =
        (((if d ∣ a then 1 else 0) + (a + H') / d : ℕ) : ℝ) := by
      rw [← Nat.cast_add]; exact_mod_cast hcN
    rw [this]
    push_cast
    split_ifs <;> simp
  have hd0 : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := floor_real (a + H') d hd0
  obtain ⟨h3, h4⟩ := floor_real a d hd0
  have hreal := real_aux (a : ℝ) (H' : ℝ) (d : ℝ) (((a + H') / d : ℕ) : ℝ) ((a / d : ℕ) : ℝ)
    (if d ∣ a then (1 : ℝ) else 0) hdR (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    (by push_cast at h1; linarith) (by push_cast at h2; linarith) h3 h4
  have hcount : (((Ico a (a + (H' + 1))).filter (fun x => d ∣ x)).card : ℝ) =
      (if d ∣ a then (1 : ℝ) else 0) + (((a + H') / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) := by
    linarith
  rw [hcount]
  push_cast at hreal ⊢
  exact hreal

end B2Cons.U01

open Finset

theorem B2Cons.itemU01 : B2Cons.ItemU01 := by
  classical
  unfold B2Cons.ItemU01
  obtain ⟨Cw, hCw⟩ := Palprimes.three_pow_omega_le_rpow 1 one_pos
  refine ⟨120 + 2 * |Cw|, by positivity, ?_⟩
  intro f a hf
  have hf0 : (0 : ℝ) < f := by exact_mod_cast (by omega : 0 < f)
  rcases lt_or_ge f 100 with hf100 | hf100
  · -- small f: the set has at most 2^f elements
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := Ico a (a + 2 ^ f)) ?_)) ?_
    · exact Finset.filter_subset _ _
    · have hc : (Ico a (a + 2 ^ f)).card = 2 ^ f := by simp
      rw [hc]
      rw [le_div_iff₀ hf0]
      have hf100' : (f : ℝ) ≤ 120 + 2 * |Cw| := by
        have : (f : ℝ) < 100 := by exact_mod_cast hf100
        have := abs_nonneg Cw
        linarith
      have h2 : (0 : ℝ) ≤ 2 ^ f := by positivity
      have := mul_le_mul_of_nonneg_left hf100' h2
      push_cast
      nlinarith
  · -- main case f ≥ 100
    have hf100R : (100 : ℝ) ≤ f := by exact_mod_cast hf100
    set y : ℝ := (2 : ℝ) ^ ((f : ℝ) / 5) with hy_def
    have hy0 : 0 < y := by positivity
    have hy1 : 1 ≤ y := Real.one_le_rpow (by norm_num) (by positivity)
    have hX : (2 : ℝ) ^ f = y ^ 5 := by
      rw [hy_def, ← Real.rpow_natCast ((2 : ℝ) ^ ((f : ℝ) / 5)) 5,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    -- f ≤ y^2
    have hfy : (f : ℝ) ≤ y ^ 2 := by
      have hj : (f / 5 : ℕ) ≥ 2 := by omega
      have hpow : ∀ j : ℕ, 2 ≤ j → 5 * j + 5 ≤ 4 ^ j := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => norm_num
        | succ j hj ih => rw [pow_succ]; omega
      have h4 := hpow (f / 5) (by omega)
      have hyj : (2 : ℝ) ^ (f / 5) ≤ y := by
        rw [hy_def, ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : ((f / 5 : ℕ) : ℝ) * 5 ≤ (f : ℝ) := by
          have : (f / 5) * 5 ≤ f := Nat.div_mul_le_self f 5
          exact_mod_cast this
        linarith
      have hsq : ((4 : ℝ) ^ (f / 5)) ≤ y ^ 2 := by
        have : ((4 : ℝ) ^ (f / 5)) = ((2 : ℝ) ^ (f / 5)) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this]
        exact pow_le_pow_left₀ (by positivity) hyj 2
      have h4R : (5 : ℝ) * ((f / 5 : ℕ) : ℝ) + 5 ≤ (4 : ℝ) ^ (f / 5) := by exact_mod_cast h4
      have hfl : (f : ℝ) < 5 * ((f / 5 : ℕ) : ℝ) + 5 := by
        have : f < 5 * (f / 5) + 5 := by omega
        exact_mod_cast this
      linarith
    -- the sieve: primes up to y
    set Pset : Finset ℕ := (Icc 1 ⌊y⌋₊).filter Nat.Prime with hPset
    have memP : ∀ p : ℕ, p ∈ Pset ↔ p.Prime ∧ 1 ≤ p ∧ (p : ℝ) ≤ y := by
      intro p
      simp only [hPset, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hy0.le]
      tauto
    have hP : ∀ p ∈ Pset, p.Prime := fun p hp => ((memP p).1 hp).1
    -- K = 2^(f/10)
    have hKy : (((2 ^ (f / 10) : ℕ)) : ℝ) ^ 2 ≤ y := by
      have e1 : (((2 ^ (f / 10) : ℕ)) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (f / 10)) := by
        push_cast; rw [← pow_mul, mul_comm]
      rw [e1, hy_def, show (2 : ℝ) ^ (2 * (f / 10)) = (2 : ℝ) ^ ((2 * (f / 10) : ℕ) : ℝ) by
        rw [Real.rpow_natCast]]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : ((2 * (f / 10) : ℕ) : ℝ) * 5 ≤ (f : ℝ) := by
        have : (2 * (f / 10)) * 5 ≤ f := by omega
        exact_mod_cast this
      linarith
    have hK1 : (1 : ℝ) ≤ ((2 ^ (f / 10) : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ (f / 10) := Nat.one_le_two_pow
      exact_mod_cast this
    have hKy' : ((2 ^ (f / 10) : ℕ) : ℝ) ≤ y := by nlinarith
    -- the denominator of the sieve is at least f/20
    have hfac : ∀ n ∈ Icc 1 (2 ^ (f / 10)), n ∈ Nat.factoredNumbers Pset := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      show n ≠ 0 ∧ ∀ p ∈ n.primeFactorsList, p ∈ Pset
      refine ⟨by omega, fun p hp => ?_⟩
      have hpp := Nat.prime_of_mem_primeFactorsList hp
      have hpn := Nat.le_of_mem_primeFactorsList hp
      rw [memP]
      refine ⟨hpp, hpp.one_lt.le, ?_⟩
      have : ((p : ℕ) : ℝ) ≤ ((2 ^ (f / 10) : ℕ) : ℝ) := by exact_mod_cast (le_trans hpn hn.2)
      linarith
    have hD : (f : ℝ) / 20 ≤ ∑ l ∈ (∏ p ∈ Pset, p).divisors with (((l : ℕ) : ℝ) ^ 2 ≤ y),
        (1 : ℝ) / (Nat.totient l) := by
      have h1 := Palprimes.factored_le_selbergS Pset hP (2 ^ (f / 10)) y hKy
      rw [Finset.filter_true_of_mem hfac] at h1
      have hharm : ((harmonic (2 ^ (f / 10)) : ℚ) : ℝ) =
          ∑ n ∈ Icc (1 : ℕ) (2 ^ (f / 10)), (1 : ℝ) / (n : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        simp [one_div]
      have hlog := log_add_one_le_harmonic (2 ^ (f / 10))
      rw [hharm] at hlog
      have hlogK : Real.log ((2 ^ (f / 10) : ℕ) : ℝ) ≤ Real.log (((2 ^ (f / 10) + 1 : ℕ)) : ℝ) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      have hlogK' : Real.log ((2 ^ (f / 10) : ℕ) : ℝ) = ((f / 10 : ℕ) : ℝ) * Real.log 2 := by
        push_cast
        rw [Real.log_pow]
      have hL2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hj : (f : ℝ) - 9 ≤ 10 * ((f / 10 : ℕ) : ℝ) := by
        have : f ≤ 10 * (f / 10) + 9 := by omega
        have : (f : ℝ) ≤ 10 * ((f / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast this
        linarith
      have hj0 : (0 : ℝ) ≤ ((f / 10 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hjl : 0.6931471803 * ((f / 10 : ℕ) : ℝ) ≤ Real.log 2 * ((f / 10 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hL2.le hj0
      linarith
    -- the set of the item lies in the sieve set of the primes up to y
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card
      (t := (Ico a (a + 2 ^ f)).filter (fun n => ∀ p ∈ Pset, ¬ p ∣ n)) ?_)) ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, fun p hp hdiv => ?_⟩
      have hpm := (memP p).1 hp
      have h2 := hx.2 p hpm.1 hdiv
      linarith [hpm.2.2]
    -- the remainder of the sieve bound is at most 2 |Cw| y^2
    have hy_nn : (0 : ℝ) ≤ y := hy0.le
    have hXnn : (0 : ℝ) ≤ (2 : ℝ) ^ f := by positivity
    have hterm : ∀ d ∈ (∏ p ∈ Pset, p).divisors.filter (fun d : ℕ => ((d : ℕ) : ℝ) ≤ y),
        (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) *
          |((((Ico a (a + 2 ^ f)).filter (fun n => d ∣ n)).card : ℕ) : ℝ) - (2 : ℝ) ^ f / d|
        ≤ 2 * |Cw| * y := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd.1
      have hdy : (d : ℝ) ≤ y := hd.2
      have hw := hCw d hd1
      rw [Real.rpow_one] at hw
      have hcnt := B2Cons.U01.count_bound d a (2 ^ f) hd1
      push_cast at hcnt
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have hw' : (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) ≤ |Cw| * y := by
        calc (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) ≤ Cw * (d : ℝ) := hw
          _ ≤ |Cw| * (d : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self Cw) (by positivity)
          _ ≤ |Cw| * y := mul_le_mul_of_nonneg_left hdy (abs_nonneg Cw)
      have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) := by positivity
      calc _ ≤ (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) * 2 :=
            mul_le_mul_of_nonneg_left hcnt h3nn
        _ ≤ |Cw| * y * 2 := mul_le_mul_of_nonneg_right hw' (by norm_num)
        _ = 2 * |Cw| * y := by ring
    have hsub : (∏ p ∈ Pset, p).divisors.filter (fun d : ℕ => ((d : ℕ) : ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_mem_divisors hd.1, Nat.le_floor hd.2⟩
    have hcardR : (((∏ p ∈ Pset, p).divisors.filter (fun d : ℕ => ((d : ℕ) : ℝ) ≤ y)).card : ℝ) ≤ y := by
      have h1 : ((∏ p ∈ Pset, p).divisors.filter (fun d : ℕ => ((d : ℕ) : ℝ) ≤ y)).card ≤ ⌊y⌋₊ := by
        calc _ ≤ (Icc 1 ⌊y⌋₊).card := Finset.card_le_card hsub
          _ = ⌊y⌋₊ := by simp
      have h2 : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy_nn
      have h3 : (((∏ p ∈ Pset, p).divisors.filter (fun d : ℕ => ((d : ℕ) : ℝ) ≤ y)).card : ℝ) ≤
          ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hR : ∑ d ∈ (∏ p ∈ Pset, p).divisors with ((d : ℕ) : ℝ) ≤ y,
        (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) *
          |((((Ico a (a + 2 ^ f)).filter (fun n => d ∣ n)).card : ℕ) : ℝ) - (2 : ℝ) ^ f / d|
        ≤ 2 * |Cw| * y ^ 2 := by
      have hs := Finset.sum_le_card_nsmul _ _ _ hterm
      rw [nsmul_eq_mul] at hs
      have hmul : ((∏ p ∈ Pset, p).divisors.filter (fun d : ℕ => ((d : ℕ) : ℝ) ≤ y)).card * (2 * |Cw| * y)
          ≤ y * (2 * |Cw| * y) :=
        mul_le_mul_of_nonneg_right hcardR (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg Cw)) hy_nn)
      nlinarith
    -- the denominator
    have hDf : (f : ℝ) / 20 ≤ ∑ l ∈ (∏ p ∈ Pset, p).divisors with (((l : ℕ) : ℝ) ^ 2 ≤ y),
        (1 : ℝ) / (Nat.totient l) := hD
    have hsel := Palprimes.selberg_concrete (Ico a (a + 2 ^ f)) Pset hP ((2 : ℝ) ^ f) y hy1
    have hdiv : (2 : ℝ) ^ f / (∑ l ∈ (∏ p ∈ Pset, p).divisors with (((l : ℕ) : ℝ) ^ 2 ≤ y),
        (1 : ℝ) / (Nat.totient l)) ≤ 20 * (2 : ℝ) ^ f / f := by
      have hpos : 0 < (f : ℝ) / 20 := by positivity
      calc _ ≤ (2 : ℝ) ^ f / ((f : ℝ) / 20) := div_le_div_of_nonneg_left hXnn hpos hDf
        _ = 20 * (2 : ℝ) ^ f / f := by field_simp
    have key : 2 * |Cw| * y ^ 2 ≤ (100 + 2 * |Cw|) * (2 : ℝ) ^ f / f := by
      rw [le_div_iff₀ hf0, hX]
      have h4 : y ^ 2 * (f : ℝ) ≤ y ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_left hfy (by positivity)
      have h5 : y ^ 4 ≤ y ^ 5 := pow_le_pow_right₀ hy1 (by norm_num)
      have ht : (0 : ℝ) ≤ 2 * |Cw| := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4 ht, mul_le_mul_of_nonneg_left h5 ht,
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cw] : 2 * |Cw| ≤ 100 + 2 * |Cw|)
          (by positivity : (0 : ℝ) ≤ y ^ 5)]
    -- combine
    have hcomb : (120 + 2 * |Cw|) * (2 : ℝ) ^ f / f =
        20 * (2 : ℝ) ^ f / f + (100 + 2 * |Cw|) * (2 : ℝ) ^ f / f := by ring
    have hsel' := hsel
    rw [hcomb]
    linarith [hsel', hR, hdiv, key]
