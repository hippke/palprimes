import KappaP.Statements
import Palprimes.Level.Level

/-! Item A09: regrouping of the remainder sum of the sieve into the Farey totals (port of LK14). -/

set_option linter.style.longLine false

open Finset
open Palprimes (ee bigB redRes)
open scoped ArithmeticFunction.Moebius

namespace KappaP.A09

/-- Weighted count of `n < X` with `(n, B) = 1` and `q ∣ n`. -/
noncomputable def Aset (B X : ℕ) (a : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ range X, if Nat.Coprime n B ∧ q ∣ n then a n else 0

/-- Weighted count of `n < X` with `r ∣ n` and `q ∣ n`. -/
noncomputable def Cset (X : ℕ) (a : ℕ → ℝ) (r q : ℕ) : ℝ :=
  ∑ n ∈ range X, if r ∣ n ∧ q ∣ n then a n else 0

lemma ee_add' (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma orth' (q : ℕ) (hq : 0 < q) (m : ℤ) :
    ∑ h ∈ range q, ee ((m : ℝ) * ((h : ℝ) / q)) = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) :=
    ⟨_, rfl⟩
  have key : ∀ h : ℕ, ee ((m : ℝ) * ((h : ℝ) / q)) = z ^ h := by
    intro h
    unfold ee
    rw [hz, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [key]
  by_cases hd : (q : ℤ) ∣ m
  · rw [if_pos hd]
    obtain ⟨n, hn⟩ := hd
    have hz1 : z = 1 := by
      rw [hz]
      have : (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        have : (m : ℂ) = (q : ℂ) * n := by exact_mod_cast hn
        rw [this]; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hz1]
  · rw [if_neg hd]
    have hz1 : z ≠ 1 := by
      intro h1
      rw [hz] at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h3 : ((m : ℂ) / (q : ℂ) - n) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
        linear_combination hn
      have h4 : (m : ℂ) / (q : ℂ) - n = 0 := (mul_eq_zero.mp h3).resolve_right hpi
      have h5 : (m : ℂ) = (n : ℂ) * (q : ℂ) := by
        rw [sub_eq_zero, div_eq_iff hqC] at h4
        exact h4
      have h6 : m = n * (q : ℤ) := by exact_mod_cast h5
      exact hd ⟨n, by rw [h6]; ring⟩
    have hzq : z ^ q = 1 := by
      rw [hz, ← Complex.exp_natCast_mul]
      have h7 : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ)))
          = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp
      rw [h7, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hz1, hzq, sub_self, zero_div]

lemma orth_nat (q : ℕ) (hq : 0 < q) (m : ℕ) :
    ∑ h ∈ range q, ee ((m : ℝ) * ((h : ℝ) / q)) = if q ∣ m then (q : ℂ) else 0 := by
  have h := orth' q hq (m : ℤ)
  simp only [Int.cast_natCast, Int.natCast_dvd_natCast] at h
  exact h

lemma pair_term (r q n : ℕ) (hr : 0 < r) (hq : 0 < q) (c : ℂ) :
    ∑ h1 ∈ range r, ∑ h2 ∈ range q, c * ee ((n : ℝ) * ((h1 : ℝ) / r + (h2 : ℝ) / q)) =
      c * ((if r ∣ n then (r : ℂ) else 0) * (if q ∣ n then (q : ℂ) else 0)) := by
  have key : ∀ h1 h2 : ℕ, ee ((n : ℝ) * ((h1 : ℝ) / r + (h2 : ℝ) / q)) =
      ee ((n : ℝ) * ((h1 : ℝ) / r)) * ee ((n : ℝ) * ((h2 : ℝ) / q)) := by
    intro h1 h2
    rw [← ee_add', mul_add]
  calc ∑ h1 ∈ range r, ∑ h2 ∈ range q, c * ee ((n : ℝ) * ((h1 : ℝ) / r + (h2 : ℝ) / q))
      = c * ((∑ h1 ∈ range r, ee ((n : ℝ) * ((h1 : ℝ) / r))) *
          (∑ h2 ∈ range q, ee ((n : ℝ) * ((h2 : ℝ) / q)))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h2 _
        rw [key]
    _ = c * ((if r ∣ n then (r : ℂ) else 0) * (if q ∣ n then (q : ℂ) else 0)) := by
        rw [orth_nat r hr n, orth_nat q hq n]

lemma pair_Gg (X : ℕ) (a : ℕ → ℝ) (r q : ℕ) (hr : 0 < r) (hq : 0 < q) :
    ∑ h1 ∈ range r, ∑ h2 ∈ range q, KappaOmega2.Gg X a ((h1 : ℝ) / r + (h2 : ℝ) / q) =
      ((r * q : ℕ) : ℂ) * (Cset X a r q : ℂ) := by
  calc ∑ h1 ∈ range r, ∑ h2 ∈ range q, KappaOmega2.Gg X a ((h1 : ℝ) / r + (h2 : ℝ) / q)
      = ∑ h1 ∈ range r, ∑ h2 ∈ range q, ∑ n ∈ range X,
          (a n : ℂ) * ee ((n : ℝ) * ((h1 : ℝ) / r + (h2 : ℝ) / q)) := rfl
    _ = ∑ h1 ∈ range r, ∑ n ∈ range X, ∑ h2 ∈ range q,
          (a n : ℂ) * ee ((n : ℝ) * ((h1 : ℝ) / r + (h2 : ℝ) / q)) :=
        Finset.sum_congr rfl (fun h1 _ => Finset.sum_comm)
    _ = ∑ n ∈ range X, ∑ h1 ∈ range r, ∑ h2 ∈ range q,
          (a n : ℂ) * ee ((n : ℝ) * ((h1 : ℝ) / r + (h2 : ℝ) / q)) := Finset.sum_comm
    _ = ∑ n ∈ range X, (a n : ℂ) * ((if r ∣ n then (r : ℂ) else 0) * (if q ∣ n then (q : ℂ) else 0)) :=
        Finset.sum_congr rfl (fun n _ => pair_term r q n hr hq (a n))
    _ = ((r * q : ℕ) : ℂ) * (Cset X a r q : ℂ) := by
        unfold Cset
        rw [Complex.ofReal_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        by_cases h1 : r ∣ n <;> by_cases h2 : q ∣ n <;> simp [h1, h2] <;> ring

lemma ind_real (B n : ℕ) (hB : B ≠ 0) :
    (if Nat.Coprime n B then (1 : ℝ) else 0) = ∑ r ∈ B.divisors, (μ r : ℝ) * (if r ∣ n then 1 else 0) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Palprimes.coprime_indicator n B hB)
  simpa [Int.cast_sum, apply_ite] using h

lemma Aset_mob (B X : ℕ) (hB : B ≠ 0) (a : ℕ → ℝ) (q : ℕ) :
    Aset B X a q = ∑ r ∈ B.divisors, (μ r : ℝ) * Cset X a r q := by
  unfold Aset Cset
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hq : q ∣ n
  · have e : ∀ r ∈ B.divisors, (μ r : ℝ) * (if r ∣ n ∧ q ∣ n then a n else 0) =
        ((μ r : ℝ) * (if r ∣ n then 1 else 0)) * a n := by
      intro r _
      by_cases hr : r ∣ n <;> simp [hr, hq]
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← ind_real B n hB]
    by_cases hc : Nat.Coprime n B <;> simp [hc, hq]
  · simp [hq]

lemma split0 (d : ℕ) (hd : 0 < d) (F : ℕ → ℂ) :
    ∑ h2 ∈ range d, F h2 = F 0 + ∑ h2 ∈ Ico 1 d, F h2 := by
  have := Finset.sum_eq_sum_Ico_succ_bot hd F
  rw [Finset.range_eq_Ico]
  exact this

lemma r_bound (X : ℕ) (a : ℕ → ℝ) (r d : ℕ) (hr : 0 < r) (hd : 0 < d) :
    |Cset X a r d - Cset X a r 1 / d| ≤
      (1 / ((r : ℝ) * d)) * ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d,
        ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hPd := pair_Gg X a r d hr hd
  have hP1 := pair_Gg X a r 1 hr one_pos
  have hs : ∀ h1 ∈ range r, ∑ h2 ∈ range d, KappaOmega2.Gg X a ((h1 : ℝ) / r + (h2 : ℝ) / d)
      = KappaOmega2.Gg X a ((h1 : ℝ) / r + ((0 : ℕ) : ℝ) / d)
        + ∑ h2 ∈ Ico 1 d, KappaOmega2.Gg X a ((h1 : ℝ) / r + (h2 : ℝ) / d) := by
    intro h1 _
    exact split0 d hd (fun h2 => KappaOmega2.Gg X a ((h1 : ℝ) / r + (h2 : ℝ) / d))
  have hs1 : ∀ h1 ∈ range r, ∑ h2 ∈ range 1, KappaOmega2.Gg X a ((h1 : ℝ) / r + (h2 : ℝ) / ((1 : ℕ) : ℝ))
      = KappaOmega2.Gg X a ((h1 : ℝ) / r + ((0 : ℕ) : ℝ) / d) := by
    intro h1 _
    simp
  have hU : ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, KappaOmega2.Gg X a ((h1 : ℝ) / r + (h2 : ℝ) / d)
      = ((r * d : ℕ) : ℂ) * (Cset X a r d : ℂ) - ((r * 1 : ℕ) : ℂ) * (Cset X a r 1 : ℂ) := by
    rw [← hPd, ← hP1, Finset.sum_congr rfl hs, Finset.sum_congr rfl hs1, Finset.sum_add_distrib]
    ring
  have hxC : ((Cset X a r d - Cset X a r 1 / d : ℝ) : ℂ) * ((r : ℂ) * (d : ℂ))
      = ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, KappaOmega2.Gg X a ((h1 : ℝ) / r + (h2 : ℝ) / d) := by
    rw [hU]
    push_cast
    field_simp
  have hnU : ‖∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, KappaOmega2.Gg X a ((h1 : ℝ) / r + (h2 : ℝ) / d)‖
      ≤ ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h1 _ => ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro h2 _
    rw [add_comm]
  have hnrd : ‖(r : ℂ) * (d : ℂ)‖ = (r : ℝ) * d := by simp
  have h1 := congrArg norm hxC
  rw [norm_mul, hnrd, Complex.norm_real, Real.norm_eq_abs] at h1
  have hbound : |Cset X a r d - Cset X a r 1 / d| * ((r : ℝ) * d) ≤
      ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := by
    rw [h1]; exact hnU
  have hpos : (0 : ℝ) < (r : ℝ) * d := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hne : (r : ℝ) * d ≠ 0 := hpos.ne'
  calc |Cset X a r d - Cset X a r 1 / d|
      = |Cset X a r d - Cset X a r 1 / d| * ((r : ℝ) * d) * (1 / ((r : ℝ) * d)) := by
        rw [mul_assoc, mul_one_div_cancel hne, mul_one]
    _ ≤ (∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖) *
          (1 / ((r : ℝ) * d)) := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (1 / ((r : ℝ) * d)) * ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d,
          ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := mul_comm _ _

lemma d_bound (B X : ℕ) (hB : B ≠ 0) (a : ℕ → ℝ) (d : ℕ) (hd : 0 < d) :
    |Aset B X a d - Aset B X a 1 / d| ≤ (1 / (d : ℝ)) * ∑ r ∈ B.divisors, (1 / (r : ℝ)) *
      ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := by
  rw [Aset_mob B X hB a d, Aset_mob B X hB a 1]
  have e : (∑ r ∈ B.divisors, (μ r : ℝ) * Cset X a r d) - (∑ r ∈ B.divisors, (μ r : ℝ) * Cset X a r 1) / d
      = ∑ r ∈ B.divisors, (μ r : ℝ) * (Cset X a r d - Cset X a r 1 / d) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [e]
  calc |∑ r ∈ B.divisors, (μ r : ℝ) * (Cset X a r d - Cset X a r 1 / d)|
      ≤ ∑ r ∈ B.divisors, |(μ r : ℝ) * (Cset X a r d - Cset X a r 1 / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ B.divisors, (1 / (d : ℝ)) * ((1 / (r : ℝ)) *
          ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr0 : 0 < r := Nat.pos_of_mem_divisors hr
        have hμ : |(μ r : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        rw [abs_mul]
        calc |(μ r : ℝ)| * |Cset X a r d - Cset X a r 1 / d|
            ≤ 1 * |Cset X a r d - Cset X a r 1 / d| :=
              mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
          _ ≤ (1 / ((r : ℝ) * d)) * ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d,
                ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := by
              rw [one_mul]; exact r_bound X a r d hr0 hd
          _ = (1 / (d : ℝ)) * ((1 / (r : ℝ)) *
                ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖) := by
              ring
    _ = (1 / (d : ℝ)) * ∑ r ∈ B.divisors, (1 / (r : ℝ)) *
          ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := by
        rw [Finset.mul_sum]

lemma split_zero_bigB (b : ℕ) (hb : 2 ≤ b) : 4 * b ≤ b ^ 3 := by
  have h2 : 4 ≤ b * b := by nlinarith
  have h3 : b ^ 3 = b * (b * b) := by ring
  have h4 := Nat.mul_le_mul_left b h2
  rw [h3]
  nlinarith [h4]

lemma bigB_ne (b : ℕ) (hb : 2 ≤ b) : bigB b ≠ 0 ∧ bigB b ≠ 1 := by
  have := split_zero_bigB b hb
  unfold bigB
  omega

lemma Ad_eq (b X : ℕ) (hB1 : bigB b ≠ 1) (a : ℕ → ℝ) (ha1 : a 1 = 0) (q : ℕ) :
    Omega3.R2.Ad (KappaP.Sfam b X) a q = Aset (bigB b) X a q := by
  unfold KappaP.Sfam Omega3.R2.Ad Aset
  rw [Finset.sum_filter]
  simp only [ite_and]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    simp only [Finset.mem_range]
    omega
  · intro n hn hn'
    have hnX : n < X := Finset.mem_range.1 hn
    have hn2 : n < 2 := by
      by_contra h
      exact hn' (Finset.mem_Ico.2 ⟨by omega, hnX⟩)
    interval_cases n
    · simp [Nat.coprime_zero_left, hB1]
    · simp [ha1]

lemma Xs_eq (b X : ℕ) (hB1 : bigB b ≠ 1) (a : ℕ → ℝ) (ha1 : a 1 = 0) :
    ∑ n ∈ KappaP.Sfam b X, a n = Aset (bigB b) X a 1 := by
  rw [← Ad_eq b X hB1 a ha1 1]
  unfold Omega3.R2.Ad
  simp

lemma RdB_eq (b X : ℕ) (hB1 : bigB b ≠ 1) (a : ℕ → ℝ) (ha1 : a 1 = 0) (d : ℕ)
    (hd : Nat.Coprime d (bigB b)) :
    Omega3.R2.RdB b (KappaP.Sfam b X) a (Aset (bigB b) X a 1) d
      = Aset (bigB b) X a d - Aset (bigB b) X a 1 / d := by
  unfold Omega3.R2.RdB Omega3.rhoB
  rw [if_pos hd, Ad_eq b X hB1 a ha1 d]
  ring

lemma q_bound (b X D : ℕ) (hb0 : bigB b ≠ 0) (a : ℕ → ℝ) (Kt : ℝ)
    (hK : ∀ k < bigB b, KappaP.fareyF b (KappaOmega2.Gg X a) D k ≤ Kt)
    (r : ℕ) (hr : r ∈ (bigB b).divisors) (h1 : ℕ) (hh1 : h1 ∈ range r) :
    ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
        ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
          ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖
      ≤ (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt := by
  have hH0 : 0 ≤ ∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e :=
    Finset.sum_nonneg (fun e _ => by positivity)
  obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hr
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; exact absurd hc hb0
    · exact h
  have hlt : h1 * c < bigB b := by
    rw [hc]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hh1) hc0
  have hr0 : (r : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hr
    exact_mod_cast this.ne'
  have hkey : ((h1 * c : ℕ) : ℝ) / (bigB b : ℝ) = (h1 : ℝ) / r := by
    rw [hc]; push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hc0.ne')
  have hfar := hK (h1 * c) hlt
  have hreg := Palprimes.regroup D (bigB b) (fun x => ‖KappaOmega2.Gg X a (x + (h1 : ℝ) / r)‖)
    (fun t => norm_nonneg _)
  have hF : ∑ q ∈ (Icc 2 D).filter (fun q => Nat.Coprime q (bigB b)),
      ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q) *
        ∑ h ∈ redRes q, ‖KappaOmega2.Gg X a ((h : ℝ) / q + (h1 : ℝ) / r)‖
      = KappaP.fareyF b (KappaOmega2.Gg X a) D (h1 * c) := by
    unfold KappaP.fareyF
    apply Finset.sum_congr rfl; intro q _
    refine congrArg (fun x => ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q) * x) ?_
    apply Finset.sum_congr rfl; intro h _
    rw [hkey]
  refine hreg.trans ?_
  rw [hF]
  exact mul_le_mul_of_nonneg_left hfar hH0

lemma swap_bound (F R : Finset ℕ) (G : ℕ → ℕ → ℕ → ℝ) (M : ℝ) (hR : ∀ r ∈ R, 0 < r)
    (hM : ∀ r ∈ R, ∀ h1 ∈ range r, ∑ d ∈ F, (1 / (r : ℝ)) * G d r h1 ≤ (1 / (r : ℝ)) * M) :
    ∑ d ∈ F, ∑ r ∈ R, ∑ h1 ∈ range r, (1 / (r : ℝ)) * G d r h1
      ≤ ∑ r ∈ R, ∑ h1 ∈ range r, (1 / (r : ℝ)) * M := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro h1 hh1
  exact hM r hr h1 hh1

lemma core (b X D : ℕ) (hB0 : bigB b ≠ 0) (a : ℕ → ℝ) (Kt : ℝ)
    (hK : ∀ k < bigB b, KappaP.fareyF b (KappaOmega2.Gg X a) D k ≤ Kt) :
    ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          |Aset (bigB b) X a d - Aset (bigB b) X a 1 / d|
      ≤ ((bigB b).divisors.card : ℝ) *
          (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt := by
  have hstep_d : ∀ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
      (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          |Aset (bigB b) X a d - Aset (bigB b) X a 1 / d|
        ≤ ∑ r ∈ (bigB b).divisors, ∑ h1 ∈ range r, (1 / (r : ℝ)) *
            (((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
              ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖) := by
    intro d hd
    have hd0 : 0 < d := by
      have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).1
      omega
    have hb := d_bound (bigB b) X hB0 a d hd0
    have hmul : (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          |Aset (bigB b) X a d - Aset (bigB b) X a 1 / d|
        ≤ (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          ((1 / (d : ℝ)) * ∑ r ∈ (bigB b).divisors, (1 / (r : ℝ)) *
            ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    refine hmul.trans (le_of_eq ?_)
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro h1 _
    apply Finset.sum_congr rfl; intro h2 _
    ring
  have hH0 : 0 ≤ ∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e :=
    Finset.sum_nonneg (fun e _ => by positivity)
  have hR : ∀ r ∈ (bigB b).divisors, 0 < r := fun r hr => Nat.pos_of_mem_divisors hr
  have hM : ∀ r ∈ (bigB b).divisors, ∀ h1 ∈ range r,
      ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
          (1 / (r : ℝ)) * (((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
            ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖)
        ≤ (1 / (r : ℝ)) * ((∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt) := by
    intro r hr h1 hh1
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (q_bound b X D hB0 a Kt hK r hr h1 hh1) (by positivity)
  have hsum := swap_bound ((Icc 1 D).filter (fun d => Nat.Coprime d (bigB b))) (bigB b).divisors
    (fun d r h1 => ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
      ∑ h2 ∈ Ico 1 d, ‖KappaOmega2.Gg X a ((h2 : ℝ) / d + (h1 : ℝ) / r)‖)
    ((∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt) hR hM
  have hsum' := Finset.sum_le_sum hstep_d
  have hcard_r : ∀ r ∈ (bigB b).divisors, ∑ h1 ∈ range r,
      (1 / (r : ℝ)) * ((∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt)
      = (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt := by
    intro r hr
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel (by exact_mod_cast (hR r hr).ne'), one_mul]
  have hcard : ∑ r ∈ (bigB b).divisors, ∑ h1 ∈ range r,
      (1 / (r : ℝ)) * ((∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt)
      = ((bigB b).divisors.card : ℝ) *
          (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt := by
    rw [Finset.sum_congr rfl hcard_r, Finset.sum_const, nsmul_eq_mul]
    ring
  exact hsum'.trans (hsum.trans hcard.le)

lemma main : ∀ (b X D : ℕ) (a : ℕ → ℝ) (Kt : ℝ), 2 ≤ b → a 1 = 0 →
    (∀ k < bigB b, KappaP.fareyF b (KappaOmega2.Gg X a) D k ≤ Kt) →
    Omega3.R2.levelSumB b (KappaP.Sfam b X) a (∑ n ∈ KappaP.Sfam b X, a n) D ≤
      ((bigB b).divisors.card : ℝ) * (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt := by
  intro b X D a Kt hb ha1 hK
  obtain ⟨hB0, hB1⟩ := bigB_ne b hb
  rw [Xs_eq b X hB1 a ha1]
  unfold Omega3.R2.levelSumB
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b))) ?_ ?_) ?_
  · intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, hd.2.2⟩
  · intro d _ _
    positivity
  · refine le_trans (Finset.sum_le_sum fun d hd => le_of_eq ?_) (core b X D hB0 a Kt hK)
    rw [RdB_eq b X hB1 a ha1 d (Finset.mem_filter.1 hd).2]

end KappaP.A09

theorem KappaP.itemA09 : KappaP.ItemA09 := by
  unfold KappaP.ItemA09
  exact KappaP.A09.main
