import B2Cons.SkelTL

/-! # Skeleton: squares of primes -/

set_option linter.style.longLine false

open Finset

namespace B2Cons

open B2Level (xN palSet kap0)

lemma two_rpow (n : ℕ) (e : ℝ) : ((2 : ℝ) ^ n) ^ e = (2 : ℝ) ^ ((n : ℝ) * e) := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]

lemma two_le {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma xN_eq (N : ℕ) (e : ℝ) : xN N ^ e = (2 : ℝ) ^ ((2 * (N : ℝ) + 1) * e) := by
  unfold xN; rw [two_rpow]; push_cast; rfl

lemma kap0_pos : 0 < kap0 := by unfold kap0; norm_num

lemma fej_zero (y : ℝ) : fej 0 y = 1 := by simp [fej]

lemma GG_zero (n : ℕ) (α : ℝ) : GG n 0 α = Palprimes.Fprod 2 n (2 ^ 2 * α) := by
  unfold GG; rw [fej_zero, fej_zero]; ring_nf

/-- For odd `q` a factor `2^f` in front of the fractions does not matter. -/
lemma sum_Fprod_perm (A : AllItems) (n f q : ℕ) (hq : 1 ≤ q) (hq2 : Nat.Coprime q 2) :
    ∑ h ∈ range q, Palprimes.Fprod 2 n (2 ^ f * ((h : ℝ) / q)) = ∑ h ∈ range q, Palprimes.Fprod 2 n ((h : ℝ) / q) := by
  have h := (A.P01 q f 0 (fun x => Palprimes.Fprod 2 n x) hq hq2 (fun x => (A.P03 n ∅ x).1)).2
  simpa using h

lemma sq_coprime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : Nat.Coprime (p ^ 2) 2 :=
  Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).2 h2)

lemma mem_primesIn {Q p : ℕ} : p ∈ primesIn Q ↔ (Q ≤ p ∧ p < 2 * Q) ∧ p.Prime := by
  simp [primesIn, Finset.mem_filter, Finset.mem_Ico]

/-- The block sum over `[Q, 2Q)`. -/
noncomputable def sqF (n m p : ℕ) : ℝ := ((p : ℝ) ^ 2)⁻¹ * ∑ h ∈ range (p ^ 2), GG n m ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ))

lemma sqF_nonneg (n m p : ℕ) : 0 ≤ sqF n m p := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => GG_nonneg _ _ _)

/-- A shorter core gives an upper bound. -/
lemma sqF_le_short (A : AllItems) {n n' m p : ℕ} (hn : n' ≤ n) (hp : p.Prime) (h2 : p ≠ 2) : sqF n m p ≤ sqF n' 0 p := by
  unfold sqF
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hc := sq_coprime hp h2
  have e0 : ∑ h ∈ range (p ^ 2), GG n' 0 ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ)) =
      ∑ h ∈ range (p ^ 2), Palprimes.Fprod 2 n' ((h : ℝ) / ((p ^ 2 : ℕ) : ℝ)) := by
    simp only [GG_zero]
    exact sum_Fprod_perm A n' 2 (p ^ 2) hq hc
  rw [e0, ← sum_Fprod_perm A n' (n - n' + (m + 2)) (p ^ 2) hq hc]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [GG_eq]
  refine (mul_le_of_le_one_left (Palprimes.Fprod_nonneg _ _ _) (endF_le_one _ _ _)).trans ?_
  refine (A.P04 n n' _ hn).trans (le_of_eq ?_)
  rw [pow_add 2 (n - n') (m + 2), mul_assoc]

/-- All primes in `(P0, P1]`. -/
theorem sqTotal (A : AllItems) (c₀ : ℝ) (hc : 0 < c₀) (hc1 : c₀ ≤ 1) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≤ n, ∀ P0 P1 : ℝ,
    ((2 : ℝ) ^ n) ^ c₀ ≤ P0 → P1 ≤ ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ (2 * n + 1)) ^ (157 / 500 : ℝ) →
    P1 ≤ ((2 : ℝ) ^ n) ^ (4 / 5 : ℝ) →
    ∑ p ∈ (Icc 1 ⌊P1⌋₊).filter (fun p : ℕ => p.Prime ∧ P0 < (p : ℝ)), sqF n m p ≤
      ((n : ℝ) + 1) * ((2 : ℝ) ^ n) ^ (-(kap0 * c₀)) := by
  obtain ⟨n₁, h1⟩ := tlAt A
  obtain ⟨M, hM⟩ := exists_nat_gt (((n₁ : ℝ) + 4) / c₀)
  refine ⟨max n₁ M, fun n hn m hm P0 P1 hP0 hP1 hP2 => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnM : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hnc : (n₁ : ℝ) + 4 < n * c₀ := by
    rw [div_lt_iff₀ hc] at hM
    nlinarith
  have hn1' : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hk := kap0_pos
  have hE0 : 0 ≤ ((2 : ℝ) ^ n) ^ (-(kap0 * c₀)) := by positivity
  refine (A.N01 (sqF n m) P0 P1 (((2 : ℝ) ^ n) ^ (-(kap0 * c₀))) (sqF_nonneg n m) hE0 ?_).trans ?_
  · intro i hi0 hi1
    have hi : (n : ℝ) * c₀ < i + 1 := by
      have h2 : (2 : ℝ) ^ ((n : ℝ) * c₀) < (2 : ℝ) ^ ((i + 1 : ℕ) : ℝ) := by
        rw [← two_rpow, Real.rpow_natCast]; exact lt_of_le_of_lt hP0 hi0
      have h3 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h2
      push_cast at h3; exact h3
    have hi2 : 2 ≤ i := by
      have : (2 : ℝ) ≤ i := by linarith
      exact_mod_cast this
    rcases le_or_gt (((2 : ℝ) ^ n) ^ (47 / 100 : ℝ)) ((2 : ℝ) ^ i) with hc' | hc'
    · have h := (h1 n hn1 m hm (2 ^ i) (by push_cast; exact hc') (by push_cast; exact hi1.trans hP1)
        (by push_cast; exact hi1.trans hP2)).2
      refine le_trans h ?_
      rw [two_rpow, two_rpow]
      refine two_le (mul_le_mul_of_nonneg_left ?_ hnn)
      nlinarith
    · have hlt : (i : ℝ) < n * (47 / 100) := by
        rw [two_rpow, ← Real.rpow_natCast] at hc'
        exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hc'
      have hin : 2 * i ≤ n := by
        have : (2 * i : ℝ) ≤ n := by linarith
        exact_mod_cast this
      have hin1 : n₁ ≤ 2 * i := by
        have : (n₁ : ℝ) ≤ 2 * i := by linarith
        exact_mod_cast this
      have hi0' : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have h := (h1 (2 * i) hin1 0 (by omega) (2 ^ i) ?_ ?_ ?_).2
      · calc ∑ p ∈ primesIn (2 ^ i), sqF n m p ≤ ∑ p ∈ primesIn (2 ^ i), sqF (2 * i) 0 p := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨⟨hp1, -⟩, hpp⟩ := mem_primesIn.1 hp
              have : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi2
              exact sqF_le_short A hin hpp (by omega)
          _ ≤ _ := h
          _ ≤ _ := by
              rw [two_rpow, two_rpow]
              refine two_le ?_
              push_cast
              have : (n : ℝ) * c₀ ≤ 2 * i := by linarith
              nlinarith
      · rw [two_rpow]; push_cast; rw [← Real.rpow_natCast]
        exact two_le (by push_cast; linarith)
      · rw [two_rpow]; push_cast; rw [← Real.rpow_natCast, pow_zero, one_pow, one_mul]
        exact two_le (by push_cast; linarith)
      · rw [two_rpow]; push_cast; rw [← Real.rpow_natCast]
        exact two_le (by push_cast; linarith)
  · refine mul_le_mul_of_nonneg_right ?_ hE0
    have h2 : ⌊P1⌋₊ ≤ 2 ^ n := by
      refine Nat.floor_le_of_le (hP2.trans ?_)
      rw [two_rpow]; push_cast; rw [← Real.rpow_natCast]
      exact two_le (by linarith)
    have h3 : Nat.log 2 ⌊P1⌋₊ ≤ n := by
      calc _ ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right h2
        _ = n := Nat.log_pow (by norm_num) n
    have : (Nat.log 2 ⌊P1⌋₊ : ℝ) ≤ n := by exact_mod_cast h3
    linarith

/-- **SquaresB2.** -/
theorem squaresB2 (A : AllItems) : SquaresB2 := by
  intro c₀' hc'
  set c₀ : ℝ := min c₀' 1 with hc₀
  have hc : 0 < c₀ := lt_min hc' one_pos
  have hc1 : c₀ ≤ 1 := min_le_right _ _
  have hcc : c₀ ≤ c₀' := min_le_left _ _
  have hk := kap0_pos
  obtain ⟨n₁, h1⟩ := sqTotal A c₀ hc hc1
  obtain ⟨n₂, h2⟩ := A.N03 (kap0 * c₀) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / c₀)
  refine ⟨kap0 * c₀ / 8, by positivity, max (max n₁ n₂) (max M 2), fun N hN => ?_⟩
  have hN1 : n₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : n₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNM : M ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2' : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNM' : (M : ℝ) ≤ N := by exact_mod_cast hNM
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
  have hNc : 2 < N * c₀ := by
    rw [div_lt_iff₀ hc] at hM
    nlinarith
  have hbig : (2 : ℝ) ≤ xN N ^ c₀' := by
    rw [xN_eq]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ _ := two_le (by nlinarith)
  have hs := h1 N hN1 0 (by omega) (xN N ^ c₀') (xN N ^ (157 / 500 : ℝ)) ?_ ?_ ?_
  · calc _ ≤ ∑ p ∈ (Icc 1 ⌊xN N ^ (157 / 500 : ℝ)⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ c₀' < (p : ℝ)),
            (2 : ℝ) ^ (N + 1) * sqF N 0 p := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨-, hpp, hp2⟩ := Finset.mem_filter.1 hp
          have hne : p ≠ 2 := by
            rintro rfl
            push_cast at hp2; linarith
          have hq : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hpp.pos
          refine (A.E04 N (p ^ 2) (by omega) hq).trans (le_of_eq ?_)
          unfold sqF
          simp only [GG_zero]
          rw [sum_Fprod_perm A N 2 (p ^ 2) hq (sq_coprime hpp hne)]
          push_cast; rfl
      _ = (2 : ℝ) ^ (N + 1) * ∑ p ∈ (Icc 1 ⌊xN N ^ (157 / 500 : ℝ)⌋₊).filter (fun p : ℕ => p.Prime ∧ xN N ^ c₀' < (p : ℝ)),
            sqF N 0 p := by rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (N + 1) * (((N : ℝ) + 1) * ((2 : ℝ) ^ N) ^ (-(kap0 * c₀))) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (2 : ℝ) ^ N * (2 * ((N : ℝ) + 1) * ((2 : ℝ) ^ N) ^ (-(kap0 * c₀))) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2 N hN2) (by positivity)
  · rw [two_rpow, xN_eq]
    refine two_le ?_
    nlinarith
  · rw [pow_zero, one_pow, one_mul]; exact le_rfl
  · rw [two_rpow, xN_eq]
    exact two_le (by linarith)

end B2Cons
