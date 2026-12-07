import B2Cons.Statements

open Finset

namespace B2Cons.R01

lemma palCoeff_nonneg (N k : ℕ) : (0 : ℤ) ≤ B2Level.palC N k := by
  unfold B2Level.palC
  positivity

/-- Closed form of the sums (copied from the twin `B2Level.F02`). -/
lemma sum_palC_closed (N : ℕ) : ∀ m : ℕ, m ≤ N →
    ∑ k ∈ range m, B2Level.palC N k + 2 ^ (2 * N + 1 - m) = 2 ^ m - 1 + 2 ^ (2 * N + 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have e1 : 2 * N + 1 - (m + 1) = 2 * N - m := by omega
    have e2 : 2 * N + 1 - m = (2 * N - m) + 1 := by omega
    rw [e2, pow_succ] at ih'
    have hc : B2Level.palC N m = 2 ^ m + 2 ^ (2 * N - m) := rfl
    rw [e1, Finset.sum_range_succ, pow_succ, hc]
    linarith

/-- The innermost `n` coefficients form the block `Ico (N - n) N` (copied from `B2Level.F02`). -/
lemma sum_palC_Ico (N n : ℕ) (hn : n ≤ N) :
    ∑ j : Fin n, B2Level.palC N (N - n + j) = ∑ k ∈ Ico (N - n) N, B2Level.palC N k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => B2Level.palC N (N - n + j)) n, Finset.sum_Ico_eq_sum_range,
    Nat.sub_sub_self hn]

/-- The tail of the coefficients: `∑_{g ≤ i < n} c_i ≤ 2^(2n+1-g)`. -/
lemma tail_le (n g : ℕ) (hg : g ≤ n) : ∑ i ∈ Ico g n, B2Level.palC n i ≤ 2 ^ (2 * n + 1 - g) := by
  have hsplit : ∑ i ∈ range g, B2Level.palC n i + ∑ i ∈ Ico g n, B2Level.palC n i =
      ∑ i ∈ range n, B2Level.palC n i := Finset.sum_range_add_sum_Ico _ hg
  have hn := sum_palC_closed n n le_rfl
  have hgc := sum_palC_closed n g hg
  have e2 : (2 : ℤ) ^ (2 * n + 1 - n) = 2 * 2 ^ n := by
    rw [show 2 * n + 1 - n = n + 1 by omega, pow_succ]; ring
  have hpn : (0 : ℤ) < 2 ^ n := by positivity
  have hpg : (0 : ℤ) < 2 ^ g := by positivity
  linarith

/-- The core sum: `|W(u)| < 2^(2n+1)` for `u` in the box and `k + 6 ≤ n`. -/
lemma W_lt (n k : ℕ) (u : Fin k → ℤ) (hk : k + 6 ≤ n) (hu : u ∈ B3Block.box 10 k) :
    |B2Level.Wn n k u| < 2 ^ (2 * n + 1) := by
  have hkn : k ≤ n := by omega
  have h1 : |B2Level.Wn n k u| ≤ ∑ j, |u j| * B2Level.palC n (n - k + j) := by
    unfold B2Level.Wn
    calc |∑ j, u j * B2Level.palC n (n - k + j)|
        ≤ ∑ j, |u j * B2Level.palC n (n - k + j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |u j| * B2Level.palC n (n - k + j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (palCoeff_nonneg n _)]
  have h2 : ∑ j, |u j| * B2Level.palC n (n - k + j) ≤
      (10 : ℤ) * ∑ j : Fin k, B2Level.palC n (n - k + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hum : u ∈ B3Block.box 10 k := hu
    simp only [B3Block.box, Fintype.mem_piFinset, Finset.mem_Icc] at hum
    have habs : |u j| ≤ (10 : ℤ) := abs_le.2 (hum j)
    exact mul_le_mul_of_nonneg_right habs (palCoeff_nonneg n _)
  have h3 : ∑ j : Fin k, B2Level.palC n (n - k + j) = ∑ i ∈ Ico (n - k) n, B2Level.palC n i :=
    sum_palC_Ico n k hkn
  have h4 : ∑ i ∈ Ico (n - k) n, B2Level.palC n i ≤ 2 ^ (2 * n + 1 - (n - k)) := tail_le n (n - k) (by omega)
  -- 2^(2n+1) = 2^g * 2^(2n+1-g) with 2^g ≥ 64
  set g := n - k with hgdef
  have hg6 : 6 ≤ g := by omega
  have hsplit : (2 : ℤ) ^ (2 * n + 1) = 2 ^ g * 2 ^ (2 * n + 1 - g) := by
    rw [← pow_add]; congr 1; omega
  have h64 : (64 : ℤ) ≤ 2 ^ g := by
    calc (64 : ℤ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hg6
  have hP : (0 : ℤ) < 2 ^ (2 * n + 1 - g) := by positivity
  have hfin : (10 : ℤ) * 2 ^ (2 * n + 1 - g) < 2 ^ (2 * n + 1) := by
    rw [hsplit]
    nlinarith
  calc |B2Level.Wn n k u| ≤ ∑ j, |u j| * B2Level.palC n (n - k + j) := h1
    _ ≤ (10 : ℤ) * ∑ j : Fin k, B2Level.palC n (n - k + j) := h2
    _ = (10 : ℤ) * ∑ i ∈ Ico (n - k) n, B2Level.palC n i := by rw [h3]
    _ ≤ (10 : ℤ) * 2 ^ (2 * n + 1 - g) := mul_le_mul_of_nonneg_left h4 (by norm_num)
    _ < 2 ^ (2 * n + 1) := hfin

end B2Cons.R01

theorem B2Cons.itemR01 : B2Cons.ItemR01 := by
  intro n m k u s s' hk hu hs hs' heq
  have hW := B2Cons.R01.W_lt n k u hk hu
  -- 2 s = 2^(m+2) * (-(W + 2^(2n+1) s'))
  have key : 2 * s = 2 ^ (m + 2) * (-(B2Level.Wn n k u + 2 ^ (2 * n + 1) * s')) := by
    have e : (2 : ℤ) ^ (2 * n + m + 3) = 2 ^ (m + 2) * 2 ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e] at heq
    linear_combination heq
  have hsd : s = 2 ^ m * (2 * (-(B2Level.Wn n k u + 2 ^ (2 * n + 1) * s'))) := by
    have h2 : 2 * s = 2 * (2 ^ m * (2 * (-(B2Level.Wn n k u + 2 ^ (2 * n + 1) * s')))) := by
      rw [key]; ring
    exact mul_left_cancel₀ two_ne_zero h2
  have hs0 : s = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, hsd⟩ hs
  subst hs0
  have hW2 : (2 : ℤ) ^ (m + 2) * (B2Level.Wn n k u + 2 ^ (2 * n + 1) * s') = 0 := by
    linear_combination heq
  have hW3 : B2Level.Wn n k u + 2 ^ (2 * n + 1) * s' = 0 := by
    rcases mul_eq_zero.1 hW2 with h | h
    · exact absurd h (by positivity)
    · exact h
  have hdvd : (2 : ℤ) ^ (2 * n + 1) ∣ B2Level.Wn n k u := ⟨-s', by linear_combination hW3⟩
  have hW0 : B2Level.Wn n k u = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hW
  have hs'0 : (2 : ℤ) ^ (2 * n + 1) * s' = 0 := by linear_combination hW3 - hW0
  have hs'0' : s' = 0 := by
    rcases mul_eq_zero.1 hs'0 with h | h
    · exact absurd h (by positivity)
    · exact h
  exact ⟨rfl, hs'0', hW0⟩
