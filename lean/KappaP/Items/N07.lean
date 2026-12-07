import KappaP.Statements

namespace KappaP.N07
open Finset

lemma n07_fpos {N : ℕ} (hN : 4 ≤ N) : 1 ≤ fN N := by
  unfold fN; omega

lemma n07_fle (N : ℕ) : fN N ≤ N := by
  unfold fN; omega

lemma n07_nadd (N : ℕ) : nN N + fN N = N := by
  have := n07_fle N
  unfold nN; omega

lemma n07_npos {N : ℕ} (hN : 4 ≤ N) : 1 ≤ nN N := by
  have h : fN N < N := by unfold fN; omega
  unfold nN; omega

/-- Splitting off the two ends of a sum over `range (m + 3)`. -/
lemma n07_split (g : ℕ → ℤ) (m : ℕ) : ∑ i ∈ range (m + 1 + 2), g i =
    g 0 + ∑ k ∈ range (m + 1), g (k + 1) + g (m + 1 + 1) := by
  rw [Finset.sum_range_succ g (m + 1 + 1), Finset.sum_range_succ' g (m + 1)]
  ring

/-- Closed form: `(b - 1) ∑_{k<n} cK b n (k+1) = b^(2n) - b` for `n = m + 1`. -/
lemma n07_geom (b m : ℕ) :
    ((b : ℤ) - 1) * ∑ k ∈ range (m + 1), (Palprimes.cK b (m + 1) (k + 1) : ℤ) =
      (b : ℤ) ^ (2 * (m + 1)) - (b : ℤ) := by
  rw [Finset.sum_range_succ]
  have hlast : (Palprimes.cK b (m + 1) (m + 1) : ℤ) = (b : ℤ) ^ (m + 1) := by
    simp [Palprimes.cK]
  have hbody : ∑ k ∈ range m, (Palprimes.cK b (m + 1) (k + 1) : ℤ) =
      ∑ k ∈ range m, ((b : ℤ) ^ (k + 1) + (b : ℤ) ^ (2 * (m + 1) - (k + 1))) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hc : Palprimes.cK b (m + 1) (k + 1) = b ^ (k + 1) + b ^ (2 * (m + 1) - (k + 1)) := by
      unfold Palprimes.cK
      rw [if_pos (show k + 1 < m + 1 by omega)]
    rw [hc]
    push_cast
    ring
  have hA1 : ∑ k ∈ range m, (b : ℤ) ^ (k + 1) = (b : ℤ) * ∑ k ∈ range m, (b : ℤ) ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hA : ((b : ℤ) - 1) * ∑ k ∈ range m, (b : ℤ) ^ (k + 1) = (b : ℤ) ^ (m + 1) - (b : ℤ) := by
    have hG := geom_sum_mul (b : ℤ) m
    linear_combination ((b : ℤ) - 1) * hA1 + (b : ℤ) * hG
  have hr : ∑ k ∈ range m, (b : ℤ) ^ (2 * (m + 1) - (k + 1)) =
      ∑ k ∈ range m, (b : ℤ) ^ (m + 2 + (m - 1 - k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    omega
  have hr2 : ∑ k ∈ range m, (b : ℤ) ^ (m + 2 + (m - 1 - k)) = ∑ j ∈ range m, (b : ℤ) ^ (m + 2 + j) :=
    Finset.sum_range_reflect (fun j => (b : ℤ) ^ (m + 2 + j)) m
  have hP : ∑ j ∈ range m, (b : ℤ) ^ (m + 2 + j) = (b : ℤ) ^ (m + 2) * ∑ j ∈ range m, (b : ℤ) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hB : ((b : ℤ) - 1) * ∑ k ∈ range m, (b : ℤ) ^ (2 * (m + 1) - (k + 1)) =
      (b : ℤ) ^ (2 * (m + 1)) - (b : ℤ) ^ (m + 2) := by
    rw [hr, hr2, hP]
    have hG := geom_sum_mul (b : ℤ) m
    linear_combination (b : ℤ) ^ (m + 2) * hG
  rw [hlast, hbody, Finset.sum_add_distrib]
  linear_combination hA + hB

/-- The digit-sum core: a relation with the ends `t 0` and `t (n+1)`. -/
lemma n07_core (b n f N : ℕ) (hb : 3 ≤ b) (hn : 1 ≤ n) (hf : 1 ≤ f) (hNf : n + f = N)
    (B C : ℕ → ℕ)
    (hB0 : B 0 = b ^ (f - 1)) (hBm : ∀ i, 1 ≤ i → i ≤ n → B i = b)
    (hBt : B (n + 1) = 2 * b ^ (f - 1))
    (hC0 : C 0 = 1) (hCm : ∀ i, 1 ≤ i → i ≤ n → C i = b ^ f * Palprimes.cK b n i)
    (hCt : C (n + 1) = b ^ (2 * N + 1 - f))
    (t : ℕ → ℤ) (hbd : ∀ i < n + 2, |t i| ≤ 2 * (B i : ℤ) - 2)
    (hsum : ∑ i ∈ range (n + 2), t i * (C i : ℤ) = 0) :
    ∀ i < n + 2, t i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb3 : (3 : ℤ) ≤ b := by exact_mod_cast hb
  have hbne : (b : ℤ) ≠ 0 := by omega
  have hE : 2 * N + 1 - f = f + (2 * (m + 1) + 1) := by omega
  have hCk : ∀ k, k < m + 1 → (C (k + 1) : ℤ) = (b : ℤ) ^ f * (Palprimes.cK b (m + 1) (k + 1) : ℤ) := by
    intro k hk
    rw [hCm (k + 1) (by omega) (by omega)]
    push_cast
    ring
  have hCt' : (C (m + 1 + 1) : ℤ) = (b : ℤ) ^ f * (b : ℤ) ^ (2 * (m + 1) + 1) := by
    rw [hCt, hE]
    push_cast
    ring
  have hC0' : (C 0 : ℤ) = 1 := by rw [hC0]; norm_num
  have hsplit : ∑ i ∈ range (m + 1 + 2), t i * (C i : ℤ) =
      t 0 * (C 0 : ℤ) + ∑ k ∈ range (m + 1), t (k + 1) * (C (k + 1) : ℤ) +
        t (m + 1 + 1) * (C (m + 1 + 1) : ℤ) :=
    n07_split (fun i => t i * (C i : ℤ)) m
  set Tz : ℤ := ∑ k ∈ range (m + 1), t (k + 1) * (Palprimes.cK b (m + 1) (k + 1) : ℤ) with hTz
  have hT : ∑ k ∈ range (m + 1), t (k + 1) * (C (k + 1) : ℤ) = (b : ℤ) ^ f * Tz := by
    rw [hTz, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [hCk k hk]
    ring
  have hkey : t 0 + (b : ℤ) ^ f * (Tz + (b : ℤ) ^ (2 * (m + 1) + 1) * t (m + 1 + 1)) = 0 := by
    have h := hsum
    rw [hsplit, hT, hC0', hCt'] at h
    linear_combination h
  -- the end `t 0`
  have hV1 : (1 : ℤ) ≤ (b : ℤ) ^ (f - 1) := one_le_pow₀ (by linarith)
  have hbf : (b : ℤ) ^ f = (b : ℤ) * (b : ℤ) ^ (f - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hbd0 := hbd 0 (by omega)
  rw [hB0] at hbd0
  push_cast at hbd0
  have ht0 : t 0 = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := (b : ℤ) ^ f) ?_ ?_
    · exact ⟨-(Tz + (b : ℤ) ^ (2 * (m + 1) + 1) * t (m + 1 + 1)), by linear_combination hkey⟩
    · rw [hbf]
      nlinarith [mul_le_mul_of_nonneg_right hb3 (show (0 : ℤ) ≤ (b : ℤ) ^ (f - 1) by positivity)]
  -- the top end `t (m+2)` and `Tz`
  have hkey2 : Tz + (b : ℤ) ^ (2 * (m + 1) + 1) * t (m + 1 + 1) = 0 := by
    have h := hkey
    rw [ht0, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hbne)
  have hgeo := n07_geom b m
  have hterm : ∀ k ∈ range (m + 1), |t (k + 1) * (Palprimes.cK b (m + 1) (k + 1) : ℤ)| ≤
      (2 * (b : ℤ) - 2) * (Palprimes.cK b (m + 1) (k + 1) : ℤ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 := hbd (k + 1) (by omega)
    rw [hBm (k + 1) (by omega) (by omega)] at h1
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (Palprimes.cK b (m + 1) (k + 1) : ℤ))]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hTbound : |Tz| ≤ (2 * (b : ℤ) - 2) * ∑ k ∈ range (m + 1), (Palprimes.cK b (m + 1) (k + 1) : ℤ) := by
    rw [hTz, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hX : (0 : ℤ) ≤ (b : ℤ) ^ (2 * (m + 1)) := by positivity
  have hlt : |Tz| < (b : ℤ) ^ (2 * (m + 1) + 1) := by
    rw [pow_succ]
    have hE2 : (2 * (b : ℤ) - 2) * ∑ k ∈ range (m + 1), (Palprimes.cK b (m + 1) (k + 1) : ℤ) =
        2 * ((b : ℤ) ^ (2 * (m + 1)) - (b : ℤ)) := by
      linear_combination 2 * hgeo
    nlinarith [mul_nonneg hX (show (0 : ℤ) ≤ (b : ℤ) - 2 by linarith)]
  have hTz0 : Tz = 0 :=
    Int.eq_zero_of_abs_lt_dvd (m := (b : ℤ) ^ (2 * (m + 1) + 1))
      ⟨-t (m + 1 + 1), by linear_combination hkey2⟩ hlt
  have htop : t (m + 1 + 1) = 0 := by
    rw [hTz0, zero_add] at hkey2
    exact (mul_eq_zero.1 hkey2).resolve_left (pow_ne_zero _ hbne)
  -- the vector with `s 0 = 0` satisfies the relation of `sum_cK_eq_zero`
  have hsbound : ∀ k ≤ m + 1, |(if k = 0 then (0 : ℤ) else t k)| ≤ 2 * (b : ℤ) - 2 := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0
      show |(0 : ℤ)| ≤ _
      rw [abs_zero]
      linarith
    · rw [if_neg h0]
      have h1 := hbd k (by omega)
      rw [hBm k (by omega) hk] at h1
      exact h1
  have hsum_s : ∑ k ∈ range (m + 1 + 1), (if k = 0 then (0 : ℤ) else t k) *
      ((Palprimes.cK b (m + 1) k : ℕ) : ℤ) = 0 := by
    rw [Finset.sum_range_succ']
    have h1 : ∑ k ∈ range (m + 1), (if k + 1 = 0 then (0 : ℤ) else t (k + 1)) *
        ((Palprimes.cK b (m + 1) (k + 1) : ℕ) : ℤ) = Tz := by
      rw [hTz]
      exact Finset.sum_congr rfl (fun k _ => by rw [if_neg (show k + 1 ≠ 0 by omega)])
    rw [h1, hTz0]
    simp
  have hall := Palprimes.sum_cK_eq_zero b (m + 1) (by omega)
    (fun k => if k = 0 then (0 : ℤ) else t k) hsbound hsum_s
  intro i hi
  by_cases h0 : i = 0
  · subst h0
    exact ht0
  by_cases h2 : i = m + 1 + 1
  · subst h2
    exact htop
  · have := hall i (by omega)
    simpa [h0] using this

end KappaP.N07

open KappaP KappaP.N07 Finset in
theorem KappaP.itemN07 : KappaP.ItemN07 := by
  unfold KappaP.ItemN07
  intro b N hb hN
  unfold NoRel
  have hBm : ∀ i, 1 ≤ i → i ≤ nN N → nB b N i = b := by
    intro i h1 h2
    unfold nB
    rw [if_neg (show i ≠ 0 by omega), if_pos h2]
  have hB0 : nB b N 0 = b ^ (fN N - 1) := by
    simp [nB, VN]
  have hBt : nB b N (nN N + 1) = 2 * b ^ (fN N - 1) := by
    unfold nB VN
    rw [if_neg (show nN N + 1 ≠ 0 by omega), if_neg (show ¬ (nN N + 1 ≤ nN N) by omega)]
  have hC0 : nC b N 0 = 1 := by
    simp [nC]
  have hCm : ∀ i, 1 ≤ i → i ≤ nN N → nC b N i = b ^ fN N * Palprimes.cK b (nN N) i := by
    intro i h1 h2
    unfold nC
    rw [if_neg (show i ≠ 0 by omega), if_pos h2]
  have hCt : nC b N (nN N + 1) = b ^ (2 * N + 1 - fN N) := by
    unfold nC
    rw [if_neg (show nN N + 1 ≠ 0 by omega), if_neg (show ¬ (nN N + 1 ≤ nN N) by omega)]
  intro t hbd hsum
  exact KappaP.N07.n07_core b (nN N) (fN N) N hb (n07_npos hN) (n07_fpos hN) (n07_nadd N)
    (nB b N) (nC b N) hB0 hBm hBt hC0 hCm hCt t hbd hsum
