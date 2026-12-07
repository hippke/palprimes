import KappaP.Statements

-- further imports: none beyond KappaP.Statements

open KappaP
open Palprimes (cK bigB)

namespace KappaP.K13
open Finset

/-! Helpers for K13. The value `vK13 b N d w = ∑_{k<m} d_k c_k + w b^m` is the value of K15. -/

/-- The value of a digit vector `d` with top weight `w`, as in K15. -/
def vK13 (b N : ℕ) (d : ℕ → ℕ) (w : ℕ) : ℕ :=
  ∑ k ∈ range (mK N), d k * cK b N k + w * b ^ mK N

/-- Digit `i` of `vK13 b N d w`, least significant first. -/
def digK13 (b N : ℕ) (d : ℕ → ℕ) (w i : ℕ) : ℕ :=
  if i < mK N then d i
  else if i < mK N + ellK N then w / b ^ (i - mK N) % b
  else if 2 * N - i < mK N then d (2 * N - i) else 0

/-- The digit list (least significant first) of `vK13 b N d w`. -/
def listK13 (b N : ℕ) (d : ℕ → ℕ) (w : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (2 * N + 1) => digK13 b N d w i)

lemma K13_m_le (N : ℕ) : mK N ≤ N := by unfold mK; omega

lemma K13_m_pos (N : ℕ) (hN : 2 ≤ N) : 0 < mK N := by unfold mK; omega

lemma K13_two_m_ell (N : ℕ) : 2 * mK N + ellK N = 2 * N + 1 := by
  have := K13_m_le N; unfold ellK; omega

lemma K13_list_length (b N : ℕ) (d : ℕ → ℕ) (w : ℕ) : (listK13 b N d w).length = 2 * N + 1 := by
  simp [listK13]

lemma K13_digK13_lt (b N : ℕ) (hb : 1 ≤ b) (d : ℕ → ℕ) (hd : ∀ k < mK N, d k < b) (w i : ℕ) :
    digK13 b N d w i < b := by
  unfold digK13
  split_ifs
  · exact hd _ ‹_›
  · exact Nat.mod_lt _ (by omega)
  · exact hd _ ‹_›
  · omega

lemma K13_digK13_low (b N : ℕ) (d : ℕ → ℕ) (w i : ℕ) (hi : i < mK N) :
    digK13 b N d w i = d i := by
  unfold digK13; rw [if_pos hi]

lemma K13_digK13_mid (b N : ℕ) (d : ℕ → ℕ) (w j : ℕ) (hj : j < ellK N) :
    digK13 b N d w (mK N + j) = w / b ^ j % b := by
  unfold digK13
  rw [if_neg (by omega), if_pos (by omega), show mK N + j - mK N = j by omega]

lemma K13_digK13_top (b N : ℕ) (d : ℕ → ℕ) (w j : ℕ) (hj : j < mK N) :
    digK13 b N d w (mK N + ellK N + j) = d (mK N - 1 - j) := by
  have h2 := K13_two_m_ell N
  unfold digK13
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

lemma K13_sum_digits (b w ℓ : ℕ) : ∑ j ∈ range ℓ, (w / b ^ j % b) * b ^ j = w % b ^ ℓ := by
  induction ℓ with
  | zero => simp [Nat.mod_one]
  | succ l ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]; ring

/-- The value of the digit list. -/
lemma K13_ofDigits (b N : ℕ) (d : ℕ → ℕ) (w : ℕ) :
    Nat.ofDigits b (listK13 b N d w) = ∑ i ∈ range (2 * N + 1), digK13 b N d w i * b ^ i := by
  rw [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.sum_ofFn]
  have : ∀ i : Fin (listK13 b N d w).length, (listK13 b N d w).get i * b ^ (i : ℕ) =
      digK13 b N d w i * b ^ (i : ℕ) := by
    intro i
    rw [List.get_eq_getElem]
    simp only [listK13, List.getElem_ofFn]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => digK13 b N d w i * b ^ i), K13_list_length]

lemma K13_val_sum (b N : ℕ) (hN : 2 ≤ N) (d : ℕ → ℕ) (w : ℕ) (hw : w < WK b N) :
    vK13 b N d w = ∑ i ∈ range (2 * N + 1), digK13 b N d w i * b ^ i := by
  have h2 := K13_two_m_ell N
  have hmN := K13_m_le N
  unfold vK13
  rw [show 2 * N + 1 = mK N + ellK N + mK N by omega, sum_range_add, sum_range_add]
  have hmid : ∑ j ∈ range (ellK N), digK13 b N d w (mK N + j) * b ^ (mK N + j) = w * b ^ mK N := by
    have : ∑ j ∈ range (ellK N), digK13 b N d w (mK N + j) * b ^ (mK N + j) =
        b ^ mK N * ∑ j ∈ range (ellK N), (w / b ^ j % b) * b ^ j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [K13_digK13_mid b N d w j (mem_range.mp hj), pow_add]; ring
    rw [this, K13_sum_digits, Nat.mod_eq_of_lt (show w < b ^ ellK N from hw)]; ring
  have htop : ∑ j ∈ range (mK N), digK13 b N d w (mK N + ellK N + j) * b ^ (mK N + ellK N + j) =
      ∑ k ∈ range (mK N), digK13 b N d w k * b ^ (2 * N - k) := by
    rw [← sum_range_reflect (fun k => digK13 b N d w k * b ^ (2 * N - k)) (mK N)]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [K13_digK13_top b N d w j hj', K13_digK13_low b N d w (mK N - 1 - j) (by omega),
      show mK N + ellK N + j = 2 * N - (mK N - 1 - j) by omega]
  rw [hmid, htop]
  have hsum : ∑ k ∈ range (mK N), d k * cK b N k =
      ∑ k ∈ range (mK N), digK13 b N d w k * cK b N k := by
    apply sum_congr rfl
    intro k hk
    rw [K13_digK13_low b N d w k (mem_range.mp hk)]
  have hc : ∀ k ∈ range (mK N), digK13 b N d w k * cK b N k =
      digK13 b N d w k * b ^ k + digK13 b N d w k * b ^ (2 * N - k) := by
    intro k hk
    have hk' := mem_range.mp hk
    unfold cK
    rw [if_pos (by omega)]; ring
  rw [hsum, sum_congr rfl hc, sum_add_distrib]
  ring

lemma K13_mod_b (b N : ℕ) (hN : 2 ≤ N) (d : ℕ → ℕ) (hd0b : d 0 < b) (w : ℕ) (hw : w < WK b N) :
    vK13 b N d w % b = d 0 := by
  rw [K13_val_sum b N hN d w hw, sum_range_succ']
  have hS : ∑ i ∈ range (2 * N), digK13 b N d w (i + 1) * b ^ (i + 1) =
      b * ∑ i ∈ range (2 * N), digK13 b N d w (i + 1) * b ^ i := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; rw [pow_succ]; ring
  rw [hS, K13_digK13_low b N d w 0 (K13_m_pos N hN), pow_zero, mul_one, add_comm,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hd0b

lemma K13_digits (b N : ℕ) (hb : 2 ≤ b) (hN : 2 ≤ N) (d : ℕ → ℕ) (hd : ∀ k < mK N, d k < b)
    (w : ℕ) (hw : w < WK b N) (hd0 : d 0 ≠ 0) :
    Nat.digits b (vK13 b N d w) = listK13 b N d w := by
  rw [K13_val_sum b N hN d w hw, ← K13_ofDigits]
  apply Nat.digits_ofDigits b (by omega)
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    exact K13_digK13_lt b N (by omega) d hd w _
  · intro h
    rw [List.getLast_eq_getElem]
    simp only [listK13, List.getElem_ofFn, List.length_ofFn]
    have h2 := K13_two_m_ell N
    have hm := K13_m_pos N hN
    have : digK13 b N d w (2 * N + 1 - 1) = d 0 := by
      unfold digK13
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
    rw [this]
    exact hd0

lemma K13_getD (b N : ℕ) (d : ℕ → ℕ) (w i : ℕ) (hi : i < 2 * N + 1) :
    (listK13 b N d w).getD i 0 = digK13 b N d w i := by
  have hl : i < (listK13 b N d w).length := by rw [K13_list_length]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [listK13, List.getElem_ofFn]

/-- The κ-palindrome `vK13 b N d w` with `d_0 ≠ 0` has `2N + 1` digits and is a κ-palindrome. -/
lemma K13_mem (b N : ℕ) (hb : 2 ≤ b) (hN : 2 ≤ N) (d : ℕ → ℕ) (hd : ∀ k < mK N, d k < b)
    (w : ℕ) (hw : w < WK b N) (hd0 : d 0 ≠ 0) :
    b ^ (2 * N) ≤ vK13 b N d w ∧ vK13 b N d w < b ^ (2 * N + 1) ∧
      KappaP.IsKappaPal b (vK13 b N d w) := by
  have hdig := K13_digits b N hb hN d hd w hw hd0
  have hlen : (Nat.digits b (vK13 b N d w)).length = 2 * N + 1 := by
    rw [hdig, K13_list_length]
  have hn0 : vK13 b N d w ≠ 0 := by
    intro h0
    rw [h0, Nat.digits_zero] at hlen
    simp at hlen
  refine ⟨?_, ?_, ?_⟩
  · have hle := Nat.base_pow_length_digits_le b (vK13 b N d w) (by omega) hn0
    rw [hlen, pow_succ] at hle
    have hb0 : 0 < b := by omega
    rw [mul_comm] at hle
    exact Nat.le_of_mul_le_mul_left hle hb0
  · have hlt := Nat.lt_base_pow_length_digits (m := vK13 b N d w) (by omega : 1 < b)
    rwa [hlen] at hlt
  · unfold KappaP.IsKappaPal
    rw [hdig, K13_list_length]
    intro i hi
    have hi' : i < mK N := hi
    have h2 := K13_two_m_ell N
    have hmN := K13_m_le N
    rw [K13_getD b N d w i (by omega), K13_getD b N d w _ (by omega),
      K13_digK13_low b N d w i hi']
    unfold digK13
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1
    omega

end KappaP.K13

open KappaP KappaP.K13 Finset in
theorem KappaP.itemK13 : KappaP.ItemK13 := by
  intro h15 b N n g hb hN hne hcop
  obtain ⟨d, w, hd, hw, hn⟩ := h15 b N n g hne
  have hnv : n = vK13 b N d w := hn
  have hm := K13_m_pos N (by omega)
  have hd0b : d 0 < b := hd 0 hm
  have hmodn : n % b = d 0 := by
    rw [hnv]; exact K13_mod_b b N (by omega) d hd0b w hw
  have hd0 : d 0 ≠ 0 := by
    intro h0
    have hbn : b ∣ n := Nat.dvd_of_mod_eq_zero (by rw [hmodn, h0])
    have hB : b ∣ bigB b := by
      unfold bigB
      exact Nat.dvd_sub (dvd_pow_self b (by norm_num)) dvd_rfl
    have h1 : b ∣ 1 := by
      have := Nat.dvd_gcd hbn hB
      rwa [hcop.gcd_eq_one] at this
    have := Nat.le_of_dvd (by norm_num) h1
    omega
  obtain ⟨hlo, hhi, hpal⟩ := K13_mem b N (by omega) (by omega) d hd w hw hd0
  subst hnv
  unfold kpiStar
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨hlo, hhi⟩, hpal, hcop⟩
