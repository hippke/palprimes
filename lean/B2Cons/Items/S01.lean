import B2Cons.Statements

namespace B2Cons.S01

open Finset

/-- Splitting `apVal` into the low part `u`, the palindrome `c` and the high part `h`. -/
lemma apVal_eq (n m : ℕ) (t : Idx n m) :
    apVal n m t = (1 + 2 * ((t.2.1.1 : ℕ) + (t.2.1.2 : ℕ))) +
      2 ^ (m + 2) * (Palprimes.palVal 2 n t.1 + 2 ^ (2 * n + 1) * (2 ^ (m + 1) + ((t.2.2.1 : ℕ) + (t.2.2.2 : ℕ)))) := by
  have h : 2 ^ (2 * n + m + 3) = 2 ^ (m + 2) * 2 ^ (2 * n + 1) := by
    rw [← pow_add]; congr 1; omega
  unfold apVal
  rw [h]
  ring

lemma palVal_lt (n : ℕ) (d : Palprimes.DigVec 2 n) : Palprimes.palVal 2 n d < 2 ^ (2 * n + 1) := by
  rw [← Palprimes.ofDigits_palList]
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := Palprimes.palList 2 n d) (by norm_num) ?_
  · rwa [Palprimes.length_palList] at h
  · intro x hx
    unfold Palprimes.palList at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact Palprimes.extDig_lt' (by norm_num) d _

lemma u_lt (m a b : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) : 1 + 2 * (a + b) < 2 ^ (m + 2) := by
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  rw [h4]
  omega

/-- `palVal` as a sum over `range` (digit `k` is `extDig d k`). -/
lemma palVal_range (n : ℕ) (d : Palprimes.DigVec 2 n) :
    Palprimes.palVal 2 n d = ∑ k ∈ range (n + 1), Palprimes.extDig d k * Palprimes.cK 2 n k := by
  have := Fin.sum_univ_eq_sum_range (fun k => Palprimes.extDig d k * Palprimes.cK 2 n k) (n + 1)
  rw [← this]
  unfold Palprimes.palVal
  apply Finset.sum_congr rfl
  intro k _
  rw [Palprimes.extDig, dite_eq_left k.isLt]

/-- Sums of `0/1` digits against `2^k` stay below `2^M`. -/
lemma sum_lt_pow (M : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) : ∑ k ∈ range M, f k * 2 ^ k < 2 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : f M * 2 ^ M ≤ 1 * 2 ^ M := Nat.mul_le_mul_right _ (hf M)
    omega

/-- Binary digits of `w` below `2^ℓ` add up to `w mod 2^ℓ`. -/
lemma digsum (w ℓ : ℕ) : ∑ j ∈ range ℓ, (w / 2 ^ j % 2) * 2 ^ j = w % 2 ^ ℓ := by
  induction ℓ with
  | zero => simp [Nat.mod_one]
  | succ l ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]; ring

/-- The digit `k` of the palindrome: bit `m+1-k` of `h` for `k < m+2`, the core digit `k-(m+2)` otherwise. -/
def Edig (n m h : ℕ) (d : Palprimes.DigVec 2 n) (k : ℕ) : ℕ :=
  if k < m + 2 then (h / 2 ^ (m + 1 - k)) % 2 else Palprimes.extDig d (k - (m + 2))

lemma Edig_lt (n m h : ℕ) (d : Palprimes.DigVec 2 n) (k : ℕ) : Edig n m h d k < 2 := by
  unfold Edig
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · exact Palprimes.extDig_lt' (by norm_num) d _

/-- The digit vector of the palindrome with `2(n+m+2)+1` bits. -/
def edig (n m h : ℕ) (d : Palprimes.DigVec 2 n) : Palprimes.DigVec 2 (n + m + 2) :=
  fun k => ⟨Edig n m h d k, Edig_lt n m h d k⟩

lemma edig_zero (n m h : ℕ) (d : Palprimes.DigVec 2 n) (hh1 : 2 ^ (m + 1) ≤ h) (hh2 : h < 2 ^ (m + 2)) :
    ((edig n m h d) 0 : ℕ) ≠ 0 := by
  have hdiv : h / 2 ^ (m + 1) = 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [one_mul]; exact hh1
    · rw [show (1 + 1) * 2 ^ (m + 1) = 2 ^ (m + 2) by ring]; exact hh2
  have h0 : Edig n m h d 0 = 1 := by
    unfold Edig
    rw [ite_eq_left (by omega), Nat.sub_zero, hdiv]
  show Edig n m h d 0 ≠ 0
  rw [h0]
  norm_num

/-- The palindrome value splits into the part of the low `m+2` digits and the core part. -/
lemma palVal_edig (n m h : ℕ) (d : Palprimes.DigVec 2 n) :
    Palprimes.palVal 2 (n + m + 2) (edig n m h d) =
      (∑ k ∈ range (m + 2), Edig n m h d k * Palprimes.cK 2 (n + m + 2) k) +
        2 ^ (m + 2) * Palprimes.palVal 2 n d := by
  have hs : Palprimes.palVal 2 (n + m + 2) (edig n m h d) =
      ∑ k ∈ range (n + m + 2 + 1), Edig n m h d k * Palprimes.cK 2 (n + m + 2) k := by
    unfold Palprimes.palVal
    exact Fin.sum_univ_eq_sum_range (fun k => Edig n m h d k * Palprimes.cK 2 (n + m + 2) k) (n + m + 2 + 1)
  rw [hs, show n + m + 2 + 1 = (m + 2) + (n + 1) by omega, sum_range_add, palVal_range, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hE : Edig n m h d (m + 2 + i) = Palprimes.extDig d i := by
    unfold Edig
    rw [ite_eq_right (show ¬ (m + 2 + i < m + 2) by omega), show m + 2 + i - (m + 2) = i by omega]
  have hc : Palprimes.cK 2 (n + m + 2) (m + 2 + i) = 2 ^ (m + 2) * Palprimes.cK 2 n i := by
    unfold Palprimes.cK
    rcases lt_or_eq_of_le (show i ≤ n by omega) with h1 | h1
    · rw [ite_eq_left (show m + 2 + i < n + m + 2 by omega), ite_eq_left h1,
        show 2 * (n + m + 2) - (m + 2 + i) = (m + 2) + (2 * n - i) by omega]
      rw [pow_add, pow_add]
      ring
    · rw [h1, ite_eq_right (show ¬ (m + 2 + n < n + m + 2) by omega), ite_eq_right (show ¬ (n < n) by omega)]
      ring
  rw [hE, hc]
  ring

/-- The high digits: the reflected bits of `h` give `2^(2n+m+3) h`. -/
lemma part_high (n m h : ℕ) (d : Palprimes.DigVec 2 n) (hh2 : h < 2 ^ (m + 2)) :
    ∑ k ∈ range (m + 2), Edig n m h d k * 2 ^ (2 * (n + m + 2) - k) = 2 ^ (2 * n + m + 3) * h := by
  calc ∑ k ∈ range (m + 2), Edig n m h d k * 2 ^ (2 * (n + m + 2) - k)
      = ∑ k ∈ range (m + 2), (fun j => (h / 2 ^ j % 2) * 2 ^ (2 * n + m + 3 + j)) (m + 2 - 1 - k) := by
        apply sum_congr rfl
        intro k hk
        rw [mem_range] at hk
        have e1 : m + 2 - 1 - k = m + 1 - k := by omega
        have e2 : 2 * (n + m + 2) - k = 2 * n + m + 3 + (m + 1 - k) := by omega
        unfold Edig
        rw [ite_eq_left (show k < m + 2 by omega), e1, e2]
    _ = ∑ j ∈ range (m + 2), (fun j => (h / 2 ^ j % 2) * 2 ^ (2 * n + m + 3 + j)) j :=
        Finset.sum_range_reflect (fun j => (h / 2 ^ j % 2) * 2 ^ (2 * n + m + 3 + j)) (m + 2)
    _ = ∑ j ∈ range (m + 2), (h / 2 ^ j % 2) * (2 ^ (2 * n + m + 3) * 2 ^ j) := by
        apply sum_congr rfl
        intro j _
        dsimp only
        ring
    _ = 2 ^ (2 * n + m + 3) * ∑ j ∈ range (m + 2), (h / 2 ^ j % 2) * 2 ^ j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
    _ = 2 ^ (2 * n + m + 3) * h := by
        rw [digsum, Nat.mod_eq_of_lt hh2]

/-- The low-plus-high part of the palindrome sum. -/
lemma part_sum (n m h : ℕ) (d : Palprimes.DigVec 2 n) (hh2 : h < 2 ^ (m + 2)) :
    ∑ k ∈ range (m + 2), Edig n m h d k * Palprimes.cK 2 (n + m + 2) k =
      (∑ k ∈ range (m + 2), Edig n m h d k * 2 ^ k) + 2 ^ (2 * n + m + 3) * h := by
  have hc : ∀ k ∈ range (m + 2), Edig n m h d k * Palprimes.cK 2 (n + m + 2) k =
      Edig n m h d k * 2 ^ k + Edig n m h d k * 2 ^ (2 * (n + m + 2) - k) := by
    intro k hk
    rw [mem_range] at hk
    unfold Palprimes.cK
    rw [ite_eq_left (show k < n + m + 2 by omega)]
    ring
  rw [sum_congr rfl hc, sum_add_distrib, part_high n m h d hh2]

/-- The value of the palindrome with digits `edig`: low part below `2^(m+2)` plus `2^(m+2) (c + 2^(2n+1) h)`. -/
lemma palVal_edig_eq (n m h : ℕ) (d : Palprimes.DigVec 2 n) (hh2 : h < 2 ^ (m + 2)) :
    Palprimes.palVal 2 (n + m + 2) (edig n m h d) =
      (∑ k ∈ range (m + 2), Edig n m h d k * 2 ^ k) +
        2 ^ (m + 2) * (Palprimes.palVal 2 n d + 2 ^ (2 * n + 1) * h) := by
  rw [palVal_edig, part_sum n m h d hh2]
  have hP : 2 ^ (2 * n + m + 3) = 2 ^ (m + 2) * 2 ^ (2 * n + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hP]
  ring

/-- Two-sided bounds for `u + P (c + Q h)` with `P = 2^(m+2)`, `Q = 2^(2n+1)`. -/
lemma range_bounds (n m u c h : ℕ) (hu : u < 2 ^ (m + 2)) (hc : c < 2 ^ (2 * n + 1))
    (hh1 : 2 ^ (m + 1) ≤ h) (hh2 : h < 2 ^ (m + 2)) :
    2 ^ (2 * (n + m + 2)) ≤ u + 2 ^ (m + 2) * (c + 2 ^ (2 * n + 1) * h) ∧
      u + 2 ^ (m + 2) * (c + 2 ^ (2 * n + 1) * h) < 2 ^ (2 * (n + m + 2) + 1) := by
  have e1 : 2 ^ (2 * (n + m + 2)) = 2 ^ (m + 2) * 2 ^ (2 * n + 1) * 2 ^ (m + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e2 : 2 ^ (2 * (n + m + 2) + 1) = 2 ^ (m + 2) * 2 ^ (2 * n + 1) * 2 ^ (m + 2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e1, e2]
  have hlo : 2 ^ (m + 2) * 2 ^ (2 * n + 1) * 2 ^ (m + 1) ≤ 2 ^ (m + 2) * (2 ^ (2 * n + 1) * h) := by
    have := Nat.mul_le_mul_left (2 ^ (2 * n + 1)) hh1
    have := Nat.mul_le_mul_left (2 ^ (m + 2)) this
    nlinarith
  have hX : c + 2 ^ (2 * n + 1) * h + 1 ≤ 2 ^ (2 * n + 1) * 2 ^ (m + 2) := by
    have := Nat.mul_le_mul_left (2 ^ (2 * n + 1)) (show h + 1 ≤ 2 ^ (m + 2) by omega)
    nlinarith
  have hhi : 2 ^ (m + 2) * (c + 2 ^ (2 * n + 1) * h + 1) ≤ 2 ^ (m + 2) * (2 ^ (2 * n + 1) * 2 ^ (m + 2)) :=
    Nat.mul_le_mul_left _ hX
  constructor
  · nlinarith
  · nlinarith

lemma div_helper (r X P : ℕ) (hr : r < P) (hP : 0 < P) : (r + P * X) / P = X := by
  rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hr, zero_add]


/-- The palindrome `w` with the same bits above `m+2` as `u + 2^(m+2) (c + 2^(2n+1) h)`. -/
lemma main_aux (n m u h : ℕ) (d : Palprimes.DigVec 2 n) (hodd : u % 2 = 1) (hu : u < 2 ^ (m + 2))
    (hc : Palprimes.palVal 2 n d < 2 ^ (2 * n + 1)) (hh1 : 2 ^ (m + 1) ≤ h) (hh2 : h < 2 ^ (m + 2)) :
    2 ^ (2 * (n + m + 2)) ≤ u + 2 ^ (m + 2) * (Palprimes.palVal 2 n d + 2 ^ (2 * n + 1) * h) ∧
    u + 2 ^ (m + 2) * (Palprimes.palVal 2 n d + 2 ^ (2 * n + 1) * h) < 2 ^ (2 * (n + m + 2) + 1) ∧
    ¬ 2 ∣ u + 2 ^ (m + 2) * (Palprimes.palVal 2 n d + 2 ^ (2 * n + 1) * h) ∧
    ∃ w : ℕ, BinPal w ∧ 2 ^ (2 * (n + m + 2)) ≤ w ∧ w < 2 ^ (2 * (n + m + 2) + 1) ∧
      (u + 2 ^ (m + 2) * (Palprimes.palVal 2 n d + 2 ^ (2 * n + 1) * h)) / 2 ^ (m + 2) = w / 2 ^ (m + 2) := by
  have hw := range_bounds n m u (Palprimes.palVal 2 n d) h hu hc hh1 hh2
  have hLo : ∑ k ∈ range (m + 2), Edig n m h d k * 2 ^ k < 2 ^ (m + 2) :=
    sum_lt_pow (m + 2) (fun k => Edig n m h d k) (fun k => by have := Edig_lt n m h d k; omega)
  have hP : (0 : ℕ) < 2 ^ (m + 2) := by positivity
  have h2P : 2 ∣ 2 ^ (m + 2) := dvd_pow_self 2 (by omega)
  refine ⟨hw.1, hw.2, ?_, ?_⟩
  · have := Dvd.dvd.mul_right h2P (Palprimes.palVal 2 n d + 2 ^ (2 * n + 1) * h)
    omega
  · refine ⟨Palprimes.palVal 2 (n + m + 2) (edig n m h d), ?_, ?_, ?_, ?_⟩
    · unfold BinPal
      rw [Palprimes.digits_palVal 2 (n + m + 2) (le_refl 2) (edig n m h d) (edig_zero n m h d hh1 hh2)]
      exact Palprimes.palList_reverse 2 (n + m + 2) (edig n m h d)
    · rw [palVal_edig_eq n m h d hh2]
      exact (range_bounds n m _ _ h hLo hc hh1 hh2).1
    · rw [palVal_edig_eq n m h d hh2]
      exact (range_bounds n m _ _ h hLo hc hh1 hh2).2
    · rw [palVal_edig_eq n m h d hh2, div_helper u _ _ hu hP, div_helper _ _ _ hLo hP]

end B2Cons.S01

open Finset in
theorem B2Cons.itemS01 : B2Cons.ItemS01 := by
  intro n m t
  have hh1 : 2 ^ (m + 1) ≤ 2 ^ (m + 1) + ((t.2.2.1 : ℕ) + (t.2.2.2 : ℕ)) := by omega
  have hh2 : 2 ^ (m + 1) + ((t.2.2.1 : ℕ) + (t.2.2.2 : ℕ)) < 2 ^ (m + 2) := by
    have e1 : (2 : ℕ) ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    have e2 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
    have := t.2.2.1.isLt
    have := t.2.2.2.isLt
    omega
  rw [B2Cons.S01.apVal_eq]
  exact B2Cons.S01.main_aux n m _ _ t.1 (by omega) (B2Cons.S01.u_lt m _ _ t.2.1.1.isLt t.2.1.2.isLt)
    (B2Cons.S01.palVal_lt n t.1) hh1 hh2
