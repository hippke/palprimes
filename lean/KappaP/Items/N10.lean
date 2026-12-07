import KappaP.Statements

namespace KappaP.N10
open Finset

/-- Scaling of the linear form by a natural constant. -/
lemma uform_const_mul (c : ℕ) (C : ℕ → ℕ) {K M : ℕ} (u : Fin M → Fin K → ℤ) :
    KappaP.uform (fun j => c * C j) u = (c : ℤ) * KappaP.uform C u := by
  simp only [KappaP.uform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma sum_range_blocks (φ : ℕ → ℤ) (a M K : ℕ) :
    ∑ m ∈ range M, ∑ i ∈ range K, φ (a + m * K + i) = ∑ j ∈ range (M * K), φ (a + j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc]

lemma sum_blocks_eq_Ico (φ : ℕ → ℤ) (a M K : ℕ) :
    ∑ m : Fin M, ∑ i : Fin K, φ (a + m * K + i) = ∑ k ∈ Ico a (a + M * K), φ k := by
  rw [Fin.sum_univ_eq_sum_range (fun m => ∑ i : Fin K, φ (a + m * K + i))]
  rw [Finset.sum_congr rfl (fun m _ => Fin.sum_univ_eq_sum_range (fun i => φ (a + m * K + i)) K)]
  rw [sum_range_blocks, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]

lemma sum_blocks_eq_Ico' (φ : ℕ → ℤ) (a M K : ℕ) :
    ∑ m : Fin M, ∑ i : Fin K, φ (a + (m * K + i)) = ∑ k ∈ Ico a (a + M * K), φ k := by
  simp only [← add_assoc]
  exact sum_blocks_eq_Ico φ a M K

/-- A block bound for `uform` with nonnegative weights. -/
lemma uform_le_sum (H K M : ℕ) (C : ℕ → ℕ) (u : Fin M → Fin K → ℤ) (hu : u ∈ KappaP.ubox H K M) :
    |KappaP.uform C u| ≤ (H : ℤ) * ∑ m : Fin M, ∑ i : Fin K, ((C (m * K + i) : ℕ) : ℤ) := by
  simp only [KappaP.ubox, Fintype.mem_piFinset] at hu
  have hbox : ∀ m i, |u m i| ≤ (H : ℤ) := by
    intro m i
    have h := hu m
    simp only [B3Block.box, Fintype.mem_piFinset, Finset.mem_Icc] at h
    exact abs_le.2 (h i)
  have h1 : |KappaP.uform C u| ≤ ∑ m : Fin M, ∑ i : Fin K, |u m i| * ((C (m * K + i) : ℕ) : ℤ) := by
    unfold KappaP.uform
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, Nat.abs_cast]
  have h2 : ∑ m : Fin M, ∑ i : Fin K, |u m i| * ((C (m * K + i) : ℕ) : ℤ) ≤
      (H : ℤ) * ∑ m : Fin M, ∑ i : Fin K, ((C (m * K + i) : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hbox m i) (by positivity)
  exact h1.trans h2

/-- The coefficients of the core in the block: `cK b n (n - M K + j) = b^(n-MK) (b^j + b^(2MK-j))`. -/
lemma cK_block (b n M K m i : ℕ) (hMK : M * K ≤ n) (hm : m < M) (hi : i < K) :
    Palprimes.cK b n (n - M * K + (m * K + i)) =
      b ^ (n - M * K) * (b ^ (m * K + i) + b ^ (2 * (M * K) - (m * K + i))) := by
  have hj : m * K + i < M * K := by
    have h1 : (m + 1) * K ≤ M * K := Nat.mul_le_mul_right K hm
    have h2 : (m + 1) * K = m * K + K := by ring
    omega
  unfold Palprimes.cK
  rw [if_pos (by omega), mul_add, ← pow_add, ← pow_add]
  have e2 : 2 * n - (n - M * K + (m * K + i)) = (n - M * K) + (2 * (M * K) - (m * K + i)) := by
    omega
  rw [e2]

/-- The linear form of the core is `b^(n-MK)` times the palindrome form. -/
lemma uform_eq_palW (b n M K : ℕ) (u : Fin M → Fin K → ℤ) (hMK : M * K ≤ n) :
    KappaP.uform (fun j => Palprimes.cK b n (n - M * K + j)) u =
      (b : ℤ) ^ (n - M * K) * KappaP.palW b u := by
  simp only [KappaP.palW, KappaP.uform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  rw [cK_block b n M K m i hMK m.2 i.2]
  push_cast
  ring

/-- The core block sum in `ℕ`: `∑_{k ∈ [g, n)} cK b n k < b^n + b^(2n+1-g)`. -/
lemma cK_sum_lt (b n g : ℕ) (hb : 2 ≤ b) (hg : g ≤ n) :
    ∑ k ∈ Ico g n, Palprimes.cK b n k < b ^ n + b ^ (2 * n + 1 - g) := by
  have h1 : ∀ k ∈ Ico g n, Palprimes.cK b n k = b ^ k + b ^ (2 * n - k) := by
    intro k hk
    have hk' := (mem_Ico.1 hk).2
    unfold Palprimes.cK
    rw [if_pos hk']
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hA : ∑ k ∈ Ico g n, b ^ k < b ^ n := Nat.geomSum_lt hb (fun i hi => (mem_Ico.1 hi).2)
  have hR := Finset.sum_Ico_reflect (fun i => b ^ i) g (show n ≤ 2 * n + 1 by omega)
  have hB : ∑ k ∈ Ico g n, b ^ (2 * n - k) < b ^ (2 * n + 1 - g) := by
    rw [hR]
    exact Nat.geomSum_lt hb (fun i hi => (mem_Ico.1 hi).2)
  exact add_lt_add hA hB

end KappaP.N10

open KappaP KappaP.N10 Finset in
theorem KappaP.itemN10 : KappaP.ItemN10 := by
  intro b H K M N u s s' hb hH hN hMK hu hs hq
  have hfN : fN N ≤ N := by unfold fN; omega
  have hNfn : N = fN N + nN N := by unfold nN; omega
  have hn4 : 4 ≤ nN N := by omega
  have hexp : 2 * N + 1 - fN N = fN N + (2 * nN N + 1) := by omega
  have hg4 : 4 ≤ nN N - M * K := by omega
  have hMKn : M * K ≤ nN N := by omega
  have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
  have hb3 : (3 : ℤ) ≤ (b : ℤ) := by omega
  have hbf : (0 : ℤ) < (b : ℤ) ^ fN N := by positivity
  have hHZ : (H : ℤ) ≤ ((b : ℤ) - 1) ^ 2 * ((b : ℤ) + 1) := by
    have h : ((H : ℕ) : ℤ) ≤ (((b - 1) ^ 2 * (b + 1) : ℕ) : ℤ) := by exact_mod_cast hH
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b)] at h
    push_cast at h
    linarith
  have hBB0 : (0 : ℤ) ≤ ((b : ℤ) - 1) ^ 2 * ((b : ℤ) + 1) := by positivity
  -- the frequency as three terms
  have key : freqN b N K M ((u, s), s') =
      (b : ℤ) ^ fN N * KappaP.uform (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u
        + s * 1 + s' * (b : ℤ) ^ (2 * N + 1 - fN N) := by
    simp only [freqN]
    rw [uform_const_mul (b ^ fN N) (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u]
    push_cast
    ring
  rw [key] at hq
  rw [hexp, pow_add] at hq
  -- `s` is divisible by `b^f`
  have hdvd : (b : ℤ) ^ fN N ∣ s := ⟨-(KappaP.uform (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u
      + s' * (b : ℤ) ^ (2 * nN N + 1)), by linear_combination hq⟩
  have hVle : (VN b N : ℤ) ≤ (b : ℤ) ^ fN N := by
    have : VN b N ≤ b ^ fN N := by
      unfold VN
      exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ 1)
    exact_mod_cast this
  obtain ⟨t, ht⟩ := hdvd
  have hs0 : s = 0 := by
    have habs : |s| = (b : ℤ) ^ fN N * |t| := by rw [ht, abs_mul, abs_of_pos hbf]
    have ht0 : t = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs hne
      have h2 : (b : ℤ) ^ fN N ≤ (b : ℤ) ^ fN N * |t| := le_mul_of_one_le_right hbf.le h1
      linarith
    rw [ht, ht0, mul_zero]
  subst hs0
  -- cancel `b^f`
  have hWs : (b : ℤ) ^ fN N * (KappaP.uform (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u
      + s' * (b : ℤ) ^ (2 * nN N + 1)) = 0 := by linear_combination hq
  have hW1 : KappaP.uform (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u
      + s' * (b : ℤ) ^ (2 * nN N + 1) = 0 :=
    (mul_eq_zero.1 hWs).resolve_left hbf.ne'
  -- the block sum is small
  have h1 := uform_le_sum H K M (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u hu
  have h2 : ∑ m : Fin M, ∑ i : Fin K, ((Palprimes.cK b (nN N) (nN N - M * K + (m * K + i)) : ℕ) : ℤ)
      = ∑ k ∈ Ico (nN N - M * K) (nN N), ((Palprimes.cK b (nN N) k : ℕ) : ℤ) := by
    have h := sum_blocks_eq_Ico' (fun k => ((Palprimes.cK b (nN N) k : ℕ) : ℤ)) (nN N - M * K) M K
    rw [Nat.sub_add_cancel hMKn] at h
    exact h
  have hS0 : (0 : ℤ) ≤ ∑ k ∈ Ico (nN N - M * K) (nN N), ((Palprimes.cK b (nN N) k : ℕ) : ℤ) :=
    Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have hSb : ∑ k ∈ Ico (nN N - M * K) (nN N), ((Palprimes.cK b (nN N) k : ℕ) : ℤ)
      < (b : ℤ) ^ nN N + (b : ℤ) ^ (2 * nN N + 1 - (nN N - M * K)) := by
    have h := (Nat.cast_lt (α := ℤ)).2 (cK_sum_lt b (nN N) (nN N - M * K) (by omega) (by omega))
    push_cast at h
    exact h
  have hX : (b : ℤ) ^ nN N ≤ (b : ℤ) ^ (2 * nN N - 3) := pow_le_pow_right₀ hb1 (by omega)
  have hX2 : (b : ℤ) ^ (2 * nN N + 1 - (nN N - M * K)) ≤ (b : ℤ) ^ (2 * nN N - 3) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hXpos : (0 : ℤ) < (b : ℤ) ^ (2 * nN N - 3) := by positivity
  have hpow : (b : ℤ) ^ (2 * nN N + 1) = (b : ℤ) ^ (2 * nN N - 3) * (b : ℤ) ^ 4 := by
    rw [← pow_add]; congr 1; omega
  have h4 : 2 * (((b : ℤ) - 1) ^ 2 * ((b : ℤ) + 1)) < (b : ℤ) ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hb3) (sq_nonneg (b : ℤ))]
  have hWb : |KappaP.uform (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u|
      < (b : ℤ) ^ (2 * nN N + 1) := by
    calc |KappaP.uform (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u|
        ≤ (H : ℤ) * ∑ m : Fin M, ∑ i : Fin K, ((Palprimes.cK b (nN N) (nN N - M * K + (m * K + i)) : ℕ) : ℤ) := h1
      _ = (H : ℤ) * ∑ k ∈ Ico (nN N - M * K) (nN N), ((Palprimes.cK b (nN N) k : ℕ) : ℤ) := by rw [h2]
      _ ≤ ((b : ℤ) - 1) ^ 2 * ((b : ℤ) + 1) * ∑ k ∈ Ico (nN N - M * K) (nN N), ((Palprimes.cK b (nN N) k : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right hHZ hS0
      _ ≤ ((b : ℤ) - 1) ^ 2 * ((b : ℤ) + 1) * ((b : ℤ) ^ nN N + (b : ℤ) ^ (2 * nN N + 1 - (nN N - M * K))) :=
          mul_le_mul_of_nonneg_left hSb.le hBB0
      _ ≤ ((b : ℤ) - 1) ^ 2 * ((b : ℤ) + 1) * (2 * (b : ℤ) ^ (2 * nN N - 3)) :=
          mul_le_mul_of_nonneg_left (by linarith [hX, hX2]) hBB0
      _ < (b : ℤ) ^ (2 * nN N - 3) * (b : ℤ) ^ 4 := by
          have := mul_lt_mul_of_pos_left h4 hXpos
          nlinarith [this]
      _ = (b : ℤ) ^ (2 * nN N + 1) := hpow.symm
  -- the frequency vanishes: the block form is zero, then s' = 0
  have hdvdW : (b : ℤ) ^ (2 * nN N + 1) ∣ KappaP.uform (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u :=
    ⟨-s', by linear_combination hW1⟩
  have hW0 : KappaP.uform (fun j => Palprimes.cK b (nN N) (nN N - M * K + j)) u = 0 :=
    Int.eq_zero_of_abs_lt_dvd hdvdW hWb
  have hs'0 : (b : ℤ) ^ (2 * nN N + 1) * s' = 0 := by linear_combination hW1 - hW0
  have hs'0' : s' = 0 := (mul_eq_zero.1 hs'0).resolve_left (by positivity)
  -- the palindrome form vanishes
  have hpal : (b : ℤ) ^ (nN N - M * K) * KappaP.palW b u = 0 := by
    rw [← uform_eq_palW b (nN N) M K u hMKn]
    exact hW0
  have hpal' : KappaP.palW b u = 0 := (mul_eq_zero.1 hpal).resolve_left (by positivity)
  exact ⟨rfl, hs'0', hpal'⟩
