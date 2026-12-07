import KappaP.Statements

namespace KappaP.N11
open Finset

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

/-- The block sum of the core coefficients is below `b^(2n+1)`. -/
lemma block_sum_le (b n M K : ℕ) (hb : 3 ≤ b) :
    ∑ k ∈ Ico (n - M * K) n, ((Palprimes.cK b n k : ℕ) : ℤ) ≤ (b : ℤ) ^ (2 * n + 1) := by
  have hlt := Omega3.L08.l8_csum b n (by omega) (Ico (n - M * K) n)
    (fun k hk => mem_range.2 (mem_Ico.1 hk).2)
  have hcast : ∑ k ∈ Ico (n - M * K) n, ((Palprimes.cK b n k : ℕ) : ℤ) =
      ((∑ k ∈ Ico (n - M * K) n, Palprimes.cK b n k : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
  rw [hcast]
  exact_mod_cast hlt.le

/-- Bound of the block product with the weight `b^f * cK b n`, blocks flush against the centre. -/
lemma uform_bound (b n H K M f : ℕ) (hb : 3 ≤ b) (u : Fin M → Fin K → ℤ)
    (hu : u ∈ KappaP.ubox H K M) (hMK : M * K ≤ n) :
    |KappaP.uform (fun j => b ^ f * Palprimes.cK b n (n - M * K + j)) u| ≤
      (H : ℤ) * (b : ℤ) ^ (f + (2 * n + 1)) := by
  have h1 := uform_le_sum H K M (fun j => b ^ f * Palprimes.cK b n (n - M * K + j)) u hu
  have h2 : ∑ m : Fin M, ∑ i : Fin K, ((b ^ f * Palprimes.cK b n (n - M * K + (m * K + i)) : ℕ) : ℤ)
      = (b : ℤ) ^ f * ∑ k ∈ Ico (n - M * K) n, ((Palprimes.cK b n k : ℕ) : ℤ) := by
    have h := sum_blocks_eq_Ico' (fun k => ((b ^ f * Palprimes.cK b n k : ℕ) : ℤ)) (n - M * K) M K
    rw [Nat.sub_add_cancel hMK] at h
    rw [h, Finset.mul_sum]
    simp only [Nat.cast_mul, Nat.cast_pow]
  have h3 := block_sum_le b n M K hb
  have hH : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg H
  have hb0 : (0 : ℤ) ≤ (b : ℤ) ^ f := by positivity
  calc |KappaP.uform (fun j => b ^ f * Palprimes.cK b n (n - M * K + j)) u|
      ≤ (H : ℤ) * ∑ m : Fin M, ∑ i : Fin K, ((b ^ f * Palprimes.cK b n (n - M * K + (m * K + i)) : ℕ) : ℤ) := h1
    _ = (H : ℤ) * ((b : ℤ) ^ f * ∑ k ∈ Ico (n - M * K) n, ((Palprimes.cK b n k : ℕ) : ℤ)) := by rw [h2]
    _ ≤ (H : ℤ) * ((b : ℤ) ^ f * (b : ℤ) ^ (2 * n + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hb0) hH
    _ = (H : ℤ) * (b : ℤ) ^ (f + (2 * n + 1)) := by ring

end KappaP.N11

open Finset in
theorem KappaP.itemN11 : KappaP.ItemN11 := by
  intro b H K M N S hb hN hMK hS q hq
  obtain ⟨⟨u, s⟩, s'⟩ := q
  simp only [Finset.mem_product] at hq
  obtain ⟨⟨hu, hs⟩, hs'⟩ := hq
  have hs0 : |s| ≤ (S : ℤ) := by
    simp only [KappaP.sint, Finset.mem_Icc] at hs
    exact abs_le.2 hs
  have hs0' : |s'| ≤ (S : ℤ) := by
    simp only [KappaP.sint, Finset.mem_Icc] at hs'
    exact abs_le.2 hs'
  have hfN : KappaP.fN N ≤ N := by unfold KappaP.fN; omega
  have hMK' : M * K ≤ KappaP.nN N := by omega
  have hH : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg H
  have hx0 : (0 : ℤ) ≤ (b : ℤ) ^ (2 * N + 1) := by positivity
  -- the block part
  have hA := KappaP.N11.uform_bound b (KappaP.nN N) H K M (KappaP.fN N) hb u hu hMK'
  have hexp1 : KappaP.fN N + (2 * KappaP.nN N + 1) ≤ 2 * N + 1 := by unfold KappaP.nN; omega
  have hpow1 : (b : ℤ) ^ (KappaP.fN N + (2 * KappaP.nN N + 1)) ≤ (b : ℤ) ^ (2 * N + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < b) hexp1
  have hA' : |KappaP.uform (fun j => b ^ KappaP.fN N * Palprimes.cK b (KappaP.nN N) (KappaP.nN N - M * K + j)) u|
      ≤ (H : ℤ) * (b : ℤ) ^ (2 * N + 1) :=
    hA.trans (mul_le_mul_of_nonneg_left hpow1 hH)
  -- the two ends
  have hS1 : S < KappaP.VN b N := by omega
  have hSB : S * b ^ (2 * N + 1 - KappaP.fN N) ≤ b ^ (2 * N + 1) := by
    calc S * b ^ (2 * N + 1 - KappaP.fN N) ≤ KappaP.VN b N * b ^ (2 * N + 1 - KappaP.fN N) := by gcongr
      _ = b ^ (KappaP.fN N - 1 + (2 * N + 1 - KappaP.fN N)) := by unfold KappaP.VN; rw [pow_add]
      _ ≤ b ^ (2 * N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hSBz : (S : ℤ) * ((b ^ (2 * N + 1 - KappaP.fN N) : ℕ) : ℤ) ≤ (b : ℤ) ^ (2 * N + 1) := by
    exact_mod_cast hSB
  have hB1 : (1 : ℤ) ≤ ((b ^ (2 * N + 1 - KappaP.fN N) : ℕ) : ℤ) := by
    have : 1 ≤ b ^ (2 * N + 1 - KappaP.fN N) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hSle : (S : ℤ) ≤ (S : ℤ) * ((b ^ (2 * N + 1 - KappaP.fN N) : ℕ) : ℤ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg S) hB1
  have hsB : |s' * ((b ^ (2 * N + 1 - KappaP.fN N) : ℕ) : ℤ)| ≤ (b : ℤ) ^ (2 * N + 1) := by
    rw [abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hs0' (Nat.cast_nonneg _)).trans hSBz
  have hs1 : |s * 1| ≤ (b : ℤ) ^ (2 * N + 1) := by
    rw [mul_one]
    exact hs0.trans (hSle.trans hSBz)
  -- assemble
  have key : KappaP.freqN b N K M ((u, s), s') =
      (KappaP.uform (fun j => b ^ KappaP.fN N * Palprimes.cK b (KappaP.nN N) (KappaP.nN N - M * K + j)) u
        + s * 1) + s' * ((b ^ (2 * N + 1 - KappaP.fN N) : ℕ) : ℤ) := rfl
  have hZ : |KappaP.freqN b N K M ((u, s), s')| ≤ 10000 * ((H : ℤ) + 1) * (b : ℤ) ^ (2 * N + 1) := by
    rw [key]
    have t1 := abs_add_le (KappaP.uform (fun j => b ^ KappaP.fN N * Palprimes.cK b (KappaP.nN N)
      (KappaP.nN N - M * K + j)) u + s * 1) (s' * ((b ^ (2 * N + 1 - KappaP.fN N) : ℕ) : ℤ))
    have t2 := abs_add_le (KappaP.uform (fun j => b ^ KappaP.fN N * Palprimes.cK b (KappaP.nN N)
      (KappaP.nN N - M * K + j)) u) (s * 1)
    nlinarith [mul_nonneg hH hx0, hx0]
  have hxx : KappaOmega2.xx b N = (b : ℝ) ^ (2 * N + 1) := rfl
  rw [hxx, ← Int.cast_abs]
  exact_mod_cast hZ
