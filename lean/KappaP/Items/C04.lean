import KappaP.Statements

set_option linter.style.longLine false

namespace KappaP.C04

open Finset

/-- The digit transforms of `KappaOmega2` (weights `g4`) and of `B4Block` agree. -/
theorem gg_eq (y : ℝ) : KappaOmega2.Gg 4 KappaP.g4 y = B4Block.Gg y := by
  unfold KappaOmega2.Gg B4Block.Gg
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hg : KappaP.g4 (d : ℕ) = B4Block.gW d := by
    fin_cases d <;> norm_num [KappaP.g4, B4Block.gW]
  rw [hg]
  unfold Palprimes.ee
  push_cast
  rfl

lemma sum_range_blocks (φ : ℕ → ℤ) (M K : ℕ) :
    ∑ m ∈ range M, ∑ i ∈ range K, φ (m * K + i) = ∑ j ∈ range (M * K), φ j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, add_mul, one_mul, Finset.sum_range_add]

lemma sum_fin_blocks (φ : ℕ → ℤ) (M K : ℕ) :
    ∑ m : Fin M, ∑ i : Fin K, φ (m * K + i) = ∑ j ∈ range (M * K), φ j := by
  rw [Fin.sum_univ_eq_sum_range (fun m => ∑ i : Fin K, φ (m * K + i)) M]
  rw [Finset.sum_congr rfl (fun m _ => Fin.sum_univ_eq_sum_range (fun i => φ (m * K + i)) K)]
  exact sum_range_blocks φ M K

lemma palW_zero (K M : ℕ) : KappaP.palW 4 (0 : Fin M → Fin K → ℤ) = 0 := by
  simp [KappaP.palW, KappaP.uform]

lemma zero_mem_ubox (K M : ℕ) : (0 : Fin M → Fin K → ℤ) ∈ KappaP.ubox 6 K M := by
  simp [KappaP.ubox, B3Block.box]

lemma hlt_of (K M : ℕ) (m : Fin M) (i : Fin K) : (m : ℕ) * K + (i : ℕ) < M * K := by
  calc (m : ℕ) * K + (i : ℕ) < (m : ℕ) * K + K := Nat.add_lt_add_left i.isLt _
    _ = ((m : ℕ) + 1) * K := by ring
    _ ≤ M * K := Nat.mul_le_mul_right K m.isLt

/-- With digits bounded by `6`, the palindrome form vanishes only for `u = 0` (no carries, `NoCarryB4`). -/
lemma filter_zero (hR : B4Block.NoCarryB4) (K M : ℕ) :
    (KappaP.ubox 6 K M).filter (fun u => KappaP.palW 4 u = 0) = {0} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hW⟩
    have hbox : ∀ (m : Fin M) (i : Fin K), |u m i| ≤ 6 := by
      intro m i
      have hm := hu
      simp only [KappaP.ubox, Fintype.mem_piFinset] at hm
      have hi := hm m
      simp only [B3Block.box, Fintype.mem_piFinset, Finset.mem_Icc] at hi
      have hii := hi i
      rw [abs_le]
      constructor <;> omega
    let ext : ℕ → ℤ := fun j =>
      if h : j < M * K then
        have hKpos : 0 < K := Nat.pos_of_ne_zero fun hK0 => by simp [hK0] at h
        u ⟨j / K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨j % K, Nat.mod_lt j hKpos⟩
      else 0
    have hext : ∀ (m : Fin M) (i : Fin K), ext ((m : ℕ) * K + (i : ℕ)) = u m i := by
      intro m i
      have hlt := hlt_of K M m i
      have hKpos : 0 < K := Nat.zero_lt_of_lt i.isLt
      simp only [ext, hlt, ↓reduceDIte]
      congr 1
      · apply Fin.ext
        dsimp only
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt i.isLt, zero_add]
      · apply Fin.ext
        dsimp only
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have hext_bound : ∀ j : ℕ, |ext j| ≤ 6 := by
      intro j
      dsimp only [ext]
      split_ifs with h
      · exact hbox _ _
      · norm_num
    have hsum : ∑ k : Fin (M * K), ext k * ((4 : ℤ) ^ (k : ℕ) + 4 ^ (2 * (M * K) - (k : ℕ)))
        = KappaP.palW 4 u := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ext j * ((4 : ℤ) ^ j + 4 ^ (2 * (M * K) - j))) (M * K)]
      rw [← sum_fin_blocks (fun j => ext j * ((4 : ℤ) ^ j + 4 ^ (2 * (M * K) - j))) M K]
      unfold KappaP.palW KappaP.uform
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← hext m i]
      simp [Nat.cast_add, Nat.cast_pow]
    have hNC := hR (M * K) (fun k : Fin (M * K) => ext k) 0
      (fun k => le_trans (hext_bound k) (by norm_num)) (by norm_num)
      (by rw [zero_mul, add_zero, hsum]; exact hW)
    have hv : ∀ (m : Fin M) (i : Fin K), u m i = 0 := by
      intro m i
      have h0 : ext ((m : ℕ) * K + (i : ℕ)) = 0 :=
        congrFun hNC.1 ⟨(m : ℕ) * K + (i : ℕ), hlt_of K M m i⟩
      rw [← hext m i]
      exact h0
    funext m i
    exact hv m i
  · rintro rfl
    exact ⟨zero_mem_ubox K M, palW_zero K M⟩

lemma nuP_eq (hR : B4Block.NoCarryB4) (K M : ℕ) (τ : (Fin K → ℤ) → ℝ) :
    KappaP.nuP 4 6 K τ M = τ 0 ^ M := by
  unfold KappaP.nuP
  rw [filter_zero hR K M, Finset.sum_singleton]
  simp

/-- The block of `B4Block.MainB4p`, as a `BlockP` of base `4`. -/
lemma blockP_of (K : ℕ) (τ : (Fin K → ℤ) → ℝ) (hτ : B4Block.IsBlock4 (999 / 1000) 6 K τ)
    (h0 : τ 0 ≤ (4 : ℝ) ^ (-(687 / 1000 : ℝ) * (K : ℝ))) (hR : B4Block.NoCarryB4) :
    KappaP.BlockP 4 KappaP.g4 6 K (999 / 1000) (687 / 1000) := by
  refine ⟨τ, ⟨hτ.nonneg, hτ.supp, hτ.mass, hτ.symm⟩, ?_, ?_⟩
  · intro y
    simp only [gg_eq]
    exact hτ.major y
  · intro M
    rw [nuP_eq hR K M τ]
    have hnn := hτ.nonneg 0
    have h4 : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    have hpow : ((4 : ℕ) : ℝ) ^ (-(687 / 1000 : ℝ) * ((K : ℝ) * (M : ℝ)))
        = ((4 : ℝ) ^ (-(687 / 1000 : ℝ) * (K : ℝ))) ^ M := by
      rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring
    rw [hpow]
    exact pow_le_pow_left₀ hnn h0 M

end KappaP.C04

open KappaP KappaP.C04 Finset in
theorem KappaP.itemC04 : KappaP.ItemC04 := by
  unfold KappaP.ItemC04
  intro hB hR
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 235 := ⟨_, rfl⟩
  have h1 : 1 ≤ 10 ^ e := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨τ, hτ, -, h0, -⟩ := hB (120000 * 10 ^ e) (Dvd.intro _ rfl) (by rw [← he]; omega)
  exact ⟨120000 * 10 ^ e, by omega, blockP_of _ τ hτ h0 hR⟩
