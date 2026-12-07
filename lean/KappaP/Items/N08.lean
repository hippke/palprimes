import KappaP.Statements

-- further imports: none beyond KappaP.Statements

namespace KappaP.N08
open Finset
open KappaOmega2 (Gg mw4 IsDigitWeight)

lemma mw4_nonneg (X : ℕ) (a : ℕ → ℝ) : 0 ≤ mw4 X a := by
  unfold KappaOmega2.mw4
  exact Finset.sum_nonneg fun s _ => sq_nonneg _

lemma one_le_VN (b N : ℕ) (hb : 3 ≤ b) : 1 ≤ KappaP.VN b N := by
  unfold KappaP.VN
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))

lemma weights (b N : ℕ) (g : ℕ → ℝ) (hb : 3 ≤ b) (hg : IsDigitWeight b g)
    (hD04 : KappaP.ItemD04) (i : ℕ) (hi : i < KappaP.nN N + 2) :
    IsDigitWeight (KappaP.nB b N i) (KappaP.nG b g N i) := by
  have hD := hD04 (KappaP.VN b N) (one_le_VN b N hb)
  by_cases h0 : i = 0
  · subst h0
    have e1 : KappaP.nB b N 0 = KappaP.VN b N := by simp [KappaP.nB]
    have e2 : KappaP.nG b g N 0 = KappaP.unifW (KappaP.VN b N) := by simp [KappaP.nG]
    rw [e1, e2]
    exact hD.2.2.1
  · by_cases hle : i ≤ KappaP.nN N
    · have e1 : KappaP.nB b N i = b := by simp [KappaP.nB, h0, hle]
      have e2 : KappaP.nG b g N i = g := by simp [KappaP.nG, h0, hle]
      rw [e1, e2]
      exact hg
    · have e1 : KappaP.nB b N i = 2 * KappaP.VN b N := by simp [KappaP.nB, h0, hle]
      have e2 : KappaP.nG b g N i = KappaP.hiW (KappaP.VN b N) := by simp [KappaP.nG, h0, hle]
      rw [e1, e2]
      exact hD.2.2.2.1

/-- The factors of the middle digits (indices `1 … nN N`) are all `mw4 b g`. -/
lemma prod_mid (b N : ℕ) (g : ℕ → ℝ) :
    ∏ i ∈ range (KappaP.nN N), mw4 (KappaP.nB b N (i + 1)) (KappaP.nG b g N (i + 1)) =
      mw4 b g ^ KappaP.nN N := by
  have h : ∀ i ∈ range (KappaP.nN N),
      mw4 (KappaP.nB b N (i + 1)) (KappaP.nG b g N (i + 1)) = mw4 b g := by
    intro i hi
    rw [mem_range] at hi
    have h0 : i + 1 ≠ 0 := Nat.succ_ne_zero _
    have h1 : i + 1 ≤ KappaP.nN N := by omega
    simp only [KappaP.nB, KappaP.nG, h0, h1, ↓reduceIte]
  rw [prod_congr rfl h, prod_const, card_range]

end KappaP.N08

open Finset in
open KappaOmega2 (Gg mw4 IsDigitWeight) in
theorem KappaP.itemN08 : KappaP.ItemN08 := by
  intro hD02 hEn hD04 hN01 hN07 b N g hb hN hg
  unfold KappaP.Win
  have hdw : IsDigitWeight (b ^ (2 * N + 1)) (KappaP.aN b g N) :=
    hD02 (KappaP.nN N + 2) (b ^ (2 * N + 1)) (KappaP.nB b N) (KappaP.nC b N)
      (KappaP.nG b g N) (hN01 b N hb hN)
      (fun i hi => KappaP.N08.weights b N g hb hg hD04 i hi)
  refine ⟨0, KappaP.aN b g N, ?_, ?_, ?_⟩
  · unfold KappaOmega2.IsDigitWeight at hdw
    exact fun n => hdw.1 n
  · intro α
    simp only [pow_zero, one_mul, le_refl]
  · have hV : 1 ≤ KappaP.VN b N := KappaP.N08.one_le_VN b N hb
    have hVr : (0 : ℝ) < (KappaP.VN b N : ℝ) := by
      exact_mod_cast (by omega : 0 < KappaP.VN b N)
    have hE := hEn (KappaP.nN N + 2) (b ^ (2 * N + 1)) (KappaP.nB b N) (KappaP.nC b N)
      (KappaP.nG b g N) (hN01 b N hb hN) (hN07 b N hb hN)
    have hsplit : ∏ i ∈ range (KappaP.nN N + 2), mw4 (KappaP.nB b N i) (KappaP.nG b g N i) =
        (∏ i ∈ range (KappaP.nN N), mw4 (KappaP.nB b N (i + 1)) (KappaP.nG b g N (i + 1))) *
          mw4 (KappaP.nB b N 0) (KappaP.nG b g N 0) *
          mw4 (KappaP.nB b N (KappaP.nN N + 1)) (KappaP.nG b g N (KappaP.nN N + 1)) := by
      rw [prod_range_succ _ (KappaP.nN N + 1), prod_range_succ' _ (KappaP.nN N)]
    have hf0 : mw4 (KappaP.nB b N 0) (KappaP.nG b g N 0) ≤ 1 / (KappaP.VN b N : ℝ) := by
      have e1 : KappaP.nB b N 0 = KappaP.VN b N := by simp [KappaP.nB]
      have e2 : KappaP.nG b g N 0 = KappaP.unifW (KappaP.VN b N) := by simp [KappaP.nG]
      rw [e1, e2]
      exact ((hD04 (KappaP.VN b N) hV).2.2.2.2.1)
    have hf1 : mw4 (KappaP.nB b N (KappaP.nN N + 1)) (KappaP.nG b g N (KappaP.nN N + 1)) ≤
        1 / (KappaP.VN b N : ℝ) := by
      have hne : KappaP.nN N + 1 ≠ 0 := Nat.succ_ne_zero _
      have hnle : ¬ (KappaP.nN N + 1 ≤ KappaP.nN N) := by omega
      have e1 : KappaP.nB b N (KappaP.nN N + 1) = 2 * KappaP.VN b N := by
        simp [KappaP.nB, hnle]
      have e2 : KappaP.nG b g N (KappaP.nN N + 1) = KappaP.hiW (KappaP.VN b N) := by
        simp [KappaP.nG, hnle]
      rw [e1, e2]
      exact ((hD04 (KappaP.VN b N) hV).2.2.2.2.2)
    have hP : 0 ≤ mw4 b g ^ KappaP.nN N := pow_nonneg (KappaP.N08.mw4_nonneg _ _) _
    have hVinv : 0 ≤ 1 / (KappaP.VN b N : ℝ) := by positivity
    calc mw4 (b ^ (2 * N + 1)) (KappaP.aN b g N)
        ≤ ∏ i ∈ range (KappaP.nN N + 2), mw4 (KappaP.nB b N i) (KappaP.nG b g N i) := hE
      _ = (∏ i ∈ range (KappaP.nN N), mw4 (KappaP.nB b N (i + 1)) (KappaP.nG b g N (i + 1))) *
            mw4 (KappaP.nB b N 0) (KappaP.nG b g N 0) *
            mw4 (KappaP.nB b N (KappaP.nN N + 1)) (KappaP.nG b g N (KappaP.nN N + 1)) := hsplit
      _ = mw4 b g ^ KappaP.nN N * mw4 (KappaP.nB b N 0) (KappaP.nG b g N 0) *
            mw4 (KappaP.nB b N (KappaP.nN N + 1)) (KappaP.nG b g N (KappaP.nN N + 1)) := by
            rw [KappaP.N08.prod_mid]
      _ ≤ mw4 b g ^ KappaP.nN N * (1 / (KappaP.VN b N : ℝ)) * (1 / (KappaP.VN b N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hf0 hP) hf1 (KappaP.N08.mw4_nonneg _ _)
              (mul_nonneg hP hVinv)
      _ = mw4 b g ^ KappaP.nN N / (KappaP.VN b N : ℝ) ^ 2 := by
            field_simp
