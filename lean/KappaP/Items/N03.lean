import KappaP.Statements

open KappaOmega2 (IsDigitWeight)

namespace KappaP.N03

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

end KappaP.N03

theorem KappaP.itemN03 : KappaP.ItemN03 := by
  unfold KappaP.ItemN03
  intro hD02 hD04 hN01 hSupp b g hb hg
  unfold KappaP.FamLaw
  refine ⟨4, fun N hN => ⟨?_, ?_⟩⟩
  · have hw : ∀ i < KappaP.nN N + 2,
        IsDigitWeight (KappaP.nB b N i) (KappaP.nG b g N i) :=
      fun i hi => KappaP.N03.weights b N g hb hg hD04 i hi
    exact hD02 (KappaP.nN N + 2) (b ^ (2 * N + 1)) (KappaP.nB b N) (KappaP.nC b N)
      (KappaP.nG b g N) (hN01 b N hb hN) hw
  · by_contra h
    have h3 : b ^ (2 * N) ≤ 1 := (hSupp b N 1 g hb hN h).1
    have h2 : b ^ 1 ≤ b ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at h2
    have h4 := le_trans h2 h3
    omega
