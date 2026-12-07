import KappaP.Statements
import KappaOmega2.SkelLevelK

namespace KappaP.A15
open Finset

/-- Splitting a sum of nonnegative terms over `(Icc 2 D).filter P` at `D₁`. -/
theorem sum_split_le (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) (D₁ D : ℕ) :
    ∑ q ∈ (Icc 2 D).filter P, f q ≤
      ∑ q ∈ (Icc 2 D₁).filter P, f q + ∑ q ∈ (Ioc D₁ D).filter P, f q := by
  have hsub : (Icc 2 D).filter P ⊆ (Icc 2 D₁).filter P ∪ (Ioc D₁ D).filter P := by
    intro q hq
    simp only [mem_filter, mem_Icc, mem_union, mem_Ioc] at hq ⊢
    by_cases h : q ≤ D₁
    · exact Or.inl ⟨⟨hq.1.1, h⟩, hq.2⟩
    · exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hf q)
  have h2 := Finset.sum_union_inter (s₁ := (Icc 2 D₁).filter P) (s₂ := (Ioc D₁ D).filter P) (f := f)
  have h3 : 0 ≤ ∑ q ∈ ((Icc 2 D₁).filter P ∩ (Ioc D₁ D).filter P), f q :=
    Finset.sum_nonneg (fun q _ => hf q)
  linarith

/-- The Farey total splits at `D₁` into the moduli `≤ D₁` and `D₁ < q ≤ D`. -/
theorem farey_split (b : ℕ) (F : ℝ → ℂ) (D₁ D k : ℕ) :
    fareyF b F D k ≤
      fareyS b F ((Icc 2 D₁).filter fun q => Nat.Coprime q (Palprimes.bigB b)) k +
      fareyS b F ((Ioc D₁ D).filter fun q => Nat.Coprime q (Palprimes.bigB b)) k := by
  unfold fareyF fareyS
  exact sum_split_le (fun q => Nat.Coprime q (Palprimes.bigB b)) _ (fun q => by positivity) D₁ D

/-- Two powers: `2 x^(-m) ≤ x^(-m/2)` once `x^(m/2) ≥ 2`, which holds when `x ≥ 2^(2/m)`. -/
theorem double_le (x m : ℝ) (hm : 0 < m) (hX : (2 : ℝ) ^ (2 / m) ≤ x) :
    2 * x ^ (-m) ≤ x ^ (-(m / 2)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hX
  have hp : (2 : ℝ) ≤ x ^ (m / 2) := by
    have h1 : ((2 : ℝ) ^ (2 / m)) ^ (m / 2) ≤ x ^ (m / 2) :=
      Real.rpow_le_rpow (by positivity) hX (by linarith)
    have hm0 : m ≠ 0 := hm.ne'
    have h2 : ((2 : ℝ) ^ (2 / m)) ^ (m / 2) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      have e : 2 / m * (m / 2) = 1 := by field_simp
      rw [e, Real.rpow_one]
    linarith
  have hsplit : x ^ (-m) = x ^ (-(m / 2)) * x ^ (-(m / 2)) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hp0 : 0 < x ^ (m / 2) := by positivity
  rw [hsplit, Real.rpow_neg hx0.le (m / 2)]
  generalize x ^ (m / 2) = p at hp0 hp ⊢
  have hq : p⁻¹ * p = 1 := inv_mul_cancel₀ hp0.ne'
  have hq2 : p⁻¹ * p * p⁻¹ = p⁻¹ := by rw [hq, one_mul]
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (sq_nonneg p⁻¹)]

end KappaP.A15

open Finset KappaP in
theorem KappaP.itemA15 : KappaP.ItemA15 := by
  unfold KappaP.ItemA15
  intro b a hb hLo hHi
  unfold KappaP.SaveFareyLo at hLo
  unfold KappaP.SaveFareyHi at hHi
  obtain ⟨η₁, hη₁, N₁, h₁⟩ := hLo
  obtain ⟨η₂, hη₂, N₂, h₂⟩ := hHi
  have hm : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  obtain ⟨N₃, h₃⟩ := KappaOmega2.xx_large b hb (2 ^ (2 / min η₁ η₂))
  unfold KappaP.SaveFarey
  refine ⟨min η₁ η₂ / 2, half_pos hm, max (max N₁ N₂) N₃, fun N hN k _ => ?_⟩
  have hN' : max (max N₁ N₂) N₃ ≤ N := hN
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃)) hN'
  have hN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃)) hN'
  have hN₃ : N₃ ≤ N := le_trans (le_max_right _ N₃) hN'
  have hx : 1 < KappaOmega2.xx b N := KappaOmega2.one_lt_xx b N hb
  refine le_trans (KappaP.A15.farey_split b _ ⌊2 * KappaOmega2.xx b N ^ (1 / 200 : ℝ)⌋₊ _ k) ?_
  have hLoN := h₁ N hN₁ k
  have hHiN := h₂ N hN₂ k
  have hA : KappaOmega2.xx b N ^ (-η₁) ≤ KappaOmega2.xx b N ^ (-(min η₁ η₂)) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [min_le_left η₁ η₂])
  have hB : KappaOmega2.xx b N ^ (-η₂) ≤ KappaOmega2.xx b N ^ (-(min η₁ η₂)) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [min_le_right η₁ η₂])
  have hD := KappaP.A15.double_le (KappaOmega2.xx b N) (min η₁ η₂) hm (h₃ N hN₃)
  linarith
