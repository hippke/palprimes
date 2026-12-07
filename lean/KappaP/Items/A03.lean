import KappaP.Statements
import B3Level.Items.B05

namespace KappaP.A03
open Finset

/-- One frequency: the sum over `q` and `h` of the cosines is at most the diagonal
`∑ q` (when `φ = 0`) plus `sup * Td`. -/
lemma key (φ : ℤ) (Y β Td : ℝ) (Qs : Finset ℕ) (hQs : ∀ q ∈ Qs, 1 ≤ q) (hTd0 : 0 ≤ Td)
    (hcond : ∀ w : ℤ, w ≠ 0 → |(w : ℝ)| ≤ Y → ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ w)).card : ℝ) ≤ Td)
    (hφY : |(φ : ℝ)| ≤ Y) :
    ∑ q ∈ Qs, ∑ h ∈ range q, Real.cos (2 * Real.pi * (φ : ℝ) * ((h : ℝ) / q + β)) ≤
      (if φ = 0 then ∑ q ∈ Qs, (q : ℝ) else 0) + ((Qs.sup id : ℕ) : ℝ) * Td := by
  have hS : (0 : ℝ) ≤ ((Qs.sup id : ℕ) : ℝ) * Td := mul_nonneg (Nat.cast_nonneg _) hTd0
  by_cases hφ : φ = 0
  · subst hφ
    rw [if_pos rfl]
    have e : ∑ q ∈ Qs, ∑ h ∈ range q, Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * ((h : ℝ) / q + β))
        = ∑ q ∈ Qs, (q : ℝ) := by
      apply Finset.sum_congr rfl
      intro q _
      simp
    rw [e]
    linarith
  · rw [if_neg hφ, zero_add]
    calc ∑ q ∈ Qs, ∑ h ∈ range q, Real.cos (2 * Real.pi * (φ : ℝ) * ((h : ℝ) / q + β))
        = ∑ q ∈ Qs, (if (q : ℤ) ∣ φ then (q : ℝ) * Real.cos (2 * Real.pi * (φ : ℝ) * β) else 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          exact B3Level.itemB05 q φ β (hQs q hq)
      _ ≤ ∑ q ∈ Qs, (if (q : ℤ) ∣ φ then ((Qs.sup id : ℕ) : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro q hq
          split_ifs with hd
          · have hqS : q ≤ Qs.sup id := Finset.le_sup (f := id) hq
            have hqR : (q : ℝ) ≤ ((Qs.sup id : ℕ) : ℝ) := by exact_mod_cast hqS
            exact le_trans (mul_le_of_le_one_right (Nat.cast_nonneg q) (Real.cos_le_one _)) hqR
          · exact le_rfl
      _ = ∑ q ∈ Qs.filter (fun q : ℕ => (q : ℤ) ∣ φ), ((Qs.sup id : ℕ) : ℝ) :=
          (Finset.sum_filter _ _).symm
      _ = ((Qs.filter (fun q : ℕ => (q : ℤ) ∣ φ)).card : ℝ) * ((Qs.sup id : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Td * ((Qs.sup id : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (hcond φ hφ hφY) (Nat.cast_nonneg _)
      _ = ((Qs.sup id : ℕ) : ℝ) * Td := mul_comm _ _

end KappaP.A03

open Finset in
theorem KappaP.itemA03 : KappaP.ItemA03 := by
  intro ι I c φ Y Qs β Td hc hφY hQs hTd0 hcond
  have hT : ∀ i ∈ I,
      ∑ q ∈ Qs, ∑ h ∈ range q, Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β)) ≤
        (if φ i = 0 then ∑ q ∈ Qs, (q : ℝ) else 0) + ((Qs.sup id : ℕ) : ℝ) * Td :=
    fun i hi => KappaP.A03.key (φ i) Y β Td Qs hQs hTd0 hcond (hφY i hi)
  have hswap : ∑ q ∈ Qs, ∑ h ∈ range q, ∑ i ∈ I,
        c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β))
      = ∑ i ∈ I, c i * ∑ q ∈ Qs, ∑ h ∈ range q,
          Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β)) := by
    calc ∑ q ∈ Qs, ∑ h ∈ range q, ∑ i ∈ I,
            c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β))
        = ∑ q ∈ Qs, ∑ i ∈ I, ∑ h ∈ range q,
            c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β)) := by
          apply Finset.sum_congr rfl
          intro q _
          exact Finset.sum_comm
      _ = ∑ i ∈ I, ∑ q ∈ Qs, ∑ h ∈ range q,
            c i * Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β)) := Finset.sum_comm
      _ = ∑ i ∈ I, c i * ∑ q ∈ Qs, ∑ h ∈ range q,
            Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.mul_sum]
  have hpt : ∀ i ∈ I,
      c i * ∑ q ∈ Qs, ∑ h ∈ range q, Real.cos (2 * Real.pi * (φ i : ℝ) * ((h : ℝ) / q + β)) ≤
        c i * ((if φ i = 0 then ∑ q ∈ Qs, (q : ℝ) else 0) + ((Qs.sup id : ℕ) : ℝ) * Td) :=
    fun i hi => mul_le_mul_of_nonneg_left (hT i hi) (hc i hi)
  have hsum := Finset.sum_le_sum hpt
  have e1 : ∑ i ∈ I, c i * ((if φ i = 0 then ∑ q ∈ Qs, (q : ℝ) else 0)
        + ((Qs.sup id : ℕ) : ℝ) * Td)
      = (∑ q ∈ Qs, (q : ℝ)) * ∑ i ∈ I with φ i = 0, c i
        + ((Qs.sup id : ℕ) : ℝ) * Td * ∑ i ∈ I, c i := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hswap]
  exact le_trans hsum (le_of_eq e1)
