import KappaP.Statements

namespace KappaP.M01
open Finset

/-- Symmetric sum over `sint S`: the centre term plus the paired terms `u` and `-u`. -/
lemma sint_sum (S : ℕ) (g : ℤ → ℝ) :
    ∑ s ∈ sint S, g s = g 0 + ∑ u ∈ Icc 1 S, (g (u : ℤ) + g (-(u : ℤ))) := by
  induction S with
  | zero =>
    have h0 : sint 0 = {0} := by
      ext u; simp only [sint, Finset.mem_Icc, Finset.mem_singleton]; push_cast; omega
    rw [h0, Finset.sum_singleton]
    simp
  | succ S ih =>
    have e : sint (S + 1) = insert ((S + 1 : ℕ) : ℤ) (insert (-((S + 1 : ℕ) : ℤ)) (sint S)) := by
      ext u; simp only [sint, Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have h1 : -((S + 1 : ℕ) : ℤ) ∉ sint S := by
      simp only [sint, Finset.mem_Icc]; push_cast; omega
    have h2 : ((S + 1 : ℕ) : ℤ) ∉ insert (-((S + 1 : ℕ) : ℤ)) (sint S) := by
      simp only [sint, Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert h2, Finset.sum_insert h1, ih,
      Finset.sum_Icc_succ_top (show 1 ≤ S + 1 by omega)]
    ring

lemma cos_pair_term (c : ℝ) (φ E : ℤ) (κ : ℕ → ℝ) (α : ℝ) (u : ℕ) :
    c * κ (u : ℤ).natAbs * Real.cos (2 * Real.pi * ((φ + (u : ℤ) * E : ℤ) : ℝ) * α) +
      c * κ (-(u : ℤ)).natAbs * Real.cos (2 * Real.pi * ((φ + (-(u : ℤ)) * E : ℤ) : ℝ) * α) =
    2 * (c * Real.cos (2 * Real.pi * (φ : ℝ) * α)) *
      (κ u * Real.cos (2 * Real.pi * (u : ℝ) * ((E : ℝ) * α))) := by
  have h1 : (u : ℤ).natAbs = u := by simp
  have h2 : (-(u : ℤ)).natAbs = u := by simp
  rw [h1, h2]
  have ha : 2 * Real.pi * ((φ + (u : ℤ) * E : ℤ) : ℝ) * α =
      2 * Real.pi * (φ : ℝ) * α + 2 * Real.pi * (u : ℝ) * ((E : ℝ) * α) := by
    push_cast; ring
  have hb : 2 * Real.pi * ((φ + (-(u : ℤ)) * E : ℤ) : ℝ) * α =
      2 * Real.pi * (φ : ℝ) * α - 2 * Real.pi * (u : ℝ) * ((E : ℝ) * α) := by
    push_cast; ring
  rw [ha, hb, Real.cos_add, Real.cos_sub]
  ring

lemma cos_pair_per (c : ℝ) (φ E : ℤ) (S : ℕ) (κ : ℕ → ℝ) (α : ℝ) :
    c * Real.cos (2 * Real.pi * (φ : ℝ) * α) * KappaOmega2.trigEval S κ ((E : ℝ) * α) =
      ∑ s ∈ sint S, (c * κ s.natAbs) * Real.cos (2 * Real.pi * ((φ + s * E : ℤ) : ℝ) * α) := by
  rw [sint_sum]
  unfold KappaOmega2.trigEval
  have h0 : (c * κ (0 : ℤ).natAbs) * Real.cos (2 * Real.pi * ((φ + (0 : ℤ) * E : ℤ) : ℝ) * α) =
      c * Real.cos (2 * Real.pi * (φ : ℝ) * α) * κ 0 := by
    rw [show ((φ + (0 : ℤ) * E : ℤ) : ℝ) = (φ : ℝ) by push_cast; ring,
      show (0 : ℤ).natAbs = 0 from rfl]
    ring
  rw [h0, Finset.sum_congr rfl (fun u _ => cos_pair_term c φ E κ α u), ← Finset.mul_sum]
  ring

end KappaP.M01

open Finset in
/-- M01. A cosine sum times a cosine polynomial. -/
theorem KappaP.itemM01 : KappaP.ItemM01 := by
  unfold KappaP.ItemM01
  intro ι I c φ S κ E α
  rw [Finset.sum_mul, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  exact KappaP.M01.cos_pair_per (c i) (φ i) E S κ α
